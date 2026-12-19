import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisFormulaNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def synthesize (p : Cached.Position) (ps : List Plan) : Option (List Plan) :=
  (chooseModel (rules p ps)).map fun bits => decoded (readBit bits) ps

theorem synthesize_exact (p : Cached.Position) (ps : List Plan) :
    (∃ out, synthesize p ps = some out) ↔ (rules p ps).Satisfiable := by
  constructor
  · rintro ⟨out,got⟩
    obtain ⟨bits,choice,_⟩ := Option.map_eq_some_iff.mp got
    exact ⟨_,choose_model_sound (rules_width p ps) choice⟩
  · intro yes
    obtain ⟨bits,choice⟩ := choose_model_exists (rules_width p ps) yes
    exact ⟨decoded (readBit bits) ps,by simp only [synthesize,choice,Option.map_some]⟩

def projectRows (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  let p := Cached.prepare o ms
  let ps := Cached.plans p
  if ps.all (fun q => ps.all (Reachable.together p.1 q)) then some (clauses ps)
  else (synthesize p ps.dedup).map clauses

theorem keeps_projection {o : PinOracle} {ms extra : CNF Nat}
    (old : Reachable.projectRows o ms = some extra) : projectRows o ms = some extra := by
  let p := Cached.prepare o ms
  let ps := Cached.plans p
  by_cases ready : ps.all (fun q => ps.all (Reachable.together p.1 q)) = true
  · change (if ps.all (fun q => ps.all (Reachable.together p.1 q)) then some (clauses ps) else none) =
      some extra at old
    change (if ps.all (fun q => ps.all (Reachable.together p.1 q)) then some (clauses ps)
      else (synthesize p ps.dedup).map clauses) = some extra
    rw [ite_eq_left ready] at old ⊢
    exact old
  · change (if ps.all (fun q => ps.all (Reachable.together p.1 q)) then some (clauses ps) else none) =
      some extra at old
    rw [ite_eq_right ready] at old
    contradiction

private theorem cached_prepared {f : CNF Nat} (thin : Binary f) (pin : Lit) (ms : CNF Nat) :
    (Cached.prepare (GuardImplicationTable.build f,pin) ms).2 =
      (Borrowed.prepare (Borrowed.pinned f pin) ms).2 ∧
    Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms) =
      Borrowed.plans (Borrowed.prepare (Borrowed.pinned f pin) ms) := by
  let cache : PinOracle := (GuardImplicationTable.build f,pin)
  let table := GuardImplicationTable.build (Borrowed.pinned f pin)
  have trims : Cached.trim cache = Borrowed.trim table := by
    funext r
    simp only [Cached.trim,Borrowed.trim,cache,table,pin_compatible_exact thin]
  let rows := (Borrowed.prepare (Borrowed.pinned f pin) ms).2
  have previous : Borrowed.prepare (Borrowed.pinned f pin) ms = (table,rows) := rfl
  have current : Cached.prepare cache ms = (cache,rows) := by
    simp only [Cached.prepare,rows,Borrowed.prepare,trims,table]
  have stable (r : Clause Nat) (d : Lit) (m : Move) :
      Cached.stable cache rows.1 r d m = Borrowed.stable table rows.1 r d m := by
    simp only [Cached.stable,Borrowed.stable,cache,table,pin_compatible_exact thin]
  have reads (r : Clause Nat) (d x : Lit) :
      Cached.read (cache,rows) r d x = Borrowed.read (table,rows) r d x := by
    simp only [Cached.read,Borrowed.read,stable]
  have witnesses (r : Clause Nat) (d : Lit) :
      Cached.readWitness (cache,rows) r d = Borrowed.readWitness (table,rows) r d := by
    funext w
    simp only [Cached.readWitness,Borrowed.readWitness,reads]
  have offers : Cached.propose (cache,rows) = Borrowed.propose (table,rows) := by
    funext r
    simp only [Cached.propose,Borrowed.propose,witnesses]
  refine ⟨congrArg Prod.snd current,?_⟩
  change Cached.plans (Cached.prepare cache ms) = _
  simp only [current,previous,Cached.plans,Borrowed.plans,offers]


private theorem plans_valid {p : Borrowed.Position} {q : Plan} (used : q ∈ Borrowed.plans p) : Valid p q := by
  obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp used
  exact (Borrowed.propose_valid hr hit).2

private theorem plans_unique_target {p : Borrowed.Position} {a b : Plan} (ha : a ∈ Borrowed.plans p) (hb : b ∈ Borrowed.plans p)
    (same : target a = target b) : a = b := by
  obtain ⟨r,hr,gotR⟩ := List.mem_filterMap.mp ha
  obtain ⟨s,hs,gotS⟩ := List.mem_filterMap.mp hb
  have eq : r = s := (Borrowed.propose_valid hr gotR).1.symm.trans (same.trans (Borrowed.propose_valid hs gotS).1)
  exact Option.some.inj (gotR.symm.trans (eq ▸ gotS))

private theorem compatible_model {f : CNF Nat} (thin : Binary f) {a : Nat → Bool}
    (body : f.eval a = true) {x y : Lit} (hx : x.eval a = true) (hy : y.eval a = true) :
    compatible (GuardImplicationTable.build f) x y = true := by
  have check := (Shared.pairwise_extend thin [x,y]).trans
    ((viable_exact thin [x,y]).mpr ⟨a,body,fun l used => (List.mem_pair.mp used).elim
      (fun eq => eq ▸ (Literal.eval_eq_true_iff ..).mp hx)
      (fun eq => eq ▸ (Literal.eval_eq_true_iff ..).mp hy)⟩)
  exact List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 x (by simp)) y (by simp)

private theorem retained_models {f ms : CNF Nat} (thin : Binary f) {a : Nat → Bool}
    (body : f.eval a = true) (demands : ms.eval a = true) :
    ∀ r ∈ (Borrowed.prepare f ms).2.1 ++ (Borrowed.prepare f ms).2.2,∃ l∈r, l.eval a = true := by
  intro r used
  rcases List.mem_append.mp used with large | small
  all_goals
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((List.mem_filter.mp ‹r ∈ _›).1)
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp demands q hq)
    have litOn := (Literal.eval_eq_true_iff a l).mpr on
    exact ⟨l,List.mem_filter.mpr ⟨hl,compatible_model thin body litOn litOn⟩,litOn⟩

private theorem stable_diagonal {o : Oracle} {ds : CNF Nat} {r : Clause Nat} {d : Lit} {m : Move}
    (safe : Borrowed.stable o ds r d m = true) : compatible o m.2 m.2 = true :=
  (Bool.and_eq_true_iff.mp safe).1

private theorem stable_transfers {o : Oracle} {ds : CNF Nat} {r s : Clause Nat} {d z : Lit} {m : Move}
    (safe : Borrowed.stable o ds r d m = true) (hs : s ∈ ds) (other : s ≠ r) (hz : z ∈ s)
    (old : compatible o d z = true) (host : compatible o m.1 z = true) :
    compatible o m.2 z = true := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe).2 s hs
  have fits := (Bool.or_eq_true_iff.mp row).resolve_left (fun eq => other (beq_iff_eq.mp eq))
  simpa [old,host] using List.all_eq_true.mp fits z hz


private theorem symmetry {f : CNF Nat} (thin : Binary f) {x y : Lit}
    (h : compatible (GuardImplicationTable.build f) x y = true) :
    compatible (GuardImplicationTable.build f) y x = true := by
  have yes : Shared.check (GuardImplicationTable.build f) [x,y] = true := by
    have source := (GuardImplicationTable.precedes_exact thin x y.negate)
    have no : GuardImplicationTable.precedes (GuardImplicationTable.build f) x y.negate = false := by
      simpa only [compatible,Bool.not_eq_true'] using h
    have model : ∃ a, f.eval a = true ∧ x.eval a = true ∧ y.eval a = true := by
      by_contra lost
      have bad : GuardAnchorOrder.Precedes f x y.negate := by
        intro a body left
        apply (Literal.eval_eq_true_iff ..).mpr
        apply (holds_negate a y).mpr
        intro right
        exact lost ⟨a,body,left,(Literal.eval_eq_true_iff ..).mpr right⟩
      exact Bool.false_ne_true (no.symm.trans (source.mpr bad))
    obtain ⟨a,body,left,right⟩ := model
    rw [Shared.pairwise_extend thin,viable_exact thin]
    refine ⟨a,body,?_⟩
    intro l used
    rcases List.mem_pair.mp used with rfl | rfl
    · exact (Literal.eval_eq_true_iff ..).mp left
    · exact (Literal.eval_eq_true_iff ..).mp right
  exact List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 y (by simp)) x (by simp)

private theorem unit_binary {f : CNF Nat} (thin : Binary f) (pin : Lit) :
    Binary (Borrowed.pinned f pin) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | past
  · change 1 ≤ 2
    decide
  · exact thin _ past

private theorem conditioned_model {f : CNF Nat} (pin : Lit) {a : Nat → Bool}
    (body : f.eval a = true) (onPin : pin.eval a = true) :
    (Borrowed.pinned f pin).eval a = true := by
  simp only [Borrowed.pinned,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,onPin,body,
    Bool.and_self]


private theorem model_for_checked {base ms : CNF Nat} (baseThin : Binary base) (pin : Lit)
    {a : Nat → Bool} (original : base.eval a = true) (onPin : pin.eval a = true)
    (demands : ms.eval a = true) (ps : List Plan)
    (valids : ∀ q ∈ ps, Valid (Borrowed.prepare (Borrowed.pinned base pin) ms) q)
    (unique : ∀ q r, q ∈ ps → r ∈ ps → target q = target r → q = r)
    (checked : ps.all (fun q => ps.all (Reachable.together (GuardImplicationTable.build base,pin) q)) = true) :
    (Borrowed.pinned base pin ++ clauses ps).Satisfiable := by
  let f := Borrowed.pinned base pin
  let p := Borrowed.prepare f ms
  have thin : Binary f := unit_binary baseThin pin
  have body : f.eval a = true := conditioned_model pin original onPin
  have models := retained_models thin body demands
  have available (q : Plan) (hq : q ∈ ps) : ∃ l∈target q,l.eval a = true :=
    models _ (List.mem_append_left _ (valids q hq).selected)
  classical
  let old (r : Clause Nat) : Lit := if h : ∃ l∈r,l.eval a = true then h.choose else (0,false)
  have old_specs (q : Plan) (hq : q ∈ ps) : old (target q) ∈ target q ∧ (old (target q)).eval a = true := by
    simpa only [old,dite_eq_left (available q hq)] using (available q hq).choose_spec
  let move (q : Plan) : Move := if q.2.1.1.eval a then q.2.1 else q.2.2
  have mIn (q : Plan) : move q ∈ [q.2.1,q.2.2] := by
    unfold move
    split <;> simp
  have host (q : Plan) (hq : q ∈ ps) : (move q).1.eval a = true := by
    have w := models _ (List.mem_append_right _ (valids q hq).witness_selected)
    obtain ⟨l,hl,on⟩ := w
    rcases List.mem_pair.mp hl with rfl | rfl
    · simp only [move,on,ite_true]
    · by_cases other : Literal.eval a q.2.1.1 = true
      · simp only [move,other,ite_true]
      · unfold move
        rw [ite_eq_right other]
        exact on
  let pick (q : Plan) : Lit := if old (target q) = dropped q then (move q).2 else old (target q)
  have picked (q : Plan) (hq : q ∈ ps) : pick q ∈ remaining (target q) (dropped q) := by
    by_cases swap : old (target q) = dropped q
    · simpa [pick,swap] using ((valids q hq).outputs _ (mIn q)).1
    · exact List.mem_filter.mpr ⟨by simpa [pick,swap] using (old_specs q hq).1,
        by simp [pick,swap]⟩
  have togetherP (q r : Plan) (hq : q ∈ ps) (hr : r ∈ ps) :
      compatible (GuardImplicationTable.build f) (pick q) (pick r) = true := by
    have qOn := (old_specs q hq).2
    have rOn := (old_specs r hr).2
    have qm := ((valids q hq).outputs _ (mIn q)).2
    have rm := ((valids r hr).outputs _ (mIn r)).2
    by_cases qChanged : old (target q) = dropped q <;> by_cases rChanged : old (target r) = dropped r
    · by_cases same : q = r
      · subst r
        simpa [pick,qChanged,p,Borrowed.prepare] using stable_diagonal qm
      · have pair := List.all_eq_true.mp (List.all_eq_true.mp checked q hq) r hr
        rw [qChanged] at qOn
        rw [rChanged] at rOn
        have ans := Reachable.on_original_model baseThin pin same pair (mIn q) (mIn r) original onPin
          qOn rOn (host q hq) (host r hr)
        simpa [pick,qChanged,rChanged] using ans
    · have different : target r ≠ target q := by
        intro same
        have eq := unique r q hr hq same
        exact rChanged (eq.symm ▸ qChanged)
      have first := compatible_model thin body qOn rOn
      rw [qChanged] at first
      have ans := stable_transfers qm (valids r hr).selected different (old_specs r hr).1
        first (compatible_model thin body (host q hq) rOn)
      simpa [pick,qChanged,rChanged,p,Borrowed.prepare] using ans
    · have different : target q ≠ target r := by
        intro same
        have eq := unique q r hq hr same
        exact qChanged (eq.symm ▸ rChanged)
      have first := compatible_model thin body rOn qOn
      rw [rChanged] at first
      have ans := stable_transfers rm (valids q hq).selected different (old_specs q hq).1
        first (compatible_model thin body (host r hr) qOn)
      exact symmetry thin (by simpa [pick,qChanged,rChanged,p,Borrowed.prepare] using ans)
    · simpa [pick,qChanged,rChanged] using compatible_model thin body qOn rOn
  let selected := ps.map pick
  have valid : Shared.check (GuardImplicationTable.build f) selected = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
    · have live : (GuardImplicationTable.build f).1 = false :=
        Bool.eq_false_of_not_eq_true (fun bad => (GuardImplicationTable.conflict_exact thin).mp bad ⟨a,body⟩)
      simp [live]
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      apply List.all_eq_true.mpr
      intro y hy
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
      exact togetherP q r hq hr
  rw [Shared.pairwise_extend thin] at valid
  obtain ⟨a',model,reads⟩ := (viable_exact thin selected).mp valid
  refine ⟨a',?_⟩
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
  exact (Clause.eval_eq_true_iff ..).mpr
    ⟨pick q,picked q hq,reads _ (List.mem_map_of_mem hq)⟩


private theorem move_pin (f extra : CNF Nat) (pin : Lit) :
    (Borrowed.pinned f pin ++ extra).Satisfiable ↔ (f ++ [pin] :: extra).Satisfiable := by
  change (∃ a,(Borrowed.pinned f pin ++ extra).eval a = true) ↔
    (∃ a,(f ++ [pin] :: extra).eval a = true)
  simp only [Borrowed.pinned,List.cons_append,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true]
  constructor
  · rintro ⟨a,hp,hf,he⟩
    exact ⟨a,hf,hp,he⟩
  · rintro ⟨a,hf,hp,he⟩
    exact ⟨a,hp,hf,he⟩


private theorem decode_certifies {f ms : CNF Nat} (thin : Binary f) (pin : Lit)
    {a : Nat → Bool}
    (encoded : let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
     let seeds := (Cached.plans ctx).dedup
     (rules ctx seeds).eval a = true) :
    let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
    let seeds := (Cached.plans ctx).dedup
    let qs := decoded a seeds
    (∀ q ∈ qs, Valid (Borrowed.prepare (Borrowed.pinned f pin) ms) q) ∧
    (∀ q r, q ∈ qs → r ∈ qs → target q = target r → q = r) ∧
    qs.all (fun q => qs.all (Reachable.together (GuardImplicationTable.build f,pin) q)) = true := by
  let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
  let seeds := (Cached.plans ctx).dedup
  let qs := decoded a seeds
  have same := cached_prepared thin pin ms
  have lookup (n : Numbered) (hn : n ∈ seeds.zipIdx) :
      n.1 ∈ Borrowed.plans (Borrowed.prepare (Borrowed.pinned f pin) ms) := by
    rw [← same.2]
    exact List.mem_dedup.mp (List.fst_mem_of_mem_zipIdx hn)
  have validLaw {s : Numbered} (used : s ∈ seeds.zipIdx) :
      Valid (Borrowed.prepare (Borrowed.pinned f pin) ms) s.1 := plans_valid (lookup s used)
  change (∀ q ∈ qs, _) ∧ (∀ q r, q ∈ qs → r ∈ qs → target q = target r → q = r) ∧ _
  have condition := (rules_exact ctx seeds a).mp encoded
  refine ⟨?_,?_,?_⟩
  · intro q used
    obtain ⟨entry,inSeeds,rfl⟩ := List.mem_map.mp used
    have before := validLaw inSeeds
    refine ⟨before.selected,before.witness_selected,before.small,?_⟩
    intro m member
    obtain ⟨kept,stable⟩ := decoded_locally_valid condition.1 inSeeds m member
    have next : Borrowed.stable (GuardImplicationTable.build (Borrowed.pinned f pin))
        (Borrowed.prepare (Borrowed.pinned f pin) ms).2.1 (target (decode a entry)) (dropped (decode a entry)) m = true := by
      change Cached.stable (GuardImplicationTable.build f,pin) ctx.2.1
        (target (decode a entry)) (dropped (decode a entry)) m = true at stable
      have rows : ctx.2.1 = (Borrowed.prepare (Borrowed.pinned f pin) ms).2.1 :=
        congrArg Prod.fst same.1
      rw [rows] at stable
      simpa only [Cached.stable,Borrowed.stable,pin_compatible_exact thin] using stable
    exact ⟨kept,next⟩
  · intro q r hq hr targets
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    have samePlan : x.1 = y.1 := plans_unique_target (lookup x hx) (lookup y hy) targets
    have ix := List.mem_zipIdx_iff_getElem?.mp hx
    have iy := List.mem_zipIdx_iff_getElem?.mp hy
    have eq : seeds[x.2]? = seeds[y.2]? := ix.trans (congrArg some samePlan) |>.trans iy.symm
    have lt : x.2 < seeds.length := (List.getElem?_eq_some_iff.mp ix).choose
    have indices := (List.Nodup.getElem?_inj (j := y.2) lt (List.nodup_dedup _)).mp eq
    exact congrArg (decode a) (Prod.ext samePlan indices)
  · exact List.all_eq_true.mpr fun q hq =>
      List.all_eq_true.mpr fun r hr => decoded_pairs condition.2 hq hr

theorem projection_sound {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : projectRows (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true)
    (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  let ctx := Cached.prepare (GuardImplicationTable.build f,pin) ms
  let ps := Cached.plans ctx
  let good := ps.all (fun q => ps.all (Reachable.together (GuardImplicationTable.build f,pin) q))
  change (if good then some (clauses ps) else (synthesize ctx ps.dedup).map clauses) = some extra at made
  by_cases before : good = true
  · rw [ite_eq_left before] at made
    apply Reachable.projection_sound thin pin ?_ body onPin demands
    change (if good then some (clauses ps) else none) = _
    rw [ite_eq_left before]
    exact made
  · rw [ite_eq_right before] at made
    obtain ⟨qs,produced,rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨bits,model,decodedEq⟩ := Option.map_eq_some_iff.mp produced
    subst qs
    have cert := decode_certifies thin pin (choose_model_sound (rules_width ctx ps.dedup) model)
    refine ⟨(move_pin ..).mp (model_for_checked thin pin body onPin demands _ cert.1 cert.2.1 cert.2.2),?_⟩
    intro r used
    rcases List.mem_cons.mp used with rfl | rest
    · change 1 ≤ 2
      decide
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
      exact (cert.1 q hq).small

def inspect (o : Oracle) (ms : CNF Nat) (p : Lit) : Bool :=
  (projectRows (o,p) ms).elim false fun extra => Cached.detectsConflict o ([p] :: extra)

theorem inspect_sound {f ms : CNF Nat} {p : Lit} (thin : Binary f)
    (yes : inspect (GuardImplicationTable.build f) ms p = true) :
    ¬ ∃ a,f.eval a = true ∧ ms.eval a = true ∧ p.eval a = true := by
  rintro ⟨a,body,demands,onPin⟩
  cases result : projectRows (GuardImplicationTable.build f,p) ms with
  | none => simp only [inspect,result,Option.elim_none,Bool.false_eq_true] at yes
  | some extra =>
    obtain ⟨model,width⟩ := projection_sound thin p result body onPin demands
    have bad : Cached.detectsConflict (GuardImplicationTable.build f) ([p] :: extra) = true := by
      simpa only [inspect,result,Option.elim_some] using yes
    exact (Cached.detects_conflict_exact thin width).mp bad model

theorem keeps_refutation {o : Oracle} {ms : CNF Nat} {p : Lit} (old : Reachable.inspect o ms p = true) :
    inspect o ms p = true := by
  cases built : Reachable.projectRows (o,p) ms with
  | none => simp only [Reachable.inspect,built,Option.elim_none,Bool.false_eq_true] at old
  | some extra => simpa only [inspect,keeps_projection built,Option.elim_some] using
      (show Cached.detectsConflict o ([p] :: extra) = true from
        by simpa only [Reachable.inspect,built,Option.elim_some] using old)

def reports (o : Oracle) (ms : CNF Nat) : Clause Nat :=
  ms.flatten.dedup.filter (inspect o ms)

def refutes (s : State) : Bool :=
  let ms := Signed.recover s
  let o := GuardImplicationTable.build s.2
  let dead := reports o ms
  ms.any fun r => r.all (dead.contains ·)

theorem refutes_sound {s : State} (thin : Binary s.2) (hit : refutes s = true) : ¬ Satisfiable s := by
  rintro ⟨a,board,body⟩
  let ms := Signed.recover s
  have yes : ms.eval a = true := (Signed.signed_models thin body).mp (Signed.recover_sound board)
  obtain ⟨r,used,dead⟩ := List.any_eq_true.mp hit
  obtain ⟨l,present,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
  have found := List.contains_iff_mem.mp (List.all_eq_true.mp dead l present)
  exact inspect_sound thin (List.mem_filter.mp found).2 ⟨a,body,yes,(Literal.eval_eq_true_iff ..).mpr on⟩

theorem refutes_includes_reachable {s : State} (old : Reachable.refutes s = true) : refutes s = true := by
  obtain ⟨r,used,denied⟩ := List.any_eq_true.mp old
  apply List.any_eq_true.mpr
  refine ⟨r,used,List.all_eq_true.mpr fun l hl => ?_⟩
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp denied l hl)
  obtain ⟨within,no⟩ := List.mem_filter.mp hit
  exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨within,keeps_refutation no⟩)

def decideOn (s : State) : Option Bool :=
  if (s.2.all AffineBinaryAbsorption.binary && refutes s) = true then some false else none

theorem decide_on_exact {s : State} {b : Bool} (hit : decideOn s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && refutes s) = true
  · obtain ⟨thin,answer⟩ := Bool.and_eq_true_iff.mp flag
    have eq : b = false := (Option.some.inj (by simpa [decideOn,flag] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true
      (refutes_sound (fun r hr => of_decide_eq_true (List.all_eq_true.mp thin r hr)) answer)
  · simp [decideOn,flag] at hit

theorem decide_on_includes_reachable {s : State} {b : Bool} (old : Reachable.decideOn s = some b) :
    decideOn s = some b := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && Reachable.refutes s) = true
  · obtain ⟨thin,denied⟩ := Bool.and_eq_true_iff.mp flag
    have newFlag := Bool.and_eq_true_iff.mpr ⟨thin,refutes_includes_reachable denied⟩
    simpa only [decideOn,Reachable.decideOn,newFlag,flag,ite_true] using old
  · simp [Reachable.decideOn,flag] at old

def decideDenied (s : State) (r : Clause Nat) : Option Bool :=
  decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool} (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact hit).trans (CapacityBranch.condition_exact s r)


/-- Prepared row identities for alternative witness selection. -/
theorem source_preparation {f : CNF Nat} (thin : Binary f) (pin : Lit) (ms : CNF Nat) :
    (Cached.prepare (GuardImplicationTable.build f,pin) ms).2 =
      (Borrowed.prepare (Borrowed.pinned f pin) ms).2 ∧
    Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms) =
      Borrowed.plans (Borrowed.prepare (Borrowed.pinned f pin) ms) :=
  cached_prepared thin pin ms

theorem source_plan_valid {p : Borrowed.Position} {q : Plan} (used : q ∈ Borrowed.plans p) : Valid p q :=
  plans_valid used

theorem source_plan_same {p : Borrowed.Position} {q r : Plan}
    (hq : q ∈ Borrowed.plans p) (hr : r ∈ Borrowed.plans p) (equal : target q = target r) : q = r :=
  plans_unique_target hq hr equal

/-- A checked repair list may come from a different witness-selection procedure. -/
theorem projection_from_valid {f ms : CNF Nat} (thin : Binary f) (pin : Lit)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true) (demands : ms.eval a = true)
    (ps : List Plan)
    (valids : ∀ q ∈ ps, Valid (Borrowed.prepare (Borrowed.pinned f pin) ms) q)
    (unique : ∀ q r, q ∈ ps → r ∈ ps → target q = target r → q = r)
    (checked : ps.all (fun q => ps.all (Reachable.together (GuardImplicationTable.build f,pin) q)) = true) :
    (f ++ [pin] :: clauses ps).Satisfiable ∧ Binary ([pin] :: clauses ps) := by
  refine ⟨(move_pin ..).mp (model_for_checked thin pin body onPin demands ps valids unique checked),?_⟩
  intro r used
  rcases List.mem_cons.mp used with rfl | rest
  · change 1 ≤ 2
    decide
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
    exact (valids q hq).small

#print axioms synthesize_exact
#print axioms keeps_projection
#print axioms projection_sound
#print axioms inspect_sound
#print axioms decide_on_includes_reachable
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis
