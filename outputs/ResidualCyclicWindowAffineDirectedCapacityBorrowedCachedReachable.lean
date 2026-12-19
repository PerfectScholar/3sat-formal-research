import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def antecedents (pin : Lit) (p q : Plan) (m n : Move) : Clause Nat :=
  [pin,dropped p,dropped q,m.1,n.1]

def checksPair (o : PinOracle) (p q : Plan) (m n : Move) : Bool :=
  if pinCompatible o m.2 n.2 then true else !Shared.check o.1 (antecedents o.2 p q m n)

def together (o : PinOracle) (p q : Plan) : Bool :=
  if p == q then true else
    [p.2.1,p.2.2].all fun m => [q.2.1,q.2.2].all (checksPair o p q m)

theorem checks_pair_exact (o : PinOracle) (p q : Plan) (m n : Move) :
    checksPair o p q m n = true ↔ Shared.check o.1 (antecedents o.2 p q m n) = true →
      pinCompatible o m.2 n.2 = true := by
  unfold checksPair
  cases hit : pinCompatible o m.2 n.2 <;>
    cases reachable : Shared.check o.1 (antecedents o.2 p q m n) <;> simp

theorem together_exact (o : PinOracle) (p q : Plan) :
    together o p q = true ↔ p = q ∨
      ∀ m ∈ [p.2.1,p.2.2], ∀ n ∈ [q.2.1,q.2.2],
        Shared.check o.1 (antecedents o.2 p q m n) = true → pinCompatible o m.2 n.2 = true := by
  by_cases same : p = q
  · simp [together,same]
  · simp only [together,beq_iff_eq,same,ite_false,false_or,List.all_eq_true,checks_pair_exact]

theorem includes_cached {o : PinOracle} {p q : Plan} (old : Cached.together o p q = true) :
    together o p q = true := by
  rw [together_exact]
  rcases Bool.or_eq_true_iff.mp old with same | rest
  · exact Or.inl (beq_iff_eq.mp same)
  · apply Or.inr
    intro m hm n hn feasible
    rcases Bool.or_eq_true_iff.mp rest with excluded | anyOutputs
    · have matrix := (Bool.and_eq_true_iff.mp feasible).2
      have matchPair (x y : Lit) (hx : x ∈ antecedents o.2 p q m n)
          (hy : y ∈ antecedents o.2 p q m n) : compatible o.1 x y = true :=
        List.all_eq_true.mp (List.all_eq_true.mp matrix x hx) y hy
      have possible : pinCompatible o (dropped p) (dropped q) = true := by
        unfold pinCompatible
        rw [matchPair o.2 (dropped p) (by simp [antecedents]) (by simp [antecedents]),
          matchPair o.2 (dropped q) (by simp [antecedents]) (by simp [antecedents]),
          matchPair (dropped p) (dropped q) (by simp [antecedents]) (by simp [antecedents])]
        rfl
      simp only [possible,Bool.not_true,Bool.false_eq_true] at excluded
    · exact List.all_eq_true.mp (List.all_eq_true.mp anyOutputs m hm) n hn

private theorem unit_binary {f : CNF Nat} (thin : Binary f) (p : Lit) :
    Binary (Borrowed.pinned f p) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | past
  · change 1 ≤ 2
    decide
  · exact thin _ past

theorem on_original_model {f : CNF Nat} (thin : Binary f) (pin : Lit) {p q : Plan}
    (different : p ≠ q)
    (safe : together (GuardImplicationTable.build f,pin) p q = true)
    {m n : Move} (left : m ∈ [p.2.1,p.2.2]) (right : n ∈ [q.2.1,q.2.2])
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true)
    (oldP : (dropped p).eval a = true) (oldQ : (dropped q).eval a = true)
    (proxyP : m.1.eval a = true) (proxyQ : n.1.eval a = true) :
    compatible (GuardImplicationTable.build (Borrowed.pinned f pin)) m.2 n.2 = true := by
  have feasible : Shared.check (GuardImplicationTable.build f) (antecedents pin p q m n) = true := by
    rw [Shared.pairwise_extend thin,viable_exact thin]
    refine ⟨a,body,?_⟩
    intro l used
    apply (Literal.eval_eq_true_iff ..).mp
    simp only [antecedents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> assumption
  have both := (together_exact ..).mp safe |>.resolve_left different
  exact pin_compatible_exact thin pin m.2 n.2 ▸ both m left n right feasible

def projectRows (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  let p := Cached.prepare o ms
  let ps := Cached.plans p
  if ps.all (fun q => ps.all (together p.1 q)) then some (clauses ps) else none

theorem keeps_projection {o : PinOracle} {ms extra : CNF Nat}
    (old : Cached.projectRows o ms = some extra) : projectRows o ms = some extra := by
  let p := Cached.prepare o ms
  let ps := Cached.plans p
  change (if ps.all (fun q => ps.all (Cached.together p.1 q)) then some (clauses ps) else none) = _ at old
  change (if ps.all (fun q => ps.all (together p.1 q)) then some (clauses ps) else none) = _
  by_cases ready : ps.all (fun q => ps.all (Cached.together p.1 q)) = true
  · have lifted : ps.all (fun q => ps.all (together p.1 q)) = true := by
      apply List.all_eq_true.mpr
      intro q hq
      apply List.all_eq_true.mpr
      intro r hr
      exact includes_cached (List.all_eq_true.mp (List.all_eq_true.mp ready q hq) r hr)
    rw [ite_eq_left lifted]
    simpa only [ite_eq_left ready] using old
  · rw [ite_eq_right ready] at old
    contradiction

private theorem cached_plan_selection {f : CNF Nat} (thin : Binary f) (pin : Lit) (ms : CNF Nat) :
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

private theorem conditioned_model {f : CNF Nat} (pin : Lit) {a : Nat → Bool}
    (body : f.eval a = true) (onPin : pin.eval a = true) :
    (Borrowed.pinned f pin).eval a = true := by
  simp only [Borrowed.pinned,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,onPin,body,
    Bool.and_self]

private theorem projected_model {base ms : CNF Nat} (baseThin : Binary base) (pin : Lit)
    {a : Nat → Bool} (original : base.eval a = true) (onPin : pin.eval a = true)
    (demands : ms.eval a = true)
    (checked : (Borrowed.plans (Borrowed.prepare (Borrowed.pinned base pin) ms)).all
      (fun q => (Borrowed.plans (Borrowed.prepare (Borrowed.pinned base pin) ms)).all
        (together (GuardImplicationTable.build base,pin) q)) = true) :
    (Borrowed.pinned base pin ++ clauses (Borrowed.plans (Borrowed.prepare (Borrowed.pinned base pin) ms))).Satisfiable := by
  let f := Borrowed.pinned base pin
  let p := Borrowed.prepare f ms
  let ps := Borrowed.plans p
  have thin : Binary f := unit_binary baseThin pin
  have body : f.eval a = true := conditioned_model pin original onPin
  have models := retained_models thin body demands
  have available (q : Plan) (hq : q ∈ ps) : ∃ l∈target q,l.eval a = true :=
    models _ (List.mem_append_left _ (plans_valid hq).selected)
  classical
  let old (r : Clause Nat) : Lit := if h : ∃ l∈r,l.eval a = true then h.choose else (0,false)
  have old_specs (q : Plan) (hq : q ∈ ps) : old (target q) ∈ target q ∧ (old (target q)).eval a = true := by
    simpa only [old,dite_eq_left (available q hq)] using (available q hq).choose_spec
  let move (q : Plan) : Move := if q.2.1.1.eval a then q.2.1 else q.2.2
  have mIn (q : Plan) : move q ∈ [q.2.1,q.2.2] := by
    unfold move
    split <;> simp
  have host (q : Plan) (hq : q ∈ ps) : (move q).1.eval a = true := by
    have w := models _ (List.mem_append_right _ (plans_valid hq).witness_selected)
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
    · simpa [pick,swap] using ((plans_valid hq).outputs _ (mIn q)).1
    · exact List.mem_filter.mpr ⟨by simpa [pick,swap] using (old_specs q hq).1,
        by simp [pick,swap]⟩
  have togetherP (q r : Plan) (hq : q ∈ ps) (hr : r ∈ ps) :
      compatible (GuardImplicationTable.build f) (pick q) (pick r) = true := by
    have qOn := (old_specs q hq).2
    have rOn := (old_specs r hr).2
    have qm := ((plans_valid hq).outputs _ (mIn q)).2
    have rm := ((plans_valid hr).outputs _ (mIn r)).2
    by_cases qChanged : old (target q) = dropped q <;> by_cases rChanged : old (target r) = dropped r
    · by_cases same : q = r
      · subst r
        simpa [pick,qChanged,p,Borrowed.prepare] using stable_diagonal qm
      · have pair := List.all_eq_true.mp (List.all_eq_true.mp checked q hq) r hr
        rw [qChanged] at qOn
        rw [rChanged] at rOn
        have ans := on_original_model baseThin pin same pair (mIn q) (mIn r) original onPin
          qOn rOn (host q hq) (host r hr)
        simpa [pick,qChanged,rChanged] using ans
    · have different : target r ≠ target q := by
        intro same
        have eq := plans_unique_target hr hq same
        exact rChanged (eq.symm ▸ qChanged)
      have first := compatible_model thin body qOn rOn
      rw [qChanged] at first
      have ans := stable_transfers qm (plans_valid hr).selected different (old_specs r hr).1
        first (compatible_model thin body (host q hq) rOn)
      simpa [pick,qChanged,rChanged,p,Borrowed.prepare] using ans
    · have different : target q ≠ target r := by
        intro same
        have eq := plans_unique_target hq hr same
        exact qChanged (eq.symm ▸ rChanged)
      have first := compatible_model thin body rOn qOn
      rw [rChanged] at first
      have ans := stable_transfers rm (plans_valid hq).selected different (old_specs q hq).1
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

theorem projection_sound {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : projectRows (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true)
    (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  unfold projectRows at made
  have selection := cached_plan_selection thin pin ms
  let ps := Borrowed.plans (Borrowed.prepare (Borrowed.pinned f pin) ms)
  change (if (Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)).all
    (fun q => (Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms)).all
      (together (GuardImplicationTable.build f,pin) q)) then
    some (clauses (Cached.plans (Cached.prepare (GuardImplicationTable.build f,pin) ms))) else none) =
      some extra at made
  rw [selection] at made
  by_cases ready : ps.all (fun q => ps.all (together (GuardImplicationTable.build f,pin) q)) = true
  · have eq : clauses ps = extra := by
      apply Option.some.inj
      change (if _ then some (clauses ps) else none) = _ at made
      rwa [ite_eq_left ready] at made
    rw [← eq]
    refine ⟨(move_pin ..).mp (projected_model thin pin body onPin demands ready),?_⟩
    intro r used
    rcases List.mem_cons.mp used with rfl | rest
    · change 1 ≤ 2
      decide
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
      exact (plans_valid hq).small
  · change (if _ then some (clauses ps) else none) = _ at made
    rw [ite_eq_right ready] at made
    contradiction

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

theorem keeps_refutation {o : Oracle} {ms : CNF Nat} {p : Lit} (old : Cached.inspect o ms p = true) :
    inspect o ms p = true := by
  cases built : Cached.projectRows (o,p) ms with
  | none => simp only [Cached.inspect,built,Option.elim_none,Bool.false_eq_true] at old
  | some extra => simpa only [inspect,keeps_projection built,Option.elim_some] using
      (show Cached.detectsConflict o ([p] :: extra) = true from
        by simpa only [Cached.inspect,built,Option.elim_some] using old)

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

theorem refutes_includes_cached {s : State} (old : Cached.refutes s = true) : refutes s = true := by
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

theorem decide_on_includes_cached {s : State} {b : Bool} (old : Cached.decideOn s = some b) :
    decideOn s = some b := by
  by_cases flag : (s.2.all AffineBinaryAbsorption.binary && Cached.refutes s) = true
  · obtain ⟨thin,denied⟩ := Bool.and_eq_true_iff.mp flag
    have newFlag := Bool.and_eq_true_iff.mpr ⟨thin,refutes_includes_cached denied⟩
    simpa only [decideOn,Cached.decideOn,newFlag,flag,ite_true] using old
  · simp [Cached.decideOn,flag] at old

def decideDenied (s : State) (r : Clause Nat) : Option Bool :=
  decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool} (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact hit).trans (CapacityBranch.condition_exact s r)

#print axioms together_exact
#print axioms includes_cached
#print axioms on_original_model
#print axioms projection_sound
#print axioms inspect_sound
#print axioms decide_on_includes_cached
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable
