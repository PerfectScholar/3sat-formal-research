import ResidualCyclicWindowAffineDirectedCapacityTransposedSolver
import ResidualProjectedPinsSharedOracleNative

/-! A selected option in a retained two-option witness row can repair a
different row before projected selections are tested together. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open Shared (compatible)
open GuardImplicationTable (Oracle)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

abbrev Lit := Literal Nat
abbrev Move := Lit × Lit
abbrev Plan := (Clause Nat × Lit) × (Move × Move)
abbrev Position := Oracle × (CNF Nat × CNF Nat)

def target (p : Plan) : Clause Nat := p.1.1

def dropped (p : Plan) : Lit := p.1.2

def witness (p : Plan) : Clause Nat := [p.2.1.1,p.2.2.1]

def remaining (r : Clause Nat) (d : Lit) : Clause Nat := r.filter (· != d)

def stable (o : Oracle) (ds : CNF Nat) (r : Clause Nat) (d : Lit) (m : Move) : Bool :=
  compatible o m.2 m.2 && ds.all fun s =>
    s == r || s.all fun z => !compatible o d z || (!compatible o m.1 z || compatible o m.2 z)

def read (p : Position) (r : Clause Nat) (d x : Lit) : Option Lit :=
  (remaining r d).find? fun y => stable p.1 p.2.1 r d (x,y)

def readWitness (p : Position) (r : Clause Nat) (d : Lit) (w : Clause Nat) : Option Plan :=
  if w.length == 2 then
    let x := w.getD 0 (0,false)
    let y := w.getD 1 (0,false)
    (read p r d x).bind fun u => (read p r d y).map fun v => ((r,d),((x,u),(y,v)))
  else none

def propose (p : Position) (r : Clause Nat) : Option Plan :=
  r.findSome? fun d =>
    if (remaining r d).length ≤ 2 then p.2.2.findSome? (readWitness p r d) else none

def Independent (o : Oracle) (p q : Plan) : Prop :=
  p = q ∨ compatible o (dropped p) (dropped q) = false ∨
    ∀ x ∈ [p.2.1,p.2.2], ∀ y ∈ [q.2.1,q.2.2], compatible o x.2 y.2 = true

def together (o : Oracle) (p q : Plan) : Bool :=
  p == q || (!compatible o (dropped p) (dropped q) ||
    [p.2.1,p.2.2].all fun x => [q.2.1,q.2.2].all fun y => compatible o x.2 y.2)

theorem together_exact (o : Oracle) (p q : Plan) :
    together o p q = true ↔ Independent o p q := by
  simp only [together,Independent,Bool.or_eq_true_iff,beq_iff_eq,Bool.not_eq_true',List.all_eq_true]

def trim (o : Oracle) (r : Clause Nat) : Clause Nat := r.filter fun l => compatible o l l

def prepare (f ms : CNF Nat) : Position :=
  let o := GuardImplicationTable.build f
  let live := ms.map (trim o)
  (o,(live.filter fun r => 2 < r.length,live.filter fun r => r.length == 2))

def plans (p : Position) : List Plan := p.2.1.filterMap (propose p)

def clauses (ps : List Plan) : CNF Nat := ps.map fun p => remaining (target p) (dropped p)

def project (f ms : CNF Nat) : Option (CNF Nat) :=
  let p := prepare f ms
  let ps := plans p
  if ps.all (fun q => ps.all (together p.1 q)) then some (f ++ clauses ps) else none

structure Valid (p : Position) (q : Plan) : Prop where
  selected : target q ∈ p.2.1
  witness_selected : witness q ∈ p.2.2
  small : (remaining (target q) (dropped q)).length ≤ 2
  outputs : ∀ m ∈ [q.2.1,q.2.2],m.2 ∈ remaining (target q) (dropped q) ∧
    stable p.1 p.2.1 (target q) (dropped q) m = true

private theorem listed_move {p : Position} {r : Clause Nat} {d x y : Lit}
    (h : read p r d x = some y) :
    y ∈ remaining r d ∧ stable p.1 p.2.1 r d (x,y) = true :=
  ⟨List.mem_of_find?_eq_some h,List.find?_some (p := fun y => stable p.1 p.2.1 r d (x,y)) h⟩

theorem propose_valid {p : Position} {r : Clause Nat} (inRows : r ∈ p.2.1) {q : Plan}
    (hit : propose p r = some q) : target q = r ∧ Valid p q := by
  obtain ⟨d,_,asked⟩ := List.exists_of_findSome?_eq_some hit
  by_cases short : (remaining r d).length ≤ 2
  · have query : p.2.2.findSome? (readWitness p r d) = some q := by
      simpa only [short,ite_true] using asked
    obtain ⟨w,hw,replied⟩ := List.exists_of_findSome?_eq_some query
    by_cases two : w.length = 2
    · obtain ⟨u,gotU,more⟩ := Option.bind_eq_some_iff.mp (by simpa only [readWitness,two,beq_self_eq_true,ite_true] using replied)
      obtain ⟨v,gotV,rfl⟩ := Option.map_eq_some_iff.mp more
      have shape : [w.getD 0 (0,false),w.getD 1 (0,false)] = w := by
        rcases w with _ | ⟨a,_ | ⟨b,tail⟩⟩
        · simp at two
        · simp at two
        · have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using two)
          subst tail
          rfl
      refine ⟨rfl,⟨inRows,by simpa only [witness,shape] using hw,short,?_⟩⟩
      intro m used
      rcases List.mem_pair.mp used with rfl | rfl
      · exact listed_move gotU
      · exact listed_move gotV
    · have no : (w.length == 2) = false := Bool.eq_false_iff.mpr (fun yes => two (beq_iff_eq.mp yes))
      simp [readWitness,no] at replied
  · simp [short] at asked

private theorem plans_valid {p : Position} {q : Plan} (used : q ∈ plans p) : Valid p q := by
  obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp used
  exact (propose_valid hr hit).2

private theorem plans_unique_target {p : Position} {a b : Plan} (ha : a ∈ plans p) (hb : b ∈ plans p)
    (same : target a = target b) : a = b := by
  obtain ⟨r,hr,gotR⟩ := List.mem_filterMap.mp ha
  obtain ⟨s,hs,gotS⟩ := List.mem_filterMap.mp hb
  have eq : r = s := (propose_valid hr gotR).1.symm.trans (same.trans (propose_valid hs gotS).1)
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
    ∀ r ∈ (prepare f ms).2.1 ++ (prepare f ms).2.2,∃ l∈r, l.eval a = true := by
  intro r used
  rcases List.mem_append.mp used with large | small
  all_goals
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((List.mem_filter.mp ‹r ∈ _›).1)
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp demands q hq)
    have litOn := (Literal.eval_eq_true_iff a l).mpr on
    exact ⟨l,List.mem_filter.mpr ⟨hl,compatible_model thin body litOn litOn⟩,litOn⟩

private theorem stable_diagonal {o : Oracle} {ds : CNF Nat} {r : Clause Nat} {d : Lit} {m : Move}
    (safe : stable o ds r d m = true) : compatible o m.2 m.2 = true :=
  (Bool.and_eq_true_iff.mp safe).1

private theorem stable_transfers {o : Oracle} {ds : CNF Nat} {r s : Clause Nat} {d z : Lit} {m : Move}
    (safe : stable o ds r d m = true) (hs : s ∈ ds) (other : s ≠ r) (hz : z ∈ s)
    (old : compatible o d z = true) (host : compatible o m.1 z = true) :
    compatible o m.2 z = true := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe).2 s hs
  have fits := (Bool.or_eq_true_iff.mp row).resolve_left (fun eq => other (beq_iff_eq.mp eq))
  simpa [old,host] using List.all_eq_true.mp fits z hz

private theorem symmetry {f : CNF Nat} (thin : Binary f) {x y : Lit}
    (h : compatible (GuardImplicationTable.build f) x y = true) :
    compatible (GuardImplicationTable.build f) y x = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  have denied : GuardImplicationTable.precedes (GuardImplicationTable.build f) y x.negate = true := by
    simpa [compatible] using no
  have forwards := (GuardImplicationTable.precedes_exact thin y x.negate).mp denied
  have backwards : GuardAnchorOrder.Precedes f x y.negate := by
    intro a body on
    by_contra missed
    have hy : Literal.eval a y = true := by
      by_cases onY : Literal.eval a y = true
      · exact onY
      · have offY := Bool.eq_false_of_not_eq_true onY
        rcases y with ⟨v,b⟩
        cases h : a v <;> cases b <;> simp_all [Std.Sat.Literal.negate,Literal.eval]
    have offX := forwards a body hy
    rcases x with ⟨v,b⟩
    cases h : a v <;> cases b <;> simp_all [Std.Sat.Literal.negate,Literal.eval]
  have bad := (GuardImplicationTable.precedes_exact thin x y.negate).mpr backwards
  simp [compatible,bad] at h

theorem project_sound {f ms out : CNF Nat} (thin : Binary f) (compiled : project f ms = some out)
    {a : Nat → Bool} (body : f.eval a = true) (demands : ms.eval a = true) : out.Satisfiable := by
  let p := prepare f ms
  let ps := plans p
  change (if ps.all (fun q => ps.all (together p.1 q)) then some (f ++ clauses ps) else none) = some out at compiled
  by_cases joined : ps.all (fun q => ps.all (together p.1 q)) = true
  · have form : some (f ++ clauses ps) = some out := by simpa only [joined,ite_true] using compiled
    rw [← Option.some.inj form]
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
      · have rule := (together_exact _ q r).mp (List.all_eq_true.mp (List.all_eq_true.mp joined q hq) r hr)
        rcases rule with same | impossible | outputs
        · subst r
          simpa [pick,qChanged,p,prepare] using stable_diagonal qm
        · have actual := compatible_model thin body qOn rOn
          rw [qChanged,rChanged] at actual
          exact (Bool.false_ne_true (impossible.symm.trans actual)).elim
        · exact (by simpa [pick,qChanged,rChanged,p,prepare] using outputs _ (mIn q) _ (mIn r))
      · have different : target r ≠ target q := by
          intro same
          have eq := plans_unique_target hr hq same
          exact rChanged (eq.symm ▸ qChanged)
        have first := compatible_model thin body qOn rOn
        rw [qChanged] at first
        have ans := stable_transfers qm (plans_valid hr).selected different (old_specs r hr).1
          first (compatible_model thin body (host q hq) rOn)
        simpa [pick,qChanged,rChanged,p,prepare] using ans
      · have different : target q ≠ target r := by
          intro same
          have eq := plans_unique_target hq hr same
          exact qChanged (eq.symm ▸ rChanged)
        have first := compatible_model thin body rOn qOn
        rw [rChanged] at first
        have ans := stable_transfers rm (plans_valid hq).selected different (old_specs q hq).1
          first (compatible_model thin body (host r hr) qOn)
        exact symmetry thin (by simpa [pick,qChanged,rChanged,p,prepare] using ans)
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
  · simp [joined] at compiled

theorem project_width {f ms out : CNF Nat} (thin : Binary f) (compiled : project f ms = some out) :
    Binary out := by
  let p := prepare f ms
  let ps := plans p
  change (if ps.all (fun q => ps.all (together p.1 q)) then some (f ++ clauses ps) else none) = some out at compiled
  by_cases joined : ps.all (fun q => ps.all (together p.1 q)) = true
  · have form : some (f ++ clauses ps) = some out := by simpa only [joined,ite_true] using compiled
    rw [← Option.some.inj form]
    intro r used
    rcases List.mem_append.mp used with base | shrunken
    · exact thin r base
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp shrunken
      exact (plans_valid hq).small
  · simp [joined] at compiled

#print axioms propose_valid
#print axioms project_sound
#print axioms project_width

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed
