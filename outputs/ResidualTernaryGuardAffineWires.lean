import ResidualTernaryGuardAffineBinaryBarrier
import ResidualTernaryGuardFeedbackK33
import ResidualSemanticSupportParityCatalogExamples

/-! Replace each edge value by three copies linked by a directed implication cycle. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.Wires

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Finset
open ParityCuts.Bipartite
open CanonicalResidual.SemanticSupport
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)
open SemanticJointPivot (Binary)

def leftName (e : Edge) : Nat := 3*e.val

def rightName (e : Edge) : Nat := 3*e.val+1

def linkName (e : Edge) : Nat := 3*e.val+2

def wire (e : Edge) : Form :=
  [[(leftName e,false),(linkName e,true)],[(linkName e,false),(rightName e,true)],
    [(rightName e,false),(leftName e,true)]]

def wires : Form := (List.finRange 9).flatMap wire

def scope (i : Vertex) : Names :=
  match i.val with
  | 0 => [0,3,6]
  | 1 => [9,12,15]
  | 2 => [18,21,24]
  | 3 => [1,10,19]
  | 4 => [4,13,22]
  | _ => [7,16,25]

def charge (i : Vertex) : Bool := i == 0

def code (i : Vertex) : Form := ParityCatalog.block (scope i) (!charge i)

def codes : Form := (List.finRange 6).flatMap code

def raw : Form := codes ++ wires

def expected (i : Vertex) : Eqn := ⟨scope i,charge i⟩

theorem wire_exact (e : Edge) (a : Assignment) : (wire e).eval a = true ↔
    a (leftName e) = a (rightName e) ∧ a (rightName e) = a (linkName e) := by
  cases l : a (leftName e) <;> cases r : a (rightName e) <;> cases t : a (linkName e) <;>
    simp [wire,CNF.eval_cons,Clause.eval_cons,Literal.eval,l,r,t]

theorem wires_exact (a : Assignment) : wires.eval a = true ↔
    ∀ e, a (leftName e) = a (rightName e) ∧ a (rightName e) = a (linkName e) := by
  simp [wires,CNF.eval_flatMap_eq_true_iff,wire_exact]

set_option maxRecDepth 14000 in
theorem raw_parity_declines : ParityCatalog.attempt raw = none := by decide +kernel

set_option maxRecDepth 14000 in
private theorem frame : (prepare raw).1 = wires.map List.reverse := by decide +kernel

private theorem frame_eval (a : Assignment) : (prepare raw).1.eval a = true ↔ wires.eval a = true := by
  rw [frame,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [Clause.eval_eq_true_iff,List.mem_reverse]

set_option maxRecDepth 14000 in
private theorem known (i : Vertex) : expected i ∈ sourceEquations raw := by
  revert i
  decide +kernel

set_option maxRecDepth 14000 in
private theorem guard_names (e : Edge) : leftName e ∈ guards (prepare raw) ∧ rightName e ∈ guards (prepare raw) := by
  revert e
  decide +kernel

private theorem source_incidence (i : Vertex) : Multigraph.incidence ends i =
    (match i.val with
      | 0 => ({0,1,2} : Finset Edge)
      | 1 => {3,4,5}
      | 2 => {6,7,8}
      | 3 => {0,3,6}
      | 4 => {1,4,7}
      | _ => {2,5,8}) := by
  rw [← singleton_cut]
  revert i
  decide +kernel

private theorem transport (i : Vertex) (a : Assignment) (same : ∀ e, a (leftName e) = a (rightName e)) :
    (expected i).Holds a ↔ parityOn (Multigraph.incidence ends i) (a ∘ leftName) = charge i := by
  have h0 : a 1 = a 0 := (same 0).symm
  have h1 : a 4 = a 3 := (same 1).symm
  have h2 : a 7 = a 6 := (same 2).symm
  have h3 : a 10 = a 9 := (same 3).symm
  have h4 : a 13 = a 12 := (same 4).symm
  have h5 : a 16 = a 15 := (same 5).symm
  have h6 : a 19 = a 18 := (same 6).symm
  have h7 : a 22 = a 21 := (same 7).symm
  have h8 : a 25 = a 24 := (same 8).symm
  rw [parityOn_eq_sum,source_incidence]
  fin_cases i <;>
    simp [expected,AffineEquation.Holds,scope,Finset.sum_insert,Finset.sum_singleton,leftName,
      h0,h1,h2,h3,h4,h5,h6,h7,h8]

private theorem conflict {a : Assignment} (given : (sourceEquations raw).Holds a)
    (same : ∀ e, a (leftName e) = a (rightName e)) : False := by
  have full (i : Vertex) : parityOn (Multigraph.incidence ends i) (a ∘ leftName) = charge i :=
    (transport i a same).mp (given _ (known i))
  have even := Tseitin.parityOn_univ_eq_false_of_forall full
  have odd : parityOn (univ : Finset Vertex) charge = true := by decide +kernel
  exact Bool.noConfusion (even.symm.trans odd)

set_option maxHeartbeats 1000000 in
theorem first_round_refutes : ([] : Clause Nat) ∈ rounds (prepare raw) (sourceEquations raw) 1 := by
  let s := prepare raw
  let g := Learning.cycle (Learning.plan s) (Learning.initial s)
  let E := extend (guards s) (sourceEquations raw) g
  have valid : CheckedInput s := load_checked _
  have sub : g.Sublist (Learning.plan s).1.1 := List.filter_sublist
  have short : Binary g := fun r hr => ((BinaryCoreSummary.catalog_spec _ r).mp (sub.subset hr)).1
  have forces (a : Assignment) (yes : g.eval a = true) : wires.eval a = true := by
    apply (frame_eval a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    exact fun c hc => (CNF.eval_eq_true_iff ..).mp yes c (first_frame_contains valid.1 hc)
  have both (e : Edge) : (AffineEquation.mk [leftName e,rightName e] false) ∈ fromBinary (guards s) g := by
    have names := guard_names e
    apply (fromBinary_exact short).mpr
    refine ⟨pair_candidate names.1 names.2 false,fun a sat => ?_⟩
    have d := ((wires_exact a).mp (forces a sat) e).1
    simp [AffineEquation.Holds,d,Bool.add_eq_xor]
  have no : XORSAT.solve E = false := by
    apply Bool.eq_false_of_not_eq_true
    intro live
    obtain ⟨a,ok⟩ := (XORSAT.solve_eq_true_iff E).mp live
    have fromSource : (sourceEquations raw).Holds a := fun e he => ok e (List.mem_append_left _ he)
    apply conflict fromSource
    intro e
    have equation := ok _ (List.mem_append_right (sourceEquations raw) (both e))
    have eq : (a (leftName e) ^^ a (rightName e)) = false := by
      simpa [AffineEquation.Holds,Bool.add_eq_xor] using equation
    cases l : a (leftName e) <;> cases r : a (rightName e) <;> simp_all
  exact first_rejects (s := s) (es := sourceEquations raw) no

theorem decides : attempt raw = some false := first_rejection_sound raw first_round_refutes

private def singletonOf (c : Clause Nat) : Block := Batch.DistinctPrefix.single (tripleOf c)

set_option maxRecDepth 14000 in
private theorem all_single : ((prepare raw).2).all (fun b => (raw.map singletonOf).contains b) = true := by
  decide +kernel

private def coordinate (v : Nat) : Edge := ⟨(v/3)%9,by omega⟩

private theorem left_coord (e : Edge) : coordinate (leftName e) = e := by
  apply Fin.ext
  simp [coordinate,leftName,Nat.mod_eq_of_lt e.isLt]

private theorem right_coord (e : Edge) : coordinate (rightName e) = e := by
  apply Fin.ext
  have small := e.isLt
  change ((3*e.val+1)/3)%9 = e.val
  omega

private theorem link_coord (e : Edge) : coordinate (linkName e) = e := by
  apply Fin.ext
  have small := e.isLt
  change ((3*e.val+2)/3)%9 = e.val
  omega

private theorem left_bound (e : Edge) : leftName e < 27 := by unfold leftName; omega

private theorem right_bound (e : Edge) : rightName e < 27 := by unfold rightName; omega

private theorem link_bound (e : Edge) : linkName e < 27 := by unfold linkName; omega

private def glue (a : Assignment) (t : Edge → Bool) (v : Nat) : Bool :=
  if v < 27 then t (coordinate v) else a v

private theorem glue_wires (a : Assignment) (t : Edge → Bool) : wires.eval (glue a t) = true := by
  apply (wires_exact _).mpr
  intro e
  simp [glue,left_bound,right_bound,link_bound,left_coord,right_coord,link_coord]

private theorem glue_read (a : Assignment) (t : Edge → Bool) : glue a t ∘ leftName = t := by
  funext e
  change glue a t (leftName e) = _
  simp [glue,left_bound,left_coord]

private theorem glue_keeps {a : Assignment} {t : Edge → Bool} {v : Nat} (frame : wires.eval a = true)
    (agree : t (coordinate v) = (a ∘ leftName) (coordinate v)) : glue a t v = a v := by
  by_cases small : v < 27
  · have divsmall : v/3 < 9 := by omega
    let e := coordinate v
    have atIndex : e.val = v/3 := Nat.mod_eq_of_lt divsmall
    have options : v = leftName e ∨ v = rightName e ∨ v = linkName e := by
      simp only [leftName,rightName,linkName,atIndex]
      omega
    have wires' := (wires_exact a).mp frame e
    rw [glue,ite_eq_left small,agree]
    change a (leftName e) = a v
    rcases options with eq | eq | eq
    · rw [eq]
    · rw [eq]; exact wires'.1
    · rw [eq]; exact wires'.1.trans wires'.2
  · simp [glue,small]

private theorem triple_code (x y z : Nat) (p : Bool) (a : Assignment) :
    (ParityCatalog.block [x,y,z] (!p)).eval a = true ↔ (AffineEquation.mk [x,y,z] p).Holds a := by
  open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords) in
  cases p <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [ParityCatalog.block,ParityCatalog.parityWords,bitWords,Constraint.forbidClause,wordParity,
      CNF.eval_cons,Clause.eval_cons,Literal.eval,AffineEquation.Holds,Bool.add_eq_xor,hx,hy,hz]

private theorem code_exact (i : Vertex) (a : Assignment) : (code i).eval a = true ↔ (expected i).Holds a := by
  fin_cases i <;> exact triple_code _ _ _ _ a

set_option maxRecDepth 14000 in
private theorem code_shape : codes.all (fun c => decide (literals (tripleOf c) = c ∧ (c.map Prod.fst).Nodup)) = true := by
  decide +kernel

private theorem code_shape_mem {c : Clause Nat} (used : c ∈ codes) :
    literals (tripleOf c) = c ∧ (c.map Prod.fst).Nodup := of_decide_eq_true (List.all_eq_true.mp code_shape c used)

private theorem wire_block {c : Clause Nat} (used : c ∈ wires) (a : Assignment) (base : wires.eval a = true) :
    Model (singletonOf c) a := by
  apply (Batch.DistinctPrefix.single_model _ _).mpr
  have yes := (CNF.eval_eq_true_iff ..).mp base c used
  obtain ⟨e,_,hit⟩ := List.mem_flatMap.mp used
  simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl <;>
    simp [literals,tripleOf,PhaseJoin.AffinePropagationBarrier.pickLiteral,List.getD,
      Clause.eval_cons,Literal.eval] at yes ⊢ <;> tauto

private theorem block_law {b : Block} (hb : b ∈ (prepare raw).2) :
    ∃ i, ∀ a : Assignment, wires.eval a = true → parityLaw ends charge i (a ∘ leftName) → Model b a := by
  have got := List.contains_iff_mem.mp (List.all_eq_true.mp all_single b hb)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp got
  rcases List.mem_append.mp hc with vertex | eq
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp vertex
    refine ⟨i,fun a base law => ?_⟩
    apply (Batch.DistinctPrefix.single_model _ _).mpr
    rw [(code_shape_mem vertex).1]
    have eq := (transport i a (fun e => ((wires_exact a).mp base e).1)).mpr law
    exact (CNF.eval_eq_true_iff ..).mp ((code_exact i a).mpr eq) c used
  · exact ⟨0,fun a base _ => wire_block eq a base⟩

private def branch (v : Nat) (p : Bool) (a : Assignment) : Prop :=
  wires.eval a = true ∧ a v = p ∧
    Satisfies (parityLaw ends charge) (endpoints (coordinate v)) (a ∘ leftName)

theorem relative_patch : RelativePatch (prepare raw) branch := by
  refine ⟨fun _ _ _ a h => ⟨(frame_eval a).mpr h.1,h.2.1⟩,?_,?_,?_⟩
  · intro v _ p
    let a : Assignment := fun _ => p
    have base : wires.eval a = true := (wires_exact a).mpr (fun _ => ⟨rfl,rfl⟩)
    obtain ⟨t,here,hv,_⟩ := endpoints_extend charge (coordinate v) (coordinate v) (coordinate v) (a ∘ leftName)
    exact ⟨glue a t,glue_wires a t,glue_keeps base hv,by rwa [glue_read]⟩
  · intro v _ x y a start
    have base : wires.eval a = true := (frame_eval a).mp start
    obtain ⟨t,here,hx,hy⟩ := endpoints_extend charge (coordinate v) (coordinate x) (coordinate y) (a ∘ leftName)
    exact ⟨glue a t v,glue a t,⟨glue_wires a t,rfl,by rwa [glue_read]⟩,glue_keeps base hx,glue_keeps base hy⟩
  · intro v _ p b hb c hc x y a before
    obtain ⟨i,lawB⟩ := block_law hb
    obtain ⟨j,lawC⟩ := block_law hc
    obtain ⟨t,here,hv,hx,hy,first,second⟩ := pinned_pair_extends charge (coordinate v) (coordinate x)
      (coordinate y) i j (a ∘ leftName) before.2.2
    have base := glue_wires a t
    exact ⟨glue a t,⟨base,(glue_keeps before.1 hv).trans before.2.1,by rwa [glue_read]⟩,
      glue_keeps before.1 hx,glue_keeps before.1 hy,
      lawB _ base (by rwa [glue_read]),lawC _ base (by rwa [glue_read])⟩

private theorem checked : CheckedInput (prepare raw) := load_checked _

private theorem builds_frame (a : Assignment) (base : wires.eval a = true) :
    (Learning.learned (prepare raw)).1.eval a = true :=
  binary_learned_preserves_frame (s := prepare raw) relative_patch checked a ((frame_eval a).mpr base)

private theorem guard_sources (s : State) : guards (Learning.learned s) ⊆ guards s := by
  intro v hv
  rcases List.mem_append.mp (List.mem_dedup.mp hv) with onFrame | bank
  · obtain ⟨r,hr,p,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp onFrame)
    exact ((BinaryCoreSummary.catalog_spec _ r).mp ((Learning.rounds_sublist s _).subset hr)).2 (v,p) lit
  · exact List.mem_dedup.mpr (List.mem_append_right _ bank)

private def bad (s : State) (v : Nat) (b : Block) : Bool :=
  (codes.map singletonOf).contains b &&
    (names b).all (fun x => (x/3 != v/3) &&
      ((names b).all fun y => x == y || x/3 != y/3) &&
      (s.2.any fun c => c != b && (names c).contains x))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem witness_table : (guards (prepare raw)).all
    (fun v => (prepare raw).2.any (bad (prepare raw) v)) = true := by decide +kernel

private theorem code_single {b : Block} (used : b ∈ codes.map singletonOf) :
    ∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  let r : Row := (tripleOf c,(0,false))
  refine ⟨r,(Batch.DistinctPrefix.single_block _ 0).symm,?_⟩
  have nd : ((literals (tripleOf c)).map Prod.fst).Nodup := by
    rw [(code_shape_mem hc).1]; exact (code_shape_mem hc).2
  simpa [r,literals,Feedback.ThreeDistinct,not_or,and_assoc] using nd

private theorem stretch {b : Block} {v : Nat} (miss : ∀ w ∈ names b, w/3 ≠ v/3)
    (inj : ∀ x ∈ names b, ∀ y ∈ names b, x/3 = y/3 → x = y) (a : Assignment) :
    ∃ t : Assignment, wires.eval t = true ∧ t v = false ∧ ∀ w ∈ names b, t w = a w := by
  classical
  let lookup (k : Nat) := if h : ∃ w ∈ names b, w/3 = k then a (Classical.choose h) else false
  let t (w : Nat) := lookup (w/3)
  have seen : ¬ ∃ w ∈ names b, w/3 = v/3 := fun ⟨w,hw,h⟩ => miss w hw h
  refine ⟨t,(wires_exact _).mpr ?_,by simp [t,lookup,seen],?_⟩
  · intro e
    have hL : leftName e/3 = e.val := by simp [leftName]
    have hR : rightName e/3 = e.val := by unfold rightName; omega
    have hM : linkName e/3 = e.val := by unfold linkName; omega
    simp [t,hL,hR,hM]
  · intro w hw
    have good : ∃ x ∈ names b, x/3 = w/3 := ⟨w,hw,rfl⟩
    have spec := Classical.choose_spec good
    have who := inj _ spec.1 w hw spec.2
    simp [t,lookup,good,who]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem binary_declines : Learning.attempt raw = none := by
  change Learning.finish (Learning.learned (prepare raw)) = none
  have live : (Learning.learned (prepare raw)).1.Satisfiable := ⟨fun _ => false,
    builds_frame _ ((wires_exact _).mpr (fun _ => ⟨rfl,rfl⟩))⟩
  apply binary_finish_declines (s := Learning.learned (prepare raw)) (Learning.learned_checked checked) live
  intro v hv
  have prior : v ∈ guards (prepare raw) := guard_sources (prepare raw) hv
  obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp witness_table v prior)
  rw [bad,Bool.and_eq_true] at yes
  have each (x : Nat) (hx : x ∈ names b) := List.all_eq_true.mp yes.2 x hx
  have separate (x : Nat) (hx : x ∈ names b) : x/3 ≠ v/3 :=
    bne_iff_ne.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each x hx)).1).1)
  have inject (x : Nat) (hx : x ∈ names b) (y : Nat) (hy : y ∈ names b) (same : x/3 = y/3) : x = y := by
    have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each x hx)).1).2
    simpa [same] using (List.all_eq_true.mp check y hy)
  have used : b ∈ (Learning.learned (prepare raw)).2 := hb
  have one : ∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r :=
    code_single (List.contains_iff_mem.mp yes.1)
  refine ⟨b,used,?_,one,?_⟩
  · intro x hx
    obtain ⟨c,hc,why⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (each x hx)).2
    exact ⟨c,hc,bne_iff_ne.mp (Bool.and_eq_true_iff.mp why).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp why).2⟩
  · intro a
    obtain ⟨t,base,bit,keep⟩ := stretch separate inject a
    exact ⟨t,builds_frame t base,bit,keep⟩

theorem separates : Learning.attempt raw = none ∧ ParityCatalog.attempt raw = none ∧ attempt raw = some false :=
  ⟨binary_declines,raw_parity_declines,decides⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.Wires
