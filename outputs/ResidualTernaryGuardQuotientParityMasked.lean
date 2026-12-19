import ResidualTernaryGuardQuotientParityBarrier
import ResidualTernaryGuardFeedbackK33
import ResidualSemanticSupportParityCatalogExamples

/-! Hide a single forbidden word of an odd-charge vertex behind an equal edge name. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity.Masked

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Finset
open ParityCuts.Bipartite
open CanonicalResidual.SemanticSupport
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords)

def scope (i : Vertex) : Names :=
  match i.val with
  | 0 => [0,1,2]
  | 1 => [3,4,5]
  | 2 => [6,7,8]
  | 3 => [0,3,6]
  | 4 => [1,4,7]
  | _ => [2,5,8]

def charge (i : Vertex) : Bool := i == 0

def originalCode (i : Vertex) : Form := ParityCatalog.block (scope i) (!charge i)

def renameEdge (v : Nat) : Nat := if v = 0 then 9 else v

def code (i : Vertex) : Form :=
  let base := originalCode i
  if i = 0 then (base.headD []).relabel renameEdge :: base.tail else base

def codes : Form := (List.finRange 6).flatMap code

def wire : Form := [[(0,false),(9,true)],[(9,false),(10,true)],[(10,false),(0,true)]]

def raw : Form := codes ++ wire

theorem wire_exact (a : Assignment) : wire.eval a = true ↔ a 0 = a 9 ∧ a 9 = a 10 := by
  cases x : a 0 <;> cases y : a 9 <;> cases z : a 10 <;>
    simp [wire,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z]

set_option maxRecDepth 12000 in
private theorem starting_frame : (prepare raw).1 = wire.map List.reverse := by decide +kernel

private theorem frame (a : Assignment) : (prepare raw).1.eval a = true ↔ wire.eval a = true := by
  rw [starting_frame,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [Clause.eval_eq_true_iff,List.mem_reverse]

private theorem incidence_eq (i : Vertex) : Multigraph.incidence ends i =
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

private theorem triple_code (x y z : Nat) (p : Bool) (a : Assignment) :
    (ParityCatalog.block [x,y,z] (!p)).eval a = true ↔
      (a x ^^ (a y ^^ a z)) = p := by
  cases p <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [ParityCatalog.block,ParityCatalog.parityWords,bitWords,Constraint.forbidClause,wordParity,
      CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

private theorem original_exact (i : Vertex) (a : Assignment) :
    (originalCode i).eval a = true ↔ parityLaw ends charge i (a ∘ Fin.val) := by
  rw [parityLaw,parityOn_eq_sum,incidence_eq]
  fin_cases i <;>
    simp [originalCode,scope,Finset.sum_insert,Finset.sum_singleton,Bool.add_eq_xor,triple_code]

private theorem code_exact (i : Vertex) (a : Assignment) (wireModel : wire.eval a = true) :
    (code i).eval a = true ↔ parityLaw ends charge i (a ∘ Fin.val) := by
  have unchanged : a ∘ renameEdge = a := by
    funext v
    by_cases atZero : v = 0
    · subst v
      simpa [renameEdge] using ((wire_exact a).mp wireModel).1.symm
    · simp [renameEdge,atZero]
  have codeSame : (code i).eval a = (originalCode i).eval a := by
    by_cases special : i = 0
    · subst i
      rw [code,ite_eq_left rfl,CNF.eval_cons,Clause.eval_relabel,unchanged]
      rfl
    · simp [code,special]
  rw [codeSame,original_exact]

private def occurs (i : Vertex) : Eqn := ⟨scope i,charge i⟩

set_option maxRecDepth 12000 in
private theorem observed :
    (sourceEquations raw).all (fun e => ((List.finRange 6).filter (· != 0) |>.map occurs).contains e) = true := by
  decide +kernel

private theorem occurs_exact (i : Vertex) (a : Assignment) :
    (occurs i).Holds a ↔ parityLaw ends charge i (a ∘ Fin.val) := by
  rw [parityLaw,parityOn_eq_sum,incidence_eq]
  fin_cases i <;> simp [occurs,scope,AffineEquation.Holds,Finset.sum_insert,Finset.sum_singleton]

set_option maxRecDepth 12000 in
private theorem proper_cut (U : Finset Vertex) : 0 < U.card → U.card < 6 → 3 ≤ (cut U).card := by
  revert U
  decide +kernel

private theorem proper_extend (x y : Edge) (a : Edge → Bool) :
    ∃ b, Satisfies (parityLaw ends charge) ((univ : Finset Vertex).erase 0) b ∧ b x = a x ∧ b y = a y := by
  have repair : Repairable (parityLaw ends charge) cut := by
    intro U
    rw [cut_eq]
    exact parity_repair ends charge U
  obtain ⟨b,solved,same⟩ := ParityCuts.extendPins repair ((univ : Finset Vertex).erase 0) {x,y} a (by
    intro U inside small
    have few : U.card < 6 := (card_le_card inside).trans_lt (by decide)
    have upper : (cut U).card ≤ 2 := (card_le_card small).trans ((Finset.card_insert_le ..).trans (by simp))
    have empty : U = ∅ := Finset.card_eq_zero.mp (by
      by_contra! positive
      have tooMany := proper_cut U (Nat.pos_of_ne_zero positive) few
      omega)
    simp [empty,Satisfies])
  exact ⟨b,solved,same x (by simp),same y (by simp)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem recovered_checked :
    let es := recovered (legalize raw) (Learning.initial (prepare raw))
    (AffineEquation.mk [9,1,2] true) ∈ es ∧ XORSAT.solve es = false := by
  decide +kernel

theorem recovered_vertex :
    (AffineEquation.mk [9,1,2] true) ∈ recovered (legalize raw) (Learning.initial (prepare raw)) :=
  recovered_checked.1

theorem recovered_dead :
    XORSAT.solve (recovered (legalize raw) (Learning.initial (prepare raw))) = false :=
  recovered_checked.2

theorem decides : attempt raw = some false := attempt_first_rejects raw recovered_dead

theorem raw_unsat : ¬ raw.Satisfiable := by
  rintro ⟨a,ha⟩
  have model : codes.eval a = true ∧ wire.eval a = true := by
    simpa [raw,CNF.eval_append,Bool.and_eq_true] using ha
  have laws (i : Vertex) : parityLaw ends charge i (a ∘ Fin.val) :=
    (code_exact i a model.2).mp ((CNF.eval_flatMap_eq_true_iff ..).mp model.1 i (by simp))
  have even := Tseitin.parityOn_univ_eq_false_of_forall laws
  have odd : parityOn (univ : Finset Vertex) charge = true := by decide +kernel
  exact Bool.noConfusion (even.symm.trans odd)

private def canon (v : Nat) : Nat := if v = 9 ∨ v = 10 then 0 else v

private def coordinate (v : Nat) : Edge := ⟨canon v % 9,by omega⟩

private def glue (a : Assignment) (u : Edge → Bool) (v : Nat) : Bool :=
  if v < 11 then u (coordinate v) else a v

private theorem ground (v : Nat) (h : v < 9) : (coordinate v).val = v := by
  have notFresh : ¬ (v = 9 ∨ v = 10) := by omega
  simp [coordinate,canon,notFresh,Nat.mod_eq_of_lt h]

private theorem glue_read (a : Assignment) (t : Edge → Bool) : glue a t ∘ Fin.val = t := by
  funext e
  have idx : coordinate e.val = e := Fin.ext (ground _ e.isLt)
  change glue a t e.val = _
  simp [glue,show e.val < 11 by omega,idx]

private theorem glue_wire (a : Assignment) (t : Edge → Bool) : wire.eval (glue a t) = true := by
  have both : coordinate 0 = coordinate 9 ∧ coordinate 9 = coordinate 10 := by decide
  apply (wire_exact _).mpr
  simp [glue,both.1,both.2]

private theorem glue_keeps {a : Assignment} {t : Edge → Bool} {v : Nat} (base : wire.eval a = true)
    (agree : t (coordinate v) = (a ∘ Fin.val) (coordinate v)) : glue a t v = a v := by
  by_cases small : v < 11
  · rw [glue,ite_eq_left small,agree]
    change a (coordinate v).val = a v
    by_cases src : v < 9
    · rw [ground _ src]
    · have same := (wire_exact a).mp base
      have opts : v = 9 ∨ v = 10 := by omega
      rcases opts with rfl | rfl
      · exact same.1
      · exact same.1.trans same.2
  · simp [glue,small]

private def singletonOf (r : Clause Nat) : Block := Batch.DistinctPrefix.single (tripleOf r)

set_option maxRecDepth 12000 in
private theorem all_single : ((prepare raw).2).all (fun b => (raw.map singletonOf).contains b) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem shape_table : codes.all (fun c => decide (literals (tripleOf c) = c ∧ (c.map Prod.fst).Nodup)) = true := by
  decide +kernel

private theorem shape {c : Clause Nat} (hc : c ∈ codes) :
    literals (tripleOf c) = c ∧ (c.map Prod.fst).Nodup :=
  of_decide_eq_true (List.all_eq_true.mp shape_table c hc)

private theorem wire_group {c : Clause Nat} (hc : c ∈ wire) (a : Assignment) (yes : wire.eval a = true) :
    Model (singletonOf c) a := by
  apply (Batch.DistinctPrefix.single_model _ _).mpr
  have sat := (CNF.eval_eq_true_iff ..).mp yes c hc
  simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;>
    simp [literals,tripleOf,PhaseJoin.AffinePropagationBarrier.pickLiteral,List.getD,
      Clause.eval_cons,Literal.eval] at sat ⊢ <;> tauto

private theorem block_law {b : Block} (hb : b ∈ (prepare raw).2) :
    ∃ i, ∀ a : Assignment, wire.eval a = true → parityLaw ends charge i (a ∘ Fin.val) → Model b a := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp all_single b hb))
  rcases List.mem_append.mp hc with fromCode | fromWire
  · obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp fromCode
    refine ⟨i,fun a hw hi => (Batch.DistinctPrefix.single_model _ _).mpr ?_⟩
    rw [(shape fromCode).1]
    exact (CNF.eval_eq_true_iff ..).mp ((code_exact i a hw).mpr hi) c hr
  · exact ⟨0,fun a base _ => wire_group fromWire a base⟩

private def branch (v : Nat) (p : Bool) (a : Assignment) : Prop :=
  wire.eval a = true ∧ a v = p ∧
    Satisfies (parityLaw ends charge) (endpoints (coordinate v)) (a ∘ Fin.val)

theorem relative_patch : RelativePatch (prepare raw) branch := by
  refine ⟨fun _ _ _ a h => ⟨(frame a).mpr h.1,h.2.1⟩,?_,?_,?_⟩
  · intro v _ p
    let a : Assignment := fun _ => p
    have base : wire.eval a = true := (wire_exact a).mpr ⟨rfl,rfl⟩
    obtain ⟨t,here,hv,_⟩ := endpoints_extend charge (coordinate v) (coordinate v) (coordinate v) (a ∘ Fin.val)
    exact ⟨glue a t,glue_wire a t,glue_keeps base hv,by rwa [glue_read]⟩
  · intro v _ x y a start
    have base : wire.eval a = true := (frame a).mp start
    obtain ⟨t,here,hx,hy⟩ := endpoints_extend charge (coordinate v) (coordinate x) (coordinate y) (a ∘ Fin.val)
    exact ⟨glue a t v,glue a t,⟨glue_wire a t,rfl,by rwa [glue_read]⟩,glue_keeps base hx,glue_keeps base hy⟩
  · intro v _ p b hb c hc x y a before
    obtain ⟨i,lawB⟩ := block_law hb
    obtain ⟨j,lawC⟩ := block_law hc
    obtain ⟨t,here,hv,hx,hy,first,second⟩ := pinned_pair_extends charge (coordinate v) (coordinate x)
      (coordinate y) i j (a ∘ Fin.val) before.2.2
    have base := glue_wire a t
    exact ⟨glue a t,⟨base,(glue_keeps before.1 hv).trans before.2.1,by rwa [glue_read]⟩,
      glue_keeps before.1 hx,glue_keeps before.1 hy,
      lawB _ base (by rwa [glue_read]),lawC _ base (by rwa [glue_read])⟩

theorem two_name_completion : TwoNameCompletion (prepare raw) (sourceEquations raw) := by
  intro x y a start
  have base := (frame a).mp start
  obtain ⟨t,here,hx,hy⟩ := proper_extend (coordinate x) (coordinate y) (a ∘ Fin.val)
  refine ⟨glue a t,(frame _).mpr (glue_wire a t),?_,glue_keeps base hx,glue_keeps base hy⟩
  intro e he
  obtain ⟨i,hpos,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp observed e he))
  have other : i ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hpos).2
  apply (occurs_exact _ _).mpr
  rw [glue_read]
  exact here i (Finset.mem_erase.mpr ⟨other,Finset.mem_univ i⟩)

theorem old_frame (a : Assignment) (ha : wire.eval a = true) : (AffineExchange.state raw).1.eval a = true :=
  old_state_preserves_frame (f := raw) relative_patch two_name_completion a ((frame a).mpr ha)

private def witness (s : State) (v : Nat) (b : Block) : Bool :=
  (codes.map singletonOf).contains b &&
    (names b).all (fun x => (canon x != canon v) &&
      ((names b).all fun y => x == y || canon x != canon y) &&
      (s.2.any fun c => c != b && (names c).contains x))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
private theorem witness_table : (guards (prepare raw)).all
    (fun v => (prepare raw).2.any (witness (prepare raw) v)) = true := by decide +kernel

private theorem true_singleton {b : Block} (used : b ∈ codes.map singletonOf) :
    ∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  let r : Row := (tripleOf c,(0,false))
  refine ⟨r,(Batch.DistinctPrefix.single_block _ 0).symm,?_⟩
  have nd : ((literals (tripleOf c)).map Prod.fst).Nodup := by rw [(shape hc).1]; exact (shape hc).2
  simpa [r,literals,Feedback.ThreeDistinct,not_or,and_assoc] using nd

private theorem lift_names {b : Block} {v : Nat} (miss : ∀ w ∈ names b, canon w ≠ canon v)
    (inj : ∀ x ∈ names b, ∀ y ∈ names b, canon x = canon y → x = y) (a : Assignment) :
    ∃ t : Assignment, wire.eval t = true ∧ t v = false ∧ ∀ w ∈ names b, t w = a w := by
  classical
  let lookup (k : Nat) := if h : ∃ w ∈ names b, canon w = k then a (Classical.choose h) else false
  let t (w : Nat) := lookup (canon w)
  have seen : ¬ ∃ w ∈ names b, canon w = canon v := fun ⟨w,hw,h⟩ => miss w hw h
  refine ⟨t,(wire_exact _).mpr ⟨rfl,rfl⟩,by simp [t,lookup,seen],?_⟩
  intro w hw
  have good : ∃ x ∈ names b, canon x = canon w := ⟨w,hw,rfl⟩
  have spec := Classical.choose_spec good
  have who := inj _ spec.1 w hw spec.2
  simp [t,lookup,good,who]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem old_declines : AffineExchange.attempt raw = none := by
  change Learning.finish (AffineExchange.state raw) = none
  have live : (AffineExchange.state raw).1.Satisfiable :=
    ⟨fun _ => false,old_frame _ ((wire_exact _).mpr ⟨rfl,rfl⟩)⟩
  apply binary_finish_declines (s := AffineExchange.state raw) (AffineExchange.state_checked raw) live
  intro v hv
  have prior : v ∈ guards (prepare raw) := old_guards_within raw hv
  obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp witness_table v prior)
  rw [witness,Bool.and_eq_true] at yes
  have each (x : Nat) (hx : x ∈ names b) := List.all_eq_true.mp yes.2 x hx
  have separate (x : Nat) (hx : x ∈ names b) : canon x ≠ canon v :=
    bne_iff_ne.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each x hx)).1).1)
  have inject (x : Nat) (hx : x ∈ names b) (y : Nat) (hy : y ∈ names b) (same : canon x = canon y) : x = y := by
    have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each x hx)).1).2
    simpa [same] using (List.all_eq_true.mp check y hy)
  have used : b ∈ (AffineExchange.state raw).2 := hb
  have single : ∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r :=
    true_singleton (List.contains_iff_mem.mp yes.1)
  refine ⟨b,used,?_,single,?_⟩
  · intro x hx
    obtain ⟨c,hc,why⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (each x hx)).2
    exact ⟨c,hc,bne_iff_ne.mp (Bool.and_eq_true_iff.mp why).1,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp why).2⟩
  · intro a
    obtain ⟨t,base,bit,keep⟩ := lift_names separate inject a
    exact ⟨t,old_frame t base,bit,keep⟩

theorem separates : AffineExchange.attempt raw = none ∧ attempt raw = some false := ⟨old_declines,decides⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity.Masked
