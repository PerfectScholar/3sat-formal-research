import ResidualPhaseSharedRelay
import ResidualPhaseChoiceNormalizedBarrier

namespace CanonicalResidual.ProjectionWidth.SharedRelay

open Cslib.Logic.PL
open BinaryAffine (Lit)
open ChoiceHelly

private def branches : List Branch :=
  [((0,true),(3,true)),((1,true),(4,true)),((2,true),(5,true))]

def standard (q : Clause Nat) : Plan := (branches,q)

def family (q : Clause Nat) (data : CNF Nat) : CNF Nat :=
  ExistenceBarrier.binary ++ (ExistenceBarrier.pivot.1 :: (branches.map (relay q) ++ data))

private theorem family_mem (q : Clause Nat) (data : CNF Nat) (r : Clause Nat) :
    r ∈ family q data ↔ r ∈ block (standard q) ∨ r ∈ data := by
  simp [family,block,standard,branches,ExistenceBarrier.binary,ExistenceBarrier.pivot,edge,
    Unate.flip,or_comm,or_left_comm]

private theorem family_names (q : Clause Nat) : names (standard q) = [0,1,2,3,4,5] := rfl

private theorem fresh_of_high {q : Clause Nat} {r : Clause Nat} (high : ∀ l ∈ r, 6 ≤ l.1) :
    touches (names (standard q)) r = false := by
  apply Bool.eq_false_iff.mpr
  intro tagged
  obtain ⟨l,hl,address⟩ := touches_iff.mp tagged
  have above := high l hl
  rw [family_names] at address
  simp only [List.mem_cons,List.not_mem_nil,or_false] at address
  omega

private theorem prefix_touched (q : Clause Nat) (r : Clause Nat) (hr : r ∈ family q []) :
    touches (names (standard q)) r = true := by
  simp only [family,branches,List.map_cons,List.map_nil,ExistenceBarrier.binary,ExistenceBarrier.pivot,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply touches_iff.mpr
  · exact ⟨(0,false),List.mem_cons_self,by rw [family_names]; decide⟩
  · exact ⟨(1,false),List.mem_cons_self,by rw [family_names]; decide⟩
  · exact ⟨(2,false),List.mem_cons_self,by rw [family_names]; decide⟩
  · exact ⟨(0,true),List.mem_cons_self,by rw [family_names]; decide⟩
  · exact ⟨(3,false),List.mem_cons_self,by rw [family_names]; decide⟩
  · exact ⟨(4,false),List.mem_cons_self,by rw [family_names]; decide⟩
  · exact ⟨(5,false),List.mem_cons_self,by rw [family_names]; decide⟩

theorem family_frame (q : Clause Nat) {data : CNF Nat}
    (high : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) : frame (family q data) (standard q) = data := by
  have composition : family q data = family q [] ++ data := rfl
  have none : (family q []).filter (fun r => !touches (names (standard q)) r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [prefix_touched q r hr]
  rw [frame,composition,List.filter_append,none,List.nil_append]
  apply List.filter_eq_self.mpr
  intro r hr
  simp [fresh_of_high (q := q) (high r hr)]

theorem family_candidate (q : Clause Nat) (data : CNF Nat) :
    candidate (family q data) ExistenceBarrier.pivot.1 = standard q := rfl

theorem family_admissible {q : Clause Nat} {data : CNF Nat}
    (w : q.length ≤ 3) (endHigh : ∀ l ∈ q, 6 ≤ l.1)
    (high : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) :
    admissible (family q data) (standard q) = true := by
  have arity : (standard q).1.isEmpty = false := rfl
  have disjoint : touches (names (standard q)) (standard q).2 = false := fresh_of_high endHigh
  have single : (names (standard q)).dedup.length = (names (standard q)).length := by
    rw [family_names]
    decide
  have allHere : (block (standard q)).all (family q data).contains = true := by
    apply List.all_eq_true.mpr
    intro r hr
    exact List.contains_iff_mem.mpr ((family_mem q data r).mpr (Or.inl hr))
  have localOnly : (family q data).all (fun r =>
      !touches (names (standard q)) r || (block (standard q)).contains r) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    rcases (family_mem q data r).mp hr with inBlock | inData
    · simp [inBlock]
    · simp [fresh_of_high (q := q) (high r inData)]
  have gain : (output (family q data) (standard q)).length < (family q data).length := by
    rw [output,family_frame q high]
    simp [family,ExistenceBarrier.binary,branches]
  have endWidth : (standard q).2.length ≤ 3 := w
  simp only [admissible,arity,disjoint,single,beq_self_eq_true,allHere,localOnly,
    decide_eq_true endWidth,decide_eq_true gain,Bool.not_false,Bool.and_self]

private theorem no_reverse_edge (q : Clause Nat) {data : CNF Nat}
    (high : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) (i : Fin 3) (l : Lit) :
    [(i.val,true),l] ∉ family q data := by
  intro used
  rcases List.mem_append.mp used with core | tail
  · simp only [ExistenceBarrier.binary,List.mem_cons,List.not_mem_nil,or_false] at core
    rcases core with h | h | h <;> simp at h
  · rcases List.mem_cons.mp tail with front | body
    · have lengths := congrArg List.length front
      simp [ExistenceBarrier.pivot] at lengths
    · rcases List.mem_append.mp body with link | dataRow
      · simp only [branches,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at link
        rcases link with h | h | h <;> simp [relay,Unate.flip] at h
      · have bound := high _ dataRow (i.val,true) List.mem_cons_self
        change 6 ≤ i.val at bound
        omega

private theorem wrong_polarity (q : Clause Nat) {data : CNF Nat}
    (high : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) (i : Fin 3)
    {r : Clause Nat} (used : (i.val,false) ∈ r) :
    admissible (family q data) (candidate (family q data) r) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have present := (admissible_spec pass).2.2.2.2.1
  let b : Branch := ((i.val,false), mate (family q data) (i.val,false))
  have hb : b ∈ (candidate (family q data) r).1 := List.mem_map_of_mem used
  have mr : edge b ∈ block (candidate (family q data) r) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hb))
  exact no_reverse_edge q high i b.2 (present mr)

theorem family_pick {q : Clause Nat} {data : CNF Nat}
    (w : q.length ≤ 3) (endHigh : ∀ l ∈ q, 6 ≤ l.1)
    (high : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) :
    pick (family q data) = some ExistenceBarrier.pivot.1 := by
  let f := family q data
  have h0 : admissible f (candidate f [(0,false),(3,true)]) = false :=
    wrong_polarity q high 0 List.mem_cons_self
  have h1 : admissible f (candidate f [(1,false),(4,true)]) = false :=
    wrong_polarity q high 1 List.mem_cons_self
  have h2 : admissible f (candidate f [(2,false),(5,true)]) = false :=
    wrong_polarity q high 2 List.mem_cons_self
  have yes : admissible f (candidate f ExistenceBarrier.pivot.1) = true := by
    change admissible (family q data) (candidate (family q data) ExistenceBarrier.pivot.1) = true
    rw [family_candidate]
    exact family_admissible w endHigh high
  change f.find? (fun r => admissible f (candidate f r)) = _
  have layout : f = [(0,false),(3,true)] :: [(1,false),(4,true)] :: [(2,false),(5,true)] ::
      ExistenceBarrier.pivot.1 :: (branches.map (relay q) ++ data) := rfl
  conv_lhs => rw [show f.find? (fun r => admissible f (candidate f r)) =
      ([(0,false),(3,true)] :: [(1,false),(4,true)] :: [(2,false),(5,true)] ::
        ExistenceBarrier.pivot.1 :: (branches.map (relay q) ++ data)).find?
        (fun r => admissible f (candidate f r)) from congrArg (fun rows : CNF Nat => rows.find? _) layout]
  simp only [List.find?_cons,h0,h1,h2,yes]

theorem family_advance {q : Clause Nat} {data : CNF Nat}
    (w : q.length ≤ 3) (endHigh : ∀ l ∈ q, 6 ≤ l.1)
    (high : ∀ r ∈ data, ∀ l ∈ r, 6 ≤ l.1) :
    advance (family q data) = q :: data := by
  rw [advance,family_pick w endHigh high]
  change output (family q data) (candidate (family q data) ExistenceBarrier.pivot.1) = _
  rw [family_candidate]
  exact congrArg (List.cons q) (family_frame q high)

theorem repeated_family (f : CNF Nat) :
    advance (ExistenceBarrier.formula f) = [(7,true),(7,true)] :: ExistenceBarrier.body f := by
  change advance (family [(7,true),(7,true)] (ExistenceBarrier.body f)) = _
  apply family_advance (by decide)
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hl
    subst l
    decide
  · exact fun _ hr _ hl => ExistenceBarrier.body_scope hr hl

theorem distinct_family (f : CNF Nat) :
    advance (NormalizedBarrier.formula f) = [(14,true),(16,true)] :: NormalizedBarrier.body f := by
  change advance (family [(14,true),(16,true)] (NormalizedBarrier.body f)) = _
  apply family_advance (by decide)
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> decide
  · exact fun _ hr _ hl => NormalizedBarrier.body_scope hr hl

theorem removes_six_rows (q : Clause Nat) (data : CNF Nat) :
    (family q data).length = (q :: data).length + 6 := by
  simp [family,ExistenceBarrier.binary,branches]

def differentEnds : CNF Nat :=
  ExistenceBarrier.binary ++
    [ExistenceBarrier.pivot.1,[(3,false),(7,true)],[(4,false),(8,true)],[(5,false),(7,true)],[(7,false)]]

theorem different_ends_refused :
    admissible differentEnds (candidate differentEnds ExistenceBarrier.pivot.1) = false := by
  decide +kernel

theorem different_ends_counterexample :
    differentEnds.Satisfiable ∧ ¬ CNF.Satisfiable [[(7,true)],[(7,false)]] := by
  refine ⟨⟨fun n => n == 1 || n == 4 || n == 8,by decide +kernel⟩,?_⟩
  rintro ⟨a,ok⟩
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at ok

end CanonicalResidual.ProjectionWidth.SharedRelay

#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.repeated_family
#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.distinct_family
#print axioms CanonicalResidual.ProjectionWidth.SharedRelay.different_ends_counterexample
