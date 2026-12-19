import ResidualQuarticBinaryReturnNative
import ResidualNAEGuardClosureResolutionWidth

namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 1800000
set_option maxRecDepth 5200

def firstCut : Pair := ((1,true),(2,true))

private def rectangleRows (x y z w : Nat) (side : Bool) : CNF Nat :=
  [[(x,side),(y,side)],[(z,side),(w,side)],[(x,side),(z,side)],[(y,side),(w,side)],
   [(x,!side),(w,!side)],[(y,!side),(z,!side)]]

def sixRows : CNF Nat := rectangleRows 4 5 6 7 true

private def relaxedWitness (v : Nat) : Bool := decide (3 ≤ v)

theorem old_local_returns_miss :
    FourLiteralReturn.recover fano = [] ∧ rejects fano firstCut = false := by
  have oldReturn : FourLiteralReturn.recover fano = [] := by decide +kernel
  have model : (board fano firstCut).eval relaxedWitness = true := by decide +kernel
  exact ⟨oldReturn,Bool.eq_false_of_not_eq_true fun h =>
    (rejects_iff _ _).mp h ⟨relaxedWitness,model⟩⟩

theorem pinned_board_contains_six :
    ∀ r ∈ sixRows,∃ c ∈ board (buffer fano) firstCut,LiteralSelector.NAEMotif.sameRow c r = true := by
  have found : sixRows.all (fun r => (board (buffer fano) firstCut).any
      (fun c => LiteralSelector.NAEMotif.sameRow c r)) = true := by
    decide +kernel
  exact fun r hr => List.any_eq_true.mp (List.all_eq_true.mp found r hr)

private theorem complement_eq (a side : Bool) : (a == !side) = !(a == side) := by
  cases a <;> cases side <;> rfl

private theorem rectangle_rows_unsat (x y z w : Nat) (side : Bool) :
    ¬ (rectangleRows x y z w side).Satisfiable := by
  rintro ⟨a,sat⟩
  have all := (CNF.eval_eq_true_iff ..).mp sat
  have first := all [(x,side),(y,side)] (by simp [rectangleRows])
  have second := all [(z,side),(w,side)] (by simp [rectangleRows])
  have third := all [(x,side),(z,side)] (by simp [rectangleRows])
  have fourth := all [(y,side),(w,side)] (by simp [rectangleRows])
  have fifth := all [(x,!side),(w,!side)] (by simp [rectangleRows])
  have sixth := all [(y,!side),(z,!side)] (by simp [rectangleRows])
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false] at first second third fourth fifth sixth
  rw [complement_eq,complement_eq] at fifth sixth
  exact rectangle _ _ _ _ first second third fourth fifth sixth

theorem six_rows_unsat : ¬ sixRows.Satisfiable := rectangle_rows_unsat 4 5 6 7 true

private theorem reject_from_rows {f : CNF Nat} {e : Pair} {rows : CNF Nat}
    (contains : ∀ r ∈ rows,∃ c ∈ board f e,LiteralSelector.NAEMotif.sameRow c r = true)
    (impossible : ¬ rows.Satisfiable) : rejects f e = true := by
  apply (rejects_iff _ _).mpr
  intro ⟨a,model⟩
  apply impossible
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨c,hc,eq⟩ := contains r hr
  exact (LiteralSelector.NAEMotif.sameRow_eval eq a).symm.trans ((CNF.eval_eq_true_iff ..).mp model c hc)

theorem first_cut_found : rejects (buffer fano) firstCut = true :=
  reject_from_rows pinned_board_contains_six six_rows_unsat

private def cuts : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1,2,5,6,7),(1,3,5,7,6),(2,3,6,7,5)]

private def pairAt (p : Nat × Nat × Nat × Nat × Nat) (s : Bool) : Pair :=
  ((p.1,s),(p.2.1,s))

private def rowsAt (p : Nat × Nat × Nat × Nat × Nat) (s : Bool) : CNF Nat :=
  rectangleRows 4 p.2.2.1 p.2.2.2.1 p.2.2.2.2 s

def trianglePairs : List Pair := cuts.flatMap fun p => [pairAt p true,pairAt p false]

def triangleRows : CNF Nat := trianglePairs.map fun e => [e.1,e.2]

theorem triangle_learned : triangleRows ⊆ learned fano := by
  let verified := fun p s => (candidates fano).contains (pairAt p s) &&
    (rowsAt p s).all (fun r => (board (buffer fano) (pairAt p s)).any
      (fun c => LiteralSelector.NAEMotif.sameRow c r))
  have obtained : cuts.all (fun p => verified p true && verified p false) = true := by
    decide +kernel
  intro r hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp he
  have verified_case (s : Bool) (h : verified p s = true) : [(pairAt p s).1,(pairAt p s).2] ∈ learned fano := by
    obtain ⟨candidate,contained⟩ := Bool.and_eq_true_iff.mp h
    apply learned_pair (List.contains_iff_mem.mp candidate)
    apply reject_from_rows (rows := rowsAt p s) _ (rectangle_rows_unsat _ _ _ _ _)
    intro row used
    exact List.any_eq_true.mp (List.all_eq_true.mp contained row used)
  obtain ⟨positive,negative⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp obtained p hp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact verified_case true positive
  · exact verified_case false negative

attribute [local irreducible] triangleRows learned in
private theorem triangle_unsat : ¬ triangleRows.Satisfiable := by
  have noTriangle : TwoSAT.solve triangleRows = false := by decide +kernel
  have width : ∀ r ∈ triangleRows,r.length ≤ 2 := fun r hr => (learned_width fano r (triangle_learned hr)).le
  intro sat
  have yes := (TwoSAT.solve_eq_true_iff triangleRows).mpr ⟨width,sat⟩
  exact Bool.noConfusion (noTriangle.symm.trans yes)

private theorem mem_frame_of_learned {f : CNF Nat} {r : Clause Nat} (used : r ∈ learned f) :
    r ∈ frame f := by
  unfold frame
  exact List.mem_append_right _ used

attribute [local irreducible] reject frame learned triangleRows in
theorem fano_rejected : reject fano = true := by
  apply (reject_iff fano).mpr
  rintro ⟨a,sat⟩
  exact triangle_unsat ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp sat r (mem_frame_of_learned (triangle_learned hr))⟩

attribute [local irreducible] reject in
theorem fano_entry_refutes : solve fano = some false := by simp [solve,fano_rejected]

def twisted : CNF Nat :=
  LiteralSelector.NAEMotif.nae (1,false) (2,true) (3,true) ++ fano.drop 2

def twistedModel (v : Nat) : Bool := v == 4 || v == 5 || v == 6

theorem same_support : twisted.map (List.map Prod.fst) = fano.map (List.map Prod.fst) := by
  decide +kernel

theorem twisted_contrast : twisted.Satisfiable ∧ rejects (buffer twisted) firstCut = false ∧ reject twisted = false := by
  have model : twisted.eval twistedModel = true := by decide +kernel
  have notFirst : Clause.eval twistedModel [firstCut.1,firstCut.2] = false := by decide +kernel
  refine ⟨⟨twistedModel,model⟩,Bool.eq_false_of_not_eq_true ?_,Bool.eq_false_of_not_eq_true ?_⟩
  · intro h
    have follows : Clause.eval twistedModel [firstCut.1,firstCut.2] = true :=
      rejects_entails h ((buffer_eval _ _).trans model)
    exact Bool.noConfusion (notFirst.symm.trans follows)
  · exact fun h => reject_sound h ⟨twistedModel,model⟩

end CanonicalResidual.FourLiteralReturn.BinaryReturn.Controls
