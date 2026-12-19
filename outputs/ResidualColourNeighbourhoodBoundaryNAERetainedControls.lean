import ResidualColourNeighbourhoodBoundaryNAERetainedNative
import ResidualColourNeighbourhoodBoundaryNAEThreeArmLower
import ResidualNAEClosureFixtures

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 14500
set_option maxHeartbeats 1400000

private def fanoRows (changeSign : Bool) : Formula :=
  [[(1,true),(2,true),(3,true)],[(1,!changeSign),(4,true),(5,true)],
   [(1,true),(6,true),(7,true)],[(2,true),(4,true),(6,true)],
   [(2,true),(5,true),(7,true)],[(3,true),(4,true),(7,true)],[(3,true),(5,true),(6,true)]]

private def fanoMask : List Nat := [4,5,6,7]

private def fanoPins : List Nat := [1]

private def readFano (switched : Bool) : Formula :=
  [[(4,switched),(5,switched)],[(6,false),(7,false)],[(4,true),(6,true)],
   [(5,true),(7,true)],[(4,true),(7,true)],[(5,true),(6,true)]]

private theorem fano_reads (switched : Bool) :
    emit (fanoRows switched) fanoMask fanoPins.contains = readFano switched := by
  cases switched <;> decide +kernel

private theorem fano_conflict : ¬ (readFano false).Satisfiable := by
  rintro ⟨a,model⟩
  have off : a 4 = false ∨ a 5 = false := by
    have both := (CNF.eval_eq_true_iff ..).mp model [(4,false),(5,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using both
  have opposed : a 6 = false ∨ a 7 = false := by
    have both := (CNF.eval_eq_true_iff ..).mp model [(6,false),(7,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using both
  have force (v w : Nat) (hv : a v = false) (used : [(v,true),(w,true)] ∈ readFano false) :
      a w = true := by
    have row := (CNF.eval_eq_true_iff ..).mp model [(v,true),(w,true)] used
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,hv] using row
  have rise : a 6 = true ∧ a 7 = true := by
    rcases off with left | right
    · exact ⟨force 4 6 left (by decide),force 4 7 left (by decide)⟩
    · exact ⟨force 5 6 right (by decide),force 5 7 right (by decide)⟩
  exact opposed.elim (fun low => Bool.false_ne_true (low.symm.trans rise.1))
    (fun low => Bool.false_ne_true (low.symm.trans rise.2))

private theorem fano_witness : (readFano true).Satisfiable := by
  exact ⟨fun x => x == 4 || x == 5,by decide⟩

theorem matched_fano_queries :
    (fanoRows false).map (List.map Prod.fst) = (fanoRows true).map (List.map Prod.fst) ∧
      query (fanoRows false) fanoMask fanoPins = some false ∧
      query (fanoRows true) fanoMask fanoPins = some true := by
  have short (b : Bool) : ∀ r ∈ readFano b, r.length ≤ 2 := by
    cases b <;> unfold readFano <;> decide
  have first : TwoSAT.solve (readFano false) = false :=
    Bool.eq_false_iff.mpr (fun yes => fano_conflict ((PhaseEnvelopes.twoSAT_correct (short false)).mp yes))
  have second := (PhaseEnvelopes.twoSAT_correct (short true)).mpr fano_witness
  refine ⟨rfl,?_,?_⟩
  · have gate : widthTwo (readFano false) = true := by decide
    simp [query,fano_reads,gate,first]
  · have gate : widthTwo (readFano true) = true := by decide
    simp [query,fano_reads,gate,second]

theorem fano_mask_leaves_three (b : Bool) :
    (outsideNames (fanoRows b) (plan (fanoRows b))).length = 3 := by
  cases b <;> decide +kernel

theorem three_arm_projection_shared (pins : List Nat) :
    query ThreeArm.source [6,0] pins = some true ↔
      query ThreeArm.source [6] (setPin pins 0 false) = some true ∨
      query ThreeArm.source [6] (setPin pins 0 true) = some true := by
  exact query_after_absorption (f := ThreeArm.source) (h := [6]) (x := 0) (by decide) pins

theorem three_arm_full_tail_refused :
    fits ThreeArm.source [6,0,1] = false := by
  decide +kernel

#print axioms matched_fano_queries
#print axioms fano_mask_leaves_three
#print axioms three_arm_projection_shared
#print axioms three_arm_full_tail_refused

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

