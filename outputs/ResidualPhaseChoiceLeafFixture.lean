import ResidualPhaseChoiceLeafTable
import ResidualPhaseChoiceLeafNative

namespace CanonicalResidual.ProjectionWidth.ChoiceLeaf

open Cslib.Logic.PL
open BinaryAffine (Lit setup)
open ChoicePath (across compatible remaining ordered)

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def center : Clause Nat := [(0,true),(1,true),(2,true)]
def leaf (v : Nat) : Clause Nat := List.replicate 3 (v,true)
def starRows : CNF Nat := [center,leaf 3,leaf 4,leaf 5]

def forbid (a b : Nat) : Clause Nat := [(a,false),(b,false)]
def star : CNF Nat := [forbid 0 3,forbid 1 4,forbid 2 5] ++ starRows
def starSat : CNF Nat := [forbid 0 3,forbid 0 4,forbid 0 5] ++ starRows

private theorem edge (i : Fin 3) : across (setup star).2 center (leaf (i.val+3)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let l : Lit := (i.val,true)
  let k : Lit := (i.val+3,true)
  have left : l ∈ center := by fin_cases i <;> decide +kernel
  have right : k ∈ leaf (i.val+3) := by simp [k,leaf]
  have lScope : Unate.flip l ∈ BinaryAffine.boundary star := by fin_cases i <;> decide +kernel
  have kScope : Unate.flip k ∈ BinaryAffine.boundary star := by fin_cases i <;> decide +kernel
  obtain ⟨a,base,fit⟩ := (compatible_iff (BinaryAffine.binaryCore_width star) lScope kScope).mp
    (List.all_eq_true.mp (List.all_eq_true.mp yes l left) k right)
  have lx : a i.val = true := fit l (by simp)
  have ky : a (i.val+3) = true := fit k (by simp)
  have ban : forbid i.val (i.val+3) ∈ BinaryAffine.binaryCore star := by fin_cases i <;> decide +kernel
  have rejects : Clause.eval a (forbid i.val (i.val+3)) = false := by simp [forbid,Clause.eval_cons,Literal.eval,lx,ky]
  exact Bool.false_ne_true (rejects.symm.trans ((CNF.eval_eq_true_iff ..).mp base _ ban))

theorem star_permutation_fails {rows : CNF Nat} (perm : rows.Perm starRows) :
    ordered (setup star).2 rows = false :=
  three_neighbors_block_order
    (perm.mem_iff.mpr (by decide)) (perm.mem_iff.mpr (by decide))
    (perm.mem_iff.mpr (by decide)) (perm.mem_iff.mpr (by decide))
    (by decide) (edge 0) (edge 1) (edge 2)

theorem star_path_unknown : ChoicePath.attempt star = none := by
  have rows : remaining star = starRows := by decide +kernel
  have reordered : (remaining star).Perm starRows := by rw [rows]
  have no := star_permutation_fails reordered
  simp [ChoicePath.attempt,no]

private def positives : List Lit := [(0,true),(1,true),(2,true),(3,true),(4,true),(5,true)]

private theorem fixture_congr {f : CNF Nat} (rows : remaining f = starRows)
    (shape : ∀ r ∈ BinaryAffine.binaryCore f, ∃ u v : Nat, r = [(u,false),(v,false)])
    (visible : positives.all (fun l => (BinaryAffine.boundary f).contains (Unate.flip l)) = true) :
    attempt f = run (BinaryAffine.binaryCore f) starRows := by
  change run (BinaryAffine.summary (BinaryAffine.binaryCore f) (BinaryAffine.boundary f)) (remaining f) = _
  rw [rows]
  have audit : starRows.all (fun r => r.all positives.contains) = true := by decide +kernel
  apply run_congr (alphabet := positives) (fun r hr l hl =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp audit r hr) l hl))
  intro ls _ sub
  apply negative_pairs_blocked shape (fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp visible l (sub hl)))
  intro l hl
  have allTrue : positives.all Prod.snd = true := by decide +kernel
  exact List.all_eq_true.mp allTrue l (sub hl)

theorem star_leaf_answer : attempt star = some true := by
  have shape (r : Clause Nat) (hr : r ∈ BinaryAffine.binaryCore star) :
      ∃ u v : Nat, r = [(u,false),(v,false)] := by
    change r ∈ [forbid 0 3,forbid 1 4,forbid 2 5] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩
  rw [fixture_congr (by decide +kernel) shape (by decide +kernel)]
  decide +kernel

theorem star_sat_answer : attempt starSat = some false := by
  have shape (r : Clause Nat) (hr : r ∈ BinaryAffine.binaryCore starSat) :
      ∃ u v : Nat, r = [(u,false),(v,false)] := by
    change r ∈ [forbid 0 3,forbid 0 4,forbid 0 5] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩
  rw [fixture_congr (by decide +kernel) shape (by decide +kernel)]
  decide +kernel

theorem star_comparison : ChoicePath.attempt star = none ∧ refute star = some true ∧ ¬ star.Satisfiable := by
  exact ⟨star_path_unknown,by simp [refute,star_leaf_answer],(attempt_exact star_leaf_answer).mp rfl⟩

end CanonicalResidual.ProjectionWidth.ChoiceLeaf

#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.star_permutation_fails
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.star_sat_answer
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.star_comparison
