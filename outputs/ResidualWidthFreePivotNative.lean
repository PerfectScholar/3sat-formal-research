import ResidualWidthFreePivot
import ResidualSinglePairSplit

/-! Bound binary storage by initial clause frames and the original flattened literal list. -/
namespace CanonicalResidual.WidthFreePivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := encPair encCNF encNat

theorem eligible_poly : ComputableInPolyTime eligible encInput encBool := by
  let len := length_list encRow
  have product := unary_mul' (len.comp (BoundedPivot.phase_poly false)) (len.comp (BoundedPivot.phase_poly true))
  exact unary_le' product (len.comp BoundedPivot.localRows_poly)

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f v => eligible (f,v)) (CNF.computableInPolyTime_vars encNat) eligible_poly

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  optionElimWithInput (body := fun f v => BoundedPivot.output (f,v)) pick_poly id' BoundedPivot.output_poly

private theorem sum_sublist {xs ys : List Nat} (sub : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction sub with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

private theorem encRow_subperm {r s : Clause Nat} (h : r.Subperm s) : (encRow r).length ≤ (encRow s).length := by
  obtain ⟨xs,order,sub⟩ := h
  change (encList encLit r).length ≤ (encList encLit s).length
  rw [length_encList,length_encList,← (order.map fun l => 2*(encLit l).length + 1).sum_nat]
  exact sum_sublist (sub.map _)

private theorem cnf_encoding (f : CNF Nat) :
    (encCNF f).length = 2 * (encRow f.flatten).length + f.length := by
  change (encList encRow f).length = 2 * (encList encLit f.flatten).length + f.length
  have append (r s : Clause Nat) : (encList encLit (r ++ s)).length =
      (encList encLit r).length + (encList encLit s).length := by
    simp only [length_encList,List.map_append,List.sum_append]
  induction f with
  | nil => rfl
  | cons r fs ih =>
    rw [length_encList encRow (r :: fs),List.map_cons,List.sum_cons,← length_encList encRow fs,
      List.flatten_cons,append,List.length_cons,ih]
    change 2 * (encList encLit r).length + 1 + _ = _
    omega

theorem row_in_flatten {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) : r.Sublist f.flatten := by
  induction f with
  | nil => simp at hr
  | cons s fs ih =>
    rw [List.flatten_cons]
    rcases List.mem_cons.mp hr with same | inside
    · exact same ▸ (List.prefix_append s fs.flatten).sublist
    · exact (ih inside).trans (List.sublist_append_right _ _)

theorem encoding_bound {f g : CNF Nat} (count : g.length ≤ f.length)
    (ancestry : ∀ r ∈ g, r.Subperm f.flatten) :
    (encCNF g).length ≤ f.length * (encCNF f).length := by
  let n := (encCNF f).length
  have perRow (r : Clause Nat) (hr : r ∈ g) : 2 * (encRow r).length + 1 ≤ n := by
    have noGrowth := encRow_subperm (ancestry r hr)
    have one := (List.length_pos_of_mem hr).trans_le count
    dsimp only [n]
    rw [cnf_encoding]
    omega
  have sumBound (xs : CNF Nat) (frames : ∀ r ∈ xs, 2 * (encRow r).length + 1 ≤ n) :
      (xs.map fun r => 2 * (encRow r).length + 1).sum ≤ xs.length * n := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      have head := frames r List.mem_cons_self
      have tail := ih (fun s hs => frames s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  change (encList encRow g).length ≤ f.length * n
  rw [length_encList]
  exact (sumBound g perRow).trans (Nat.mul_le_mul_right n count)

theorem iterate_encoding (f : CNF Nat) (n : Nat) :
    (encCNF (reduce^[n] f)).length ≤ f.length * (encCNF f).length := by
  have trace : let g := reduce^[n] f; g.length ≤ f.length ∧ ∀ r ∈ g, r.Subperm f.flatten := by
    induction n with
    | zero => exact ⟨le_rfl,fun _ hr => (row_in_flatten hr).subperm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(reduce_rows _).trans ih.1,reduce_row_subperm ih.2⟩
  exact encoding_bound trace.1 trace.2

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  let names := CNF.computableInPolyTime_vars encNat
  have rounds := (length_list encNat).comp names
  exact iterate rounds id' reduce_poly
    (PolyBounded.self.mul PolyBounded.self)
    (fun f n _ => (iterate_encoding f n).trans (Nat.mul_le_mul_right (encCNF f).length
      (length_le_length_encList encRow f)))

theorem staged_poly : ComputableInPolyTime staged encCNF encCNF :=
  prepare_poly.comp SinglePairPivot.prepare_poly

end CanonicalResidual.WidthFreePivot

namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

theorem widthFree_reveal_removes_splits (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3)
    (noEmpty : [] ∉ reveal f) (i : Nat) :
    sourceName (splitName i) ∉ (WidthFreePivot.staged (reveal f)).vars :=
  WidthFreePivot.staged_sparse_absent (reveal f) _ (reveal_split_occurrences f wide noEmpty i)

theorem widthFree_reveal_sat (f : CNF Nat) : (WidthFreePivot.staged (reveal f)).Satisfiable ↔ f.Satisfiable :=
  (WidthFreePivot.staged_sat _).trans (reveal_sat f)

theorem widthFree_reveal_poly : ComputableInPolyTime (WidthFreePivot.staged ∘ reveal) encCNF encCNF :=
  WidthFreePivot.staged_poly.comp reveal_poly

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.WidthFreePivot.prepare_poly
#print axioms CanonicalResidual.WidthFreePivot.iterate_encoding
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.widthFree_reveal_removes_splits
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.widthFree_reveal_sat
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.widthFree_reveal_poly
