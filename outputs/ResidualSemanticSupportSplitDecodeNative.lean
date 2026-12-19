import ResidualSemanticSupportSplitDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.SemanticSupport.SplitDecode

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair encCNF R

private theorem original_poly : ComputableInPolyTime original encNat encBool :=
  beq (binary_mod' id' (const 2)) (const 0)

private theorem decodeLit_poly : ComputableInPolyTime decodeLit L L :=
  (binary_div' (fst encNat encBool) (const 2)).prod (snd encNat encBool)

private theorem segment_poly : ComputableInPolyTime segment R R := by
  have kept : ComputableInPolyTime (fun r : Clause Nat => r.filter fun l => original l.1) R R :=
    filterWithInput (id' (encIn := R)) (original_poly.comp (snd R L).fst')
  exact (map decodeLit_poly).comp kept

private theorem continues_poly : ComputableInPolyTime continues R encBool := by
  let E := encPair R L
  have tag : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => !original p.2.1 && p.2.2)
      E encBool :=
    bool_and' (bool_not.comp (original_poly.comp (snd R L).fst')) (snd R L).snd'
  exact anyWithInput id' tag

private theorem push_poly : ComputableInPolyTime push P encCNF := by
  let acc := fst encCNF R
  let row := snd encCNF R
  let payload := segment_poly.comp row
  let head := listHeadDWithInput acc (const (encOut := R) [])
  let tail := (listTail R).comp acc
  exact (continues_poly.comp row).ite (cons' (listAppend' payload head) tail) (cons' payload acc)

private theorem length_append {A : Type} (e : A ↪ List Bool) (xs ys : List A) :
    (encList e (xs ++ ys)).length = (encList e xs).length + (encList e ys).length := by
  simp [length_encList]

private theorem length_map_le {A : Type} (e : A ↪ List Bool) (f : A → A)
    (bound : ∀ x, (e (f x)).length ≤ (e x).length) (xs : List A) :
    (encList e (xs.map f)).length ≤ (encList e xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := bound x
    simp only [length_encList,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem length_sublist {A : Type} (e : A ↪ List Bool) {xs ys : List A} (h : xs.Sublist ys) :
    (encList e xs).length ≤ (encList e ys).length := by
  induction h with
  | slnil => rfl
  | cons x _ ih => simp only [length_encList,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons x _ ih => simp only [length_encList,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem length_decodeLit (l : Literal Nat) : (L (decodeLit l)).length ≤ (L l).length := by
  have half : (l.1 / 2).bits = l.1.bits.tail := by
    rw [← Nat.div2_val, Nat.div2_bits_eq_tail]
  simp only [decodeLit,length_encPair,encNat_apply,half,List.length_tail]
  omega

private theorem length_segment (r : Clause Nat) : (R (segment r)).length ≤ (R r).length :=
  (length_map_le L decodeLit length_decodeLit _).trans (length_sublist L List.filter_sublist)

private theorem length_push (f : CNF Nat) (r : Clause Nat) :
    (encCNF (push (f,r))).length ≤ (encCNF f).length + 2 * (R r).length + 1 := by
  have payload := length_segment r
  change (encList R (push (f,r))).length ≤ (encList R f).length + 2 * (R r).length + 1
  unfold push
  dsimp only
  split
  · cases f with
    | nil => simp; omega
    | cons c cs =>
      simp only [List.headD_cons,List.tail_cons,length_encList R,List.map_cons,List.sum_cons]
      have packed : (R (segment r ++ c)).length = (R (segment r)).length + (R c).length :=
        length_append L _ _
      rw [packed]
      omega
  · simp only [length_encList R,List.map_cons,List.sum_cons]
    omega

theorem recover_encoding (f : CNF Nat) : (encCNF (recover f)).length ≤ (encCNF f).length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have step := length_push (recover rs) r
    change (encList R (push (recover rs,r))).length ≤ (encList R (r::rs)).length
    change (encList R (recover rs)).length ≤ (encList R rs).length at ih
    change (encList R (push (recover rs,r))).length ≤ (encList R (recover rs)).length + 2 * (R r).length + 1 at step
    simp only [length_encList R,List.map_cons,List.sum_cons] at ih step ⊢
    omega

theorem recover_poly : ComputableInPolyTime recover encCNF encCNF := by
  unfold recover
  simp only [List.foldr_eq_foldl_reverse]
  apply foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := encCNF)
    (step := fun _ acc r => push (acc,r)) (growth := fun f => 2 * (encCNF f).length + 1) (const [])
  · refine ⟨(show ComputableInPolyTime List.reverse encCNF (encList R) from by fun_prop),?_,inferInstance,inferInstance⟩
    exact push_poly.comp ((fst (encPair encCNF encCNF) R).snd'.prod (snd (encPair encCNF encCNF) R))
  · refine ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
    intro f acc r hr
    have h := length_le_encList_of_mem R (List.mem_reverse.mp hr)
    have step := length_push acc r
    change (R r).length ≤ (encCNF f).length at h
    omega

theorem checkedRecover_poly : ComputableInPolyTime checkedRecover encCNF (encOption encCNF) := by
  have compare := beq (computableInPolyTime_toThreeSAT.comp recover_poly) id'
  exact compare.ite ((optionSome encCNF).comp recover_poly) (const none)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun _ wide => ParityCatalog.attempt wide) checkedRecover_poly
    (const none) (ParityCatalog.attempt_poly.comp (snd encCNF encCNF))
  apply run.of_enc_eq
  intro f
  cases h : checkedRecover f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.SplitDecode
