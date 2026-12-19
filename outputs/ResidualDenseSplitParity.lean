import ResidualDenseRecoveryExact
import ResidualDenseRecoveryNative
import ResidualDenseHubTraceLower
import ResidualSplitTseitinNodup

/-! Recover the untagged split encoding under the complete-primal attachments. -/
namespace CanonicalResidual.DenseRecovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime BitString
open SemanticSupport
open DenseCore (complete originalName HasTwoRoots)

private theorem scramble_view {g f : CNF Nat} (shape : SplitAlign.Scrambled g f) : View g f := by
  constructor
  · intro r hr
    obtain ⟨q,hq,hs⟩ := SplitRetag.scrambled_row_forward shape hr
    exact ⟨q,hq,fun _ => hs.mem_iff⟩
  · intro r hr
    obtain ⟨q,hq,hs⟩ := SplitRetag.scrambled_row shape hr
    exact ⟨q,hq,fun _ => hs.mem_iff⟩

private theorem relocate {A : Type*} {R : A → A → Prop} {ys zs : List A} (order : ys.Perm zs) :
    ∀ {xs : List A}, List.Forall₂ R xs ys → ∃ ts, xs.Perm ts ∧ List.Forall₂ R ts zs := by
  induction order with
  | nil => intro xs h; cases h; exact ⟨[],.refl _, .nil⟩
  | cons a _ ih =>
    intro xs h
    cases h with
    | @cons b _ _ _ head tail =>
      obtain ⟨ts,move,matched⟩ := ih tail
      exact ⟨b::ts,move.cons _, .cons head matched⟩
  | swap a b zs =>
    intro xs h
    cases h with
    | @cons y _ _ _ first rest =>
      cases rest with
      | @cons x _ tail _ second matched =>
        exact ⟨x::y::tail,.swap _ _ _, .cons second (.cons first matched)⟩
  | trans first second ihFirst ihSecond =>
    intro xs h
    obtain ⟨ms,move,matched⟩ := ihFirst h
    obtain ⟨ts,last,endMatch⟩ := ihSecond matched
    exact ⟨ts,move.trans last,endMatch⟩

private theorem keeps_permutation (g : CNF Nat) (h : Nat) {r s : Clause Nat} (same : r.Perm s) :
    crosses g h r = crosses g h s := by
  rw [Bool.eq_iff_iff,crosses_iff,crosses_iff]
  simp only [same.mem_iff]

private theorem keeps_rows (g : CNF Nat) (h : Nat) {rs ss : CNF Nat} (rel : List.Forall₂ List.Perm rs ss) :
    List.Forall₂ List.Perm (rs.filter (crosses g h)) (ss.filter (crosses g h)) := by
  induction rel with
  | nil => exact .nil
  | @cons r s rs ss same tail ih =>
    have keep := keeps_permutation g h same
    cases b : crosses g h s with
    | false => simpa only [List.filter_cons,keep,b,Bool.false_eq_true,ite_false] using ih
    | true =>
      simpa only [List.filter_cons,keep,b,ite_true] using List.Forall₂.cons same ih

private theorem relabel_inj {A B : Type*} {name : A → B} (inj : Function.Injective name) :
    Function.Injective (Clause.relabel name) := by
  unfold Clause.relabel
  apply List.map_injective_iff.mpr
  rintro ⟨x,b⟩ ⟨y,c⟩ eq
  obtain ⟨same,sign⟩ := Prod.mk.inj eq
  exact Prod.ext (inj same) sign

theorem recover_scrambled {g f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (shape : SplitAlign.Scrambled g ((complete f).relabel ρ)) (nodup : f.Nodup) (roots : HasTwoRoots f) :
    ∃ out, recover g = some out ∧ SplitAlign.Scrambled out (f.relabel (ρ ∘ originalName)) := by
  have view : Image g f ρ := scramble_view shape
  let test := crosses g (ρ 0)
  let keep := (complete f).filter (fun r => test (r.relabel ρ))
  have untouched : keep.Perm (f.relabel originalName) := by
    have unique : keep.Nodup := (List.nodup_dedup _).filter _
    have origUnique : (f.relabel originalName).Nodup :=
      nodup.map (relabel_inj (DenseCore.shift_injective.comp SignedAttachments.sourceName_injective))
    apply (List.perm_ext_iff_of_nodup unique origUnique).mpr
    intro r
    constructor
    · intro hr
      obtain ⟨inside,selected⟩ := List.mem_filter.mp hr
      exact (crosses_iff_source inj view inside (fun _ => Iff.rfl)).mp selected
    · intro hr
      have inside : r ∈ complete f := DenseHub.source_sub hr
      exact List.mem_filter.mpr ⟨inside,(crosses_iff_source inj view inside (fun _ => Iff.rfl)).mpr hr⟩
  have placed : (((complete f).relabel ρ).filter test).Perm (f.relabel (ρ ∘ originalName)) := by
    have h := untouched.map (Clause.relabel ρ)
    simpa only [keep,CNF.relabel,List.filter_map,List.map_map,SplitRetag.relabel_comp,Function.comp_def] using h
  obtain ⟨ms,order,inner⟩ := shape
  obtain ⟨ts,perm,paired⟩ := relocate placed (keeps_rows g (ρ 0) inner)
  refine ⟨crossingRows g (ρ 0),?_,ts,(order.filter test).trans perm,paired⟩
  simp [recover,locate_image inj view roots,recoverAt,verified_image inj view]

def attemptSplitParity (f : CNF Nat) : Option Bool := (recover f).bind SplitRetag.combined

theorem attemptSplitParity_poly : ComputableInPolyTime attemptSplitParity encCNF (encOption encBool) := by
  let transfer := optionElimWithInput (body := fun (_ : CNF Nat) g => SplitRetag.combined g)
    recover_poly (const none) (SplitRetag.combined_poly.comp (snd encCNF encCNF))
  exact transfer.of_enc_eq (fun f => by cases h : recover f <;> simp [attemptSplitParity,h])

theorem attemptSplitParity_sound {f : CNF Nat} {b : Bool} (got : attemptSplitParity f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : recover f with
  | none => simp [attemptSplitParity,h] at got
  | some g =>
    exact (SplitRetag.combined_sound (by simpa [attemptSplitParity,h] using got)).trans (recover_sound h)

theorem attemptSplitParity_tseitin {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitRetag.SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) (many : 3 ≤ Fintype.card V)
    {g : CNF Nat} {ρ : Nat ↪ Nat}
    (roots : HasTwoRoots (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name))
    (shape : SplitAlign.Scrambled g
      ((complete (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name)).relabel ρ)) :
    attemptSplitParity g = some (!(parityOn Finset.univ charge)) := by
  have once := (SplitRetag.tseitin_nodup ends charge connected many).map (relabel_inj edgeName.injective)
  obtain ⟨out,found,restored⟩ := recover_scrambled ρ.injective shape (SplitRetag.nodup_split name once) roots
  let composed : SplitRetag.SplitName ↪ Nat :=
    ⟨ρ ∘ originalName ∘ name,ρ.injective.comp (DenseCore.shift_injective.comp
      (SignedAttachments.sourceName_injective.comp name.injective))⟩
  have form : (CNF.relabel name ((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF).relabel
      (ρ ∘ originalName) = ((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel composed := by
    simp only [CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp,composed]
    rfl
  rw [form] at restored
  simp only [attemptSplitParity,found,Option.bind_some]
  exact SplitRetag.combined_masked_tseitin ends charge edgeName composed connected restored

end CanonicalResidual.DenseRecovery
