import ResidualSignedChoiceHallMandatorySlots
import AffineConditionalSyndromeMatchedFibreNative

/-! Reduce mandatory slot coverage to one ordinary matching on explicit menus. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome.MatchedFibre (matched matched_exact matched_poly HasRepresentatives)

abbrev TokenQuery := List Nat × List Nat × List (List Nat)

def TokenFormed (q : TokenQuery) : Prop := q.1.Nodup ∧ q.2.1 ⊆ q.1 ∧ ∀ row ∈ q.2.2,row ⊆ q.1

abbrev Token (q : TokenQuery) := {v : Nat // v ∈ q.1.toFinset}

def demanded (q : TokenQuery) : Finset (Token q) := Finset.univ.filter (fun v => v.val ∈ q.2.1)

def tokenOptions (q : TokenQuery) (i : Fin q.2.2.length) : Finset (Token q) :=
  Finset.univ.filter (fun v => v.val ∈ q.2.2[i.val])

def optionalTokens (q : TokenQuery) : List Nat := q.1.filter (fun v => !q.2.1.contains v)

def paddedMenus (q : TokenQuery) : List (List Nat) :=
  q.2.2 ++ (List.range (q.1.length - q.2.2.length)).map (fun _ => optionalTokens q)

def positiveRows (body : List (List Nat)) : CNF Nat := body.map (fun row => row.map (fun v => (v,true)))

def mandatoryMatch (q : TokenQuery) : Bool := matched (positiveRows (paddedMenus q))

private theorem paddedCards {q : TokenQuery} (formed : TokenFormed q) :
    Fintype.card (Token q) = q.1.length := by
  change Fintype.card (↥q.1.toFinset) = q.1.length
  rw [Fintype.card_coe,List.toFinset_card_of_nodup formed.1]

private theorem eq_slots {q : TokenQuery} (formed : TokenFormed q) :
    HasRepresentatives (positiveRows (paddedMenus q)) ↔
      ∃ pick : Fin q.2.2.length ⊕ Padding (Fin q.2.2.length) (Token q) → Token q,
        Function.Injective pick ∧ ∀ i,pick i ∈ padded (demanded q) (tokenOptions q) i := by
  let body := positiveRows (paddedMenus q)
  have extraCount : Fintype.card (Token q) - Fintype.card (Fin q.2.2.length) = q.1.length - q.2.2.length := by
    rw [paddedCards formed,Fintype.card_fin]
  have total : q.2.2.length + (Fintype.card (Token q) - Fintype.card (Fin q.2.2.length)) = body.length := by
    rw [extraCount]
    simp [body,positiveRows,paddedMenus]
  let index := (finSumFinEquiv (m := q.2.2.length) (n := Fintype.card (Token q) - Fintype.card (Fin q.2.2.length))).trans
    (finCongr total)
  have reads (i : Fin body.length) : body[i.val].map Prod.fst = (paddedMenus q).getD i.val [] := by
    have bound : i.val < (paddedMenus q).length := by simpa [body,positiveRows] using i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    simp [body,positiveRows,List.map_map,Function.comp_def]
  have readLeft (i : Fin q.2.2.length) : body[(index (.inl i)).val].map Prod.fst = q.2.2[i.val] := by
    have position : (index (.inl i)).val = i.val := by simp [index,finSumFinEquiv_apply_left]
    have bound : i.val < (paddedMenus q).length := by
      have within := i.isLt
      simp only [paddedMenus,List.length_append,List.length_map,List.length_range]
      omega
    rw [reads,position,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    simp only [paddedMenus,List.getElem_append_left i.isLt,Option.getD_some]
  have readRight (i : Padding (Fin q.2.2.length) (Token q)) :
      body[(index (.inr i)).val].map Prod.fst = optionalTokens q := by
    have position : (index (.inr i)).val = q.2.2.length + i.val := by simp [index,finSumFinEquiv_apply_right,Fin.val_natAdd]
    have bound : q.2.2.length + i.val < (paddedMenus q).length := by
      have within : i.val < q.1.length - q.2.2.length := i.isLt.trans_le extraCount.le
      simp only [paddedMenus,List.length_append,List.length_map,List.length_range]
      omega
    rw [reads,position,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    simp only [paddedMenus,List.getElem_append_right (Nat.le_add_right _ _),List.getElem_map,Option.getD_some]
  have sound (i : Fin q.2.2.length ⊕ Padding (Fin q.2.2.length) (Token q)) {v : Nat}
      (used : v ∈ body[(index i).val].map Prod.fst) : v ∈ q.1 := by
    cases i with
    | inl j => rw [readLeft] at used; exact formed.2.2 _ (List.getElem_mem j.isLt) used
    | inr j => rw [readRight] at used; exact (List.mem_filter.mp used).1
  have offers (i : Fin q.2.2.length ⊕ Padding (Fin q.2.2.length) (Token q)) (v : Token q) :
      v.val ∈ body[(index i).val].map Prod.fst ↔ v ∈ padded (demanded q) (tokenOptions q) i := by
    cases i with
    | inl j => rw [readLeft]; simp [padded,tokenOptions]
    | inr j => rw [readRight]; simp [optionalTokens,padded,demanded,List.mem_toFinset.mp v.property]
  constructor
  · rintro ⟨pick,injective,legal⟩
    change ∀ i : Fin body.length, pick i ∈ body[i.val].map Prod.fst at legal
    let select i : Token q := ⟨pick (index i),List.mem_toFinset.mpr (sound i (legal (index i)))⟩
    exact ⟨select,fun i j eq => index.injective (injective (congrArg Subtype.val eq)),fun i => (offers i _).mp (legal (index i))⟩
  · rintro ⟨pick,injective,legal⟩
    let select (i : Fin body.length) := (pick (index.symm i)).val
    refine ⟨select,fun i j same => index.symm.injective (injective (Subtype.ext same)),fun i => ?_⟩
    have permitted := (offers (index.symm i) (pick (index.symm i))).mpr (legal (index.symm i))
    change select i ∈ body[i.val].map Prod.fst
    simpa only [index.apply_symm_apply] using permitted

theorem mandatoryMatch_exact {q : TokenQuery} (formed : TokenFormed q) :
    mandatoryMatch q = true ↔ matchesRequired (demanded q) (tokenOptions q) :=
  (matched_exact _).trans ((eq_slots formed).trans required_matching_iff_padded.symm)

set_option maxHeartbeats 950000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev R := encList V
private abbrev C := encCNF
abbrev encTokenQuery : TokenQuery ↪ List Bool := encPair V (encPair V R)

theorem optionalTokens_poly : ComputableInPolyTime optionalTokens encTokenQuery V := by
  let data := fst encTokenQuery N
  let value := snd encTokenQuery N
  exact filterWithInput (test := fun (q : TokenQuery) v => !q.2.1.contains v) (fst V (encPair V R))
    (bool_not.comp (contains data.snd'.fst' value))

theorem paddedMenus_poly : ComputableInPolyTime paddedMenus encTokenQuery R := by
  let slots := fst V (encPair V R)
  let original := (snd V (encPair V R)).snd'
  have difference := unary_sub' ((length_list N).comp slots) ((length_list V).comp original)
  have copies := mapWithInput (f := fun (q : TokenQuery) (_ : Nat) => optionalTokens q)
    (unary_range' difference) (optionalTokens_poly.comp (fst encTokenQuery encUnary))
  exact listAppend' original copies

theorem positiveRows_poly : ComputableInPolyTime positiveRows R C :=
  map (map ((id' (encIn := N)).prod (const (encOut := B) true)))

theorem mandatoryMatch_poly : ComputableInPolyTime mandatoryMatch encTokenQuery B :=
  matched_poly.comp (positiveRows_poly.comp paddedMenus_poly)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
