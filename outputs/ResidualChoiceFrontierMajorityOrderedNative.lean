import ResidualChoiceFrontierMajorityOrdered
import ResidualChoiceFrontierMajorityTiesNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered

open Ties (Point active admissible word)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev G := encPair V V
private abbrev R := encList G
private abbrev J := encPair encUnary encUnary
private abbrev O := encPair V G

private theorem orientation_poly : ComputableInPolyTime orientation encUnary O := by
  let words := indices.map orientation
  have lookup : ComputableInPolyTime (fun i => words.getD i (orientation 5)) encUnary O :=
    listGetDWithInput (const words) id' (orientation 5)
  refine lookup.of_enc_eq ?_
  intro i
  by_cases small : i < 6
  · interval_cases i <;> rfl
  · have out : words.length ≤ i := by simpa [words,indices] using Nat.le_of_not_gt small
    have same : orientation i = orientation 5 := by
      obtain ⟨k,hk⟩ : ∃ k,i = k+6 := ⟨i-6,by omega⟩
      subst i
      rfl
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none out]
    exact congrArg O same

private theorem fits_poly :
    ComputableInPolyTime (fun p : List Point × Nat × Nat => fits p.1 p.2.1 p.2.2)
      (encPair R J) encBool := by
  let src := fst R J
  let ij := snd R J
  let x := orientation_poly.comp ij.fst'
  let y := orientation_poly.comp ij.snd'
  have a := contains src (x.fst'.prod y.fst')
  have b := contains src (x.snd'.fst'.prod y.snd'.fst')
  have c := contains src (x.snd'.snd'.prod y.snd'.snd')
  exact bool_and' (bool_and' a b) c

theorem alignments_poly : ComputableInPolyTime alignments R (encList J) := by
  let x := fst (encPair R encUnary) encUnary
  let j := snd (encPair R encUnary) encUnary
  have fit := fits_poly.comp (x.fst'.prod (x.snd'.prod j))
  have ends := filterWithInput (test := fun (p : List Point × Nat) j => fits p.1 p.2 j) (const indices) fit
  have edges := mapWithInput (f := fun (p : List Point × Nat) j => (p.2,j)) ends (x.snd'.prod j)
  exact flatMapWithInput (f := fun (rs : List Point) i =>
    (indices.filter (fits rs i)).map fun j => (i,j)) (const indices) edges

theorem links_poly : ComputableInPolyTime links R (encList J) := by
  have empty := beq alignments_poly (const ([] : List (Nat × Nat)))
  refine (empty.ite (const diagonal) alignments_poly).of_enc_eq ?_
  intro rs
  cases h : alignments rs <;> simp [links,h]

private theorem slot_poly :
    ComputableInPolyTime (fun p : Nat × Nat => slot p.1 p.2) (encPair encNat encUnary) encNat :=
  binary_add' (binary_mul' (const 6) (fst encNat encUnary))
    (unary_to_binary.comp (snd encNat encUnary))

theorem emit_poly :
    ComputableInPolyTime (fun p : Nat × Nat × List Point => emit p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat R)) F := by
  let input := encPair encNat (encPair encNat R)
  let p := fst input J
  let link := snd input J
  have a := slot_poly.comp (p.fst'.prod link.fst')
  have b := slot_poly.comp (p.snd'.fst'.prod link.snd')
  have head := cons' a (cons' b (const ([] : List Nat)))
  have rows := ((map Ties.word_poly).comp Ties.admissible_poly).comp p.snd'.snd'
  exact mapWithInput (f := fun (p : Nat × Nat × List Point) (q : Nat × Nat) =>
    ([slot p.1 q.1,slot p.2.1 q.2],(admissible p.2.2).map word))
    (links_poly.comp (snd encNat (encPair encNat R)).snd') (head.prod rows)

theorem constraints_poly : ComputableInPolyTime constraints T F := by
  let header := fst N (encList W)
  have u := listGetDWithInput header (const 0) 0
  have v := listGetDWithInput header (const 1) 0
  have two := beq ((length_list encNat).comp header) (const 2)
  have distinct := bool_not.comp (beq u v)
  have made := emit_poly.comp (u.prod (v.prod Ties.active_poly))
  refine ((bool_and' two distinct).ite made (const ([] : Network))).of_enc_eq ?_
  rintro ⟨_ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩,rs⟩
  · rfl
  · rfl
  · by_cases same : u = v <;> simp [constraints,same]
  · rfl

theorem carrier_poly : ComputableInPolyTime carrier F F :=
  flatMapWithInput (f := fun (_ : Network) t => constraints t) id' (constraints_poly.comp (snd F T))

theorem recognizes_poly : ComputableInPolyTime recognizes F encBool :=
  BlockSummary.check_poly.comp ((sweep_poly.comp carrier_poly).prod (const (([],[]) : List Nat × Word)))

theorem decideOrdered_poly : ComputableInPolyTime decideOrdered F (encOption encBool) := by
  have limited : ComputableInPolyTime (fun t : Table => decide (t.1.length ≤ 2)) T encBool :=
    unary_le' ((length_list encNat).comp (fst N (encList W))) (const 2)
  have rank := allWithInput (test := fun (_ : Network) t => decide (t.1.length ≤ 2)) id'
    (limited.comp (snd F T))
  have verdict := BlockSummary.check_poly.comp (sweep_poly.prod (const (([],[]) : List Nat × Word)))
  exact (bool_and' rank recognizes_poly).ite ((optionSome encBool).comp verdict) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered
