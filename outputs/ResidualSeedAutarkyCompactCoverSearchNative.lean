import ResidualSeedAutarkyCompactCoverSearch
import ResidualSeedAutarkyCompactPairedNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 11000
set_option maxHeartbeats 3800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair B B
private abbrev Ns := encList N
private abbrev Q := encPair C C
private abbrev M := encOption Ns
private abbrev O := encOption Cs

private theorem hits_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => hits p.1 p.2)
    (encPair N R) B := by
  let input := encPair N R
  let name := (fst input L).fst'
  let lit := (snd input L).fst'
  have side (b : Bool) := AutarkyWidth.rail_poly.comp (name.prod (const (encOut := B) b))
  unfold hits
  exact anyWithInput (test := fun (p : Nat × Clause Nat) l =>
    l.1 == AutarkyWidth.rail (p.1,true) || l.1 == AutarkyWidth.rail (p.1,false))
    (snd N R) (bool_or' (beq lit (side true)) (beq lit (side false)))

private theorem admits_poly : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat =>
    admits p.1.1 p.1.2 p.2) (encPair (encPair C R) N) B := by
  let root := fst (encPair C R) N
  let name := snd (encPair C R) N
  have lock := pins_poly.comp (name.prod (const (encOut := S) (false,false)))
  change ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat =>
    p.1.1.contains (pins p.2 (false,false)) && hits p.2 p.1.2) _ _
  exact bool_and' (contains root.fst' lock) (hits_poly.comp (name.prod root.snd'))

private theorem choices_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => choices p.1 p.2)
    (encPair C R) Ns := by
  have names := (map (decode_poly.comp (fst N B))).comp (snd C R)
  have valid := filterWithInput
    (test := fun (p : CNF Nat × Clause Nat) v => admits p.1 p.2 v) names admits_poly
  unfold choices
  exact (AutarkyProfile.dedup_poly N).comp valid

private theorem wideRows_poly : ComputableInPolyTime wideRows C C := by
  have wide : ComputableInPolyTime (fun r : Clause Nat => decide (2 < r.length)) R B :=
    unary_lt' (const 2) (length_list L)
  unfold wideRows
  exact filterWithInput (test := fun (_ : CNF Nat) r => decide (2 < r.length)) id'
    (wide.comp (snd C R))

private theorem remaining_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => remaining p.1 p.2)
    (encPair N C) C := by
  let input := encPair N C
  have query := bool_not.comp (hits_poly.comp ((fst input R).fst'.prod (snd input R)))
  unfold remaining
  exact filterWithInput (test := fun (p : Nat × CNF Nat) r => !hits p.1 r) (snd N C) query

private theorem search_poly (cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => search p.1 cap p.2) Q M := by
  let pending := snd C C
  let empty := (listIsEmpty' R).comp pending
  let done := const (encIn := Q) (encOut := M) (some [])
  induction cap with
  | zero =>
    exact (empty.ite done (const none)).of_enc_eq (fun p => by rcases p with ⟨g,rows⟩; cases rows <;> rfl)
  | succ cap ih =>
    have names := choices_poly.comp ((fst C C).prod (listHeadDWithInput pending (const [])))
    let input := encPair Q N
    let root := fst Q N
    let name := snd Q N
    have rest := remaining_poly.comp (name.prod root.snd')
    have later := ih.comp (root.fst'.prod rest)
    have extend : ComputableInPolyTime (fun p : ((CNF Nat × CNF Nat) × Nat) × List Nat =>
        p.1.2 :: p.2) (encPair input Ns) Ns :=
      cons' (name.comp (fst input Ns)) (snd input Ns)
    have tryTime := optionMapWithInput
      (f := fun (p : (CNF Nat × CNF Nat) × Nat) (vs : List Nat) => p.2 :: vs) later extend
    have visit := findSome_poly
      (offer := fun (p : CNF Nat × CNF Nat) v =>
        (search p.1 cap (remaining v p.2)).map (v :: ·)) names tryTime
    exact (empty.ite done visit).of_enc_eq (fun p => by rcases p with ⟨g,rows⟩; cases rows <;> rfl)

theorem least_poly (cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => least p.1 p.2 cap) Q M := by
  induction cap with
  | zero => exact search_poly 0
  | succ cap ih =>
    have keep := (optionSome Ns).comp (snd Q Ns)
    have select := optionElimWithInput
      (body := fun (_ : CNF Nat × CNF Nat) (vs : List Nat) => some vs)
      ih (search_poly (cap+1)) keep
    exact select.of_enc_eq (fun p => by cases h : least p.1 p.2 cap <;> simp [least,h])

/-- It is enough to construct at most a fixed number of pin layers. -/
private def boundedPins : Nat → List Nat → List (Clause Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | cap+1, v :: vs =>
    states.flatMap fun s => (boundedPins cap vs).map (fun rest => pins v s ++ rest)

private theorem boundedPins_exact {cap : Nat} {vs : List Nat} (size : vs.length ≤ cap) :
    boundedPins cap vs = pinSets vs := by
  induction cap generalizing vs with
  | zero =>
    cases vs with
    | nil => rfl
    | cons v vs => simp at size
  | succ cap ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      have small : vs.length ≤ cap := Nat.le_of_succ_le_succ size
      simp only [boundedPins,pinSets,ih small]

private theorem boundedPins_poly (cap : Nat) : ComputableInPolyTime (boundedPins cap) Ns C := by
  induction cap with
  | zero => exact const [[]]
  | succ cap ih =>
    let input := encPair Ns S
    have tail := ih.comp ((listTail N).comp (fst Ns S))
    have head := listHeadDWithInput (fst Ns S) (const 0)
    have ps := pins_poly.comp (head.prod (snd Ns S))
    have put : ComputableInPolyTime (fun p : (List Nat × State) × Clause Nat =>
        pins (p.1.1.headD 0) p.1.2 ++ p.2) (encPair input R) R :=
      listAppend' (ps.comp (fst input R)) (snd input R)
    have inner := mapWithInput
      (f := fun (p : List Nat × State) (rest : Clause Nat) => pins (p.1.headD 0) p.2 ++ rest)
      tail put
    have outer := flatMapWithInput
      (f := fun (vs : List Nat) (s : State) =>
        (boundedPins cap vs.tail).map (fun rest => pins (vs.headD 0) s ++ rest))
      (const (encOut := encList S) states) inner
    exact ((listIsEmpty' N).ite (const [[]]) outer).of_enc_eq (fun vs => by cases vs <;> rfl)

theorem plan_poly (cap : Nat) : ComputableInPolyTime (plan cap) C O := by
  let input := encPair C Ns
  have cover := (least_poly cap).comp ((id' (encIn := C)).prod wideRows_poly)
  have each := GuardAnchorChain.condition_poly.comp ((fst input R).fst'.prod (snd input R))
  have slices := mapWithInput
    (f := fun (p : CNF Nat × List Nat) (ps : Clause Nat) => GuardAnchorChain.condition (p.1,ps))
    ((boundedPins_poly cap).comp (snd C Ns)) each
  have choose := optionMapWithInput
    (f := fun (g : CNF Nat) vs =>
      (boundedPins cap vs).map (fun ps => GuardAnchorChain.condition (g,ps))) cover slices
  have unit : ComputableInPolyTime (fun g : CNF Nat => some [g]) C O :=
    (optionSome Cs).comp (cons' (id' (encIn := C)) (const []))
  have width : ComputableInPolyTime widthThree C B := computableInPolyTime_all_length_le 3
  refine (ClauseMinimum.narrow_poly.ite unit (width.ite choose (const none))).of_enc_eq ?_
  intro g
  by_cases small : ClauseMinimum.narrow g = true
  · simp [plan,small]
  · by_cases three : widthThree g = true
    · cases found : least g (wideRows g) cap with
      | none => simp [plan,small,three,found]
      | some cut =>
        simp [plan,small,three,found,coverSlices,boundedPins_exact (least_sound found).2]
    · simp [plan,small,three]

#print axioms least_poly
#print axioms plan_poly

end CanonicalResidual.SeedAutarky.Compact.Paired.CoverSearch
