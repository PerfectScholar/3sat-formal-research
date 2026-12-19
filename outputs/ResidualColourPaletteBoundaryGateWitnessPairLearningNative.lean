import ResidualColourPaletteBoundaryGateWitnessPairLearningEntry
import ResidualColourPaletteBoundaryGateWitnessClosureNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Scope Table Setup)
open WitnessPairSeparator (Labels Pins)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev O := encOption B
private abbrev D := GuardImplicationTable.encRows
private abbrev Pair := encPair L L
private abbrev Es := encList Pair
private abbrev LabelsCode := encPair D (encPair R R)
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem viable_poly : ComputableInPolyTime WitnessSplit.viable (encPair D R) R := by
  let q := fst (encPair D R) L
  let l := snd (encPair D R) L
  exact filterWithInput (test := fun (p : Table × Clause Nat) l => Support.allowedPair p.1 l l)
    (snd D R) (Support.allowed_pair_poly.comp (q.fst'.prod (l.prod l)))

theorem edges_poly : ComputableInPolyTime edges LabelsCode Es := by
  let table := fst D (encPair R R)
  let roots := snd D (encPair R R)
  let left := viable_poly.comp (table.prod roots.fst')
  let right := viable_poly.comp (table.prod roots.snd')
  exact (WitnessPairSeparator.admissible_poly.comp (table.prod (left.prod right))).of_enc_eq (fun _ => rfl)

private theorem hits_poly : ComputableInPolyTime (fun q : Clause Nat × Pins => hits q.1 q.2)
    (encPair R Pair) B := by
  let c := fst R Pair
  let e := snd R Pair
  exact bool_or' (contains c e.fst') (contains c e.snd')

private theorem covers_poly : ComputableInPolyTime covers (encPair Es R) B := by
  let job := encPair (encPair Es R) Pair
  let c := (fst (encPair Es R) Pair).snd'
  let e := snd (encPair Es R) Pair
  have hit : ComputableInPolyTime (fun q : (Edges × Clause Nat) × Pins => hits q.1.2 q.2) job B :=
    hits_poly.comp (c.prod e)
  exact allWithInput (test := fun (p : Edges × Clause Nat) e => hits p.2 e) (fst Es R) hit

private theorem missing_poly : ComputableInPolyTime missing (encPair Es L) (encOption Pair) := by
  let p := fst (encPair Es L) Pair
  let e := snd (encPair Es L) Pair
  let single := cons' p.snd' (const (encOut := R) [])
  have outside := bool_not.comp (hits_poly.comp (single.prod e))
  exact findWithInput (test := fun (q : Edges × Literal Nat) e => !hits [q.2] e) (fst Es L) outside

private theorem through_poly : ComputableInPolyTime through (encPair Es L) C := by
  let base := snd Es L
  let job := encPair (encPair Es L) Pair
  let current := (fst (encPair Es L) Pair).snd'
  let e := snd (encPair Es L) Pair
  let nilRow := const (encIn := job) (encOut := R) []
  let row1 := cons' current (cons' e.fst' nilRow)
  let row2 := cons' current (cons' e.snd' nilRow)
  have both : ComputableInPolyTime (fun z : (Edges × Literal Nat) × Pins =>
      [[z.1.2,z.2.1],[z.1.2,z.2.2]]) job C :=
    cons' row1 (cons' row2 (const (encOut := C) []))
  have single : ComputableInPolyTime (fun p : Edges × Literal Nat => [[p.2]]) (encPair Es L) C :=
    cons' (cons' base (const (encOut := R) [])) (const (encOut := C) [])
  have machine := optionElimWithInput (body := fun (p : Edges × Literal Nat) (e : Pins) => [[p.2,e.1],[p.2,e.2]])
    missing_poly single both
  refine machine.of_enc_eq ?_
  intro q
  unfold through
  rfl

attribute [local irreducible] through

private theorem guesses_poly : ComputableInPolyTime guesses Es C := by
  have first := findWithInput (test := fun (_ : Edges) (_ : Pins) => true)
    (id' : ComputableInPolyTime id Es Es) (const true)
  let original := fst Es Pair
  let e := snd Es Pair
  let left := through_poly.comp (original.prod e.fst')
  let right := through_poly.comp (original.prod e.snd')
  have both := listAppend' left right
  have machine := optionElimWithInput
    (body := fun (es : Edges) (e : Pins) => through (es,e.1) ++ through (es,e.2))
    first (const (encOut := C) [[]]) both
  refine machine.of_enc_eq ?_
  intro es
  unfold guesses
  rfl

theorem cuts_poly : ComputableInPolyTime cuts Es C :=
  filterWithInput (test := fun (es : Edges) c => covers (es,c)) guesses_poly covers_poly

private theorem pair_cuts_poly : ComputableInPolyTime pairCuts LabelsCode C := cuts_poly.comp edges_poly

theorem conclusions_poly : ComputableInPolyTime conclusions H C := by
  let outer := encPair H R
  let q := fst outer R
  let r := snd outer R
  let params := (q.fst'.fst'.prod (q.snd'.prod r))
  have pairLists := flatMapWithInput
    (f := fun (p : Scope × Clause Nat) c => pairCuts (p.1.1,(p.2,c)))
    (fst H R).snd' (pair_cuts_poly.comp params)
  exact flatMapWithInput (f := fun (s : Scope) r => s.2.flatMap (fun c => pairCuts (s.1,(r,c))))
    (snd D C) pairLists

private theorem offer_poly : ComputableInPolyTime WitnessBinary.offer L L := by
  let doubled := binary_mul.comp ((const (2 : Nat)).prod (fst N B))
  let digit := (snd N B).ite (const (encOut := N) 1) (const 0)
  have machine := (binary_add' doubled digit).prod (const (encOut := B) true)
  refine machine.of_enc_eq ?_
  rintro ⟨n,b⟩
  cases b <;> rfl

theorem learned_poly : ComputableInPolyTime learned H C := by
  let unique := CanonicalResidual.AutarkyProfile.dedup_poly R
  let source := (fst D C).prod (unique.comp (snd D C))
  let rewrite := ComputableInPolyTime.map (ComputableInPolyTime.map offer_poly)
  have machine := rewrite.comp (unique.comp (conclusions_poly.comp source))
  exact machine.of_enc_eq (fun _ => rfl)

theorem strengthen_poly : ComputableInPolyTime strengthen H C :=
  listAppend' WitnessBinary.formula_poly learned_poly

private theorem verdict_poly : ComputableInPolyTime WitnessClosure.verdict C O := by
  have short : ComputableInPolyTime WitnessClosure.short R B := unary_le' (length_list L) (const 2)
  let lengthCheck := short.comp (snd C R)
  have many := filterWithInput (test := fun (_ : CNF Nat) r => WitnessClosure.short r)
    (id' : ComputableInPolyTime id C C) lengthCheck
  have checks := allWithInput (test := fun (_ : CNF Nat) r => WitnessClosure.short r)
    (id' : ComputableInPolyTime id C C) lengthCheck
  let bad := (GuardImplicationTable.build_poly.comp many).fst'
  let next := checks.ite (const (encOut := O) (some true)) (const none)
  have machine := bad.ite (const (some false)) next
  refine machine.of_enc_eq ?_
  intro f
  unfold WitnessClosure.verdict WitnessClosure.binary WitnessBinary.fits
  rfl

private theorem orElse_poly {α : Type} {enc : α ↪ List Bool} {first next : α → Option Bool}
    (one : ComputableInPolyTime first enc O) (other : ComputableInPolyTime next enc O) :
    ComputableInPolyTime (fun q => (first q).orElse fun _ => next q) enc O := by
  refine (optionElimWithInput (body := fun (_ : α) b => some b) one other
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro q
  cases first q <;> rfl

theorem solve_formula_poly : ComputableInPolyTime solveFormula C O :=
  (orElse_poly verdict_poly WitnessClosure.decide_formula_poly).of_enc_eq (fun _ => rfl)

private theorem solve_learned_poly : ComputableInPolyTime solveLearned (encPair H C) O := by
  let facts := snd H C
  let empty := (listIsEmpty' R).comp facts
  let formula := listAppend' (WitnessBinary.formula_poly.comp (fst H C)) facts
  have machine := empty.ite (const (encOut := O) none) (solve_formula_poly.comp formula)
  refine machine.of_enc_eq ?_
  intro q
  by_cases h : q.2.isEmpty = true <;> simp [solveLearned,h]

theorem decide_local_poly : ComputableInPolyTime decideLocal H O :=
  (solve_learned_poly.comp (id'.prod learned_poly)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] decideLocal WitnessSplit.components

theorem direct_poly : ComputableInPolyTime direct H O := by
  let table := (fst H C).fst'
  let rows := snd H C
  have phases := mapWithInput (f := fun (s : Scope) g => decideLocal (s.1,g))
    WitnessSplit.components_poly (decide_local_poly.comp (table.prod rows))
  have machine := WitnessSeparator.meet_answers_poly.comp phases
  refine machine.of_enc_eq ?_
  intro s
  unfold direct
  rfl

attribute [local irreducible] direct WitnessSplit.trim

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) (direct_poly.comp staged)
  refine machine.of_enc_eq ?_
  intro q
  unfold attempt
  rfl

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  exact (orElse_poly main WitnessClosure.run_bank_poly).of_enc_eq (fun _ => rfl)

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairLearning
