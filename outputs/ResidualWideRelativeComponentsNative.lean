import ResidualWideRelativeComponents

namespace CanonicalResidual.WideRelativeCompletion.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open Entry.Exterior (Batch Report collect collect_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Nss := encList Ns
private abbrev Lit := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev T := encPair C Reps
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption B
private abbrev Os := encList O

set_option maxHeartbeats 1600000

theorem scaffold_poly : ComputableInPolyTime scaffold T C := by
  have literal : ComputableInPolyTime (fun v : Nat => (v,true)) N Lit :=
    id'.prod (const (encOut := B) true)
  have row : ComputableInPolyTime shape Ns R := map literal
  have reports := (map (row.comp (fst Ns (encPair Rs Rs)))).comp (snd C Reps)
  exact listAppend' (fst C Reps) reports

theorem blocks_poly : ComputableInPolyTime blocks T Nss :=
  cons' (const (encOut := Ns) []) (regions_poly.comp scaffold_poly)

theorem placed_poly : ComputableInPolyTime (fun q : List Nat × List Nat => placed q.1 q.2)
    (encPair Ns Ns) B := by
  let Q := encPair Ns Ns
  let ns := fst Ns Ns
  let sc := snd Ns Ns
  let empty := listIsEmpty' N
  let test := contains (fst Q N).fst' (snd Q N)
  let inside := allWithInput (test := fun (q : List Nat × List Nat) v => q.1.contains v) sc test
  exact bool_and' (beq (empty.comp sc) (empty.comp ns)) inside

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem piece_poly : ComputableInPolyTime (fun q : Batch × List Nat => piece q.1 q.2)
    (encPair T Ns) T := by
  let Q := encPair T Ns
  have literalNames : ComputableInPolyTime (fun c : Clause Nat => c.map Prod.fst) R Ns :=
    map (fst N B)
  let clauseTest := placed_poly.comp ((fst Q R).snd'.prod (literalNames.comp (snd Q R)))
  let scopeTest := placed_poly.comp ((fst Q Rep).snd'.prod (snd Q Rep).fst')
  have base := filterWithInput (test := fun (q : Batch × List Nat) (c : Clause Nat) =>
    placed q.2 (c.map Prod.fst)) (fst T Ns).fst' clauseTest
  have reports := filterWithInput (test := fun (q : Batch × List Nat) (r : Report) =>
    placed q.2 r.1) (fst T Ns).snd' scopeTest
  exact base.prod reports

private theorem merge_poly : ComputableInPolyTime Answers.mergeAnswers Os O := by
  let lost := contains (id' (encIn := Os)) (const (encOut := O) (some false))
  let every := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true)
    (id' (encIn := Os)) (beq (snd Os O) (const (encOut := O) (some true)))
  exact lost.ite (const (some false)) (every.ite (const (some true)) (const none))

theorem solve_with_poly (rankCap : Nat) :
    ComputableInPolyTime (fun q : Batch × List (List Nat) => solveWith rankCap q.1 q.2)
      (encPair T Nss) O := by
  let Q := encPair T Nss
  let feasible := (TwoSAT.computableInPolyTime_solve).comp (fst T Nss).fst'
  let run := (SharedPivot.decide_poly rankCap).comp (piece_poly.comp
    ((fst Q Ns).fst'.prod (snd Q Ns)))
  let results := mapWithInput (f := fun (q : Batch × List (List Nat)) ns =>
    SharedPivot.decide rankCap (piece q.1 ns)) (snd T Nss) run
  exact feasible.ite (merge_poly.comp results) (const (some false))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem solve_parts_poly (rankCap : Nat) : ComputableInPolyTime (solveParts rankCap) T O := by
  have input : ComputableInPolyTime (fun b : Batch => (b,blocks b)) T (encPair T Nss) :=
    (id' (encIn := T)).prod blocks_poly
  exact ((solve_with_poly rankCap).comp input).of_enc_eq (fun _ => rfl)

theorem decide_poly (rankCap : Nat) : ComputableInPolyTime (decide rankCap) T O :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_parts_poly rankCap) (SharedPivot.decide_poly rankCap)

theorem attempt_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (attempt rankCap phaseCap) M O :=
  (optionElimWithInput (body := fun (_ : State) q => decide rankCap q)
    (collect_poly rankCap phaseCap) (const (encOut := O) none)
    ((decide_poly rankCap).comp (snd M T))).of_enc_eq
    (fun s => by unfold attempt; cases collect rankCap phaseCap s <;> rfl)

end CanonicalResidual.WideRelativeCompletion.Components
