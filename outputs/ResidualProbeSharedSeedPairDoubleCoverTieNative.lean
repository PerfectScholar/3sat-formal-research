import ResidualProbeSharedSeedPairDoubleCoverTie

/-! Bit-time accounting for finding a pin across all minimum double covers. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Pivot (Exact drop)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev P := encPair Es U
private abbrev O := encOption P
private abbrev D := encPair Es U
private abbrev Q := encPair D N
private abbrev S := encPair Es Es
private abbrev J := encPair S U

set_option maxHeartbeats 300000

theorem copies_poly : ComputableInPolyTime copies N Ns := by
  have left : ComputableInPolyTime leftCopy N N :=
    (binary_add' (id' (encIn := N)) id').of_enc_eq
      (fun v => congrArg N (by unfold leftCopy; omega))
  have right : ComputableInPolyTime rightCopy N N := binary_add' left (const 1)
  exact cons' left (cons' right (const ([] : List Nat)))

theorem eligible_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × Nat => eligible p.1.1 p.1.2 p.2) Q B := by
  let given := fst D N
  let v := snd D N
  let trimmed := Components.drop_poly.comp (given.fst'.prod (copies_poly.comp v))
  let smaller := pair_minimum_poly.comp trimmed
  let count := unary_add' (const (encIn := encPair Q U) 2) (snd Q U)
  let fixed := optionMapWithInput (f := fun (_ : (Edges × Nat) × Nat) n => 2+n) smaller count
  exact beq fixed ((optionSome U).comp given.snd')

-- Compose the verified routines without expanding their matching and list implementations.
attribute [local irreducible] eligible pairMinimum vertices

private theorem scan_poly : ComputableInPolyTime (fun p : (Edges × Edges) × Nat =>
      (vertices p.1.1).find? (eligible p.1.2 p.2)) J (encOption N) := by
  let data := fst S U
  have parameter : ComputableInPolyTime (fun p : (Edges × Edges) × Nat => (p.1.2,p.2)) J D :=
    data.snd'.prod (snd S U)
  have names : ComputableInPolyTime (fun p : (Edges × Edges) × Nat => vertices p.1.1) J Ns :=
    vertices_poly.comp data.fst'
  exact findWith eligible_poly parameter names

private theorem choose_poly : ComputableInPolyTime (fun p : Edges × Edges =>
    (pairMinimum p.2).elim none (fun base => (vertices p.1).find? (eligible p.2 base))) S (encOption N) := by
  have cost : ComputableInPolyTime (fun p : Edges × Edges => pairMinimum p.2) S (encOption U) :=
    pair_minimum_poly.comp (snd Es Es)
  exact optionElimWithInput (body := fun (p : Edges × Edges) (base : Nat) =>
    (vertices p.1).find? (eligible p.2 base)) cost (const (encOut := encOption N) none) scan_poly

theorem pick_poly : ComputableInPolyTime pick Es (encOption N) :=
  choose_poly.comp ((id' (encIn := Es)).prod lifted_poly)

theorem extra_poly : ComputableInPolyTime extra Es O := by
  let v := snd Es N
  let singleton := cons' v (const ([] : List Nat))
  let kept := Components.drop_poly.comp ((fst Es N).prod singleton)
  exact optionMapWithInput (f := fun es v => (drop es [v],1)) pick_poly (kept.prod (const 1))

theorem simplify_poly : ComputableInPolyTime simplify Es O := by
  have run := optionElimWithInput (body := fun (_ : Edges) q => some q) DoubleCover.simplify_poly
    extra_poly ((optionSome P).comp (snd Es P))
  exact run.of_enc_eq (fun es => by cases h : DoubleCover.simplify es <;> simp [simplify,h])

theorem close_poly : ComputableInPolyTime close Es P := Neighborhood.run_poly simplify_poly simplify_valid

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie
