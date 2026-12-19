import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivot

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

open SignedSharing (Form Triple encForm encTriple)
open Pivot (Request requests pinMatches incident erase unpinned)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1950000

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encTriple
private abbrev F := encForm
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev C := encCNF
private abbrev Req := encPair N B
private abbrev R := encList Req
private abbrev V := encList N
private abbrev W := encList B
private abbrev P := encPair C (encPair N (encPair R R))
private abbrev A := encPair C (encPair N (encPair T T))
private abbrev D := encPair C (encPair N F)
private abbrev X := encPair Q N

attribute [local irreducible] seed allowed conflict
  Separator.PatternGuard.viable Pivot.erase Pivot.incident

theorem feasible_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Request => feasible p.1 p.2) (encPair C R) B := by
  let rs := snd C R
  have ns := (map (fst N B)).comp rs
  have bits := (map (snd N B)).comp rs
  exact Separator.PatternGuard.viable_poly.comp ((fst C R).prod (ns.prod bits))

theorem compatible_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat × List Request × List Request =>
      compatible p.1 p.2.1 p.2.2.1 p.2.2.2) P B := by
  let input := snd C (encPair N (encPair R R))
  let target := input.fst'
  let arms := input.snd'
  have lo := Pivot.pinMatches_poly.comp ((target.prod (const false)).prod arms.fst')
  have hi := Pivot.pinMatches_poly.comp ((target.prod (const true)).prod arms.snd')
  have kept := Pivot.unpinned_poly.comp (target.prod (listAppend' arms.fst' arms.snd'))
  exact bool_and' (bool_and' lo hi) (feasible_poly.comp ((fst C (encPair N (encPair R R))).prod kept))

theorem conflict_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat × Triple × Triple =>
      conflict p.1 p.2.1 p.2.2.1 p.2.2.2) A B := by
  let packed := encPair A B
  let left := fst packed B
  let q := left.fst'
  let lo := Pivot.requests_poly.comp (q.snd'.snd'.fst'.prod left.snd')
  let hi := Pivot.requests_poly.comp (q.snd'.snd'.snd'.prod (snd packed B))
  have each : ComputableInPolyTime (fun p : ((CNF Nat × Nat × Triple × Triple) × Bool) × Bool =>
      compatible p.1.1.1 p.1.1.2.1 (requests p.1.1.2.2.1 p.1.2) (requests p.1.1.2.2.2 p.2))
      (encPair packed B) B := compatible_poly.comp (q.fst'.prod (q.snd'.fst'.prod (lo.prod hi)))
  have inner := anyWithInput (test := fun (p : (CNF Nat × Nat × Triple × Triple) × Bool) b =>
    compatible p.1.1 p.1.2.1 (requests p.1.2.2.1 p.2) (requests p.1.2.2.2 b))
    (const (encOut := W) [false,true]) each
  refine (anyWithInput (test := fun (p : CNF Nat × Nat × Triple × Triple) a =>
    [false,true].any fun b => compatible p.1 p.2.1 (requests p.2.2.1 a) (requests p.2.2.2 b))
    (const (encOut := W) [false,true]) inner).of_enc_eq ?_
  intro q
  unfold conflict
  rfl

theorem allowed_poly : ComputableInPolyTime (fun p : CNF Nat × Nat × Form =>
    allowed p.1 p.2.1 p.2.2) D B := by
  let bundle := encPair D T
  let p := fst bundle T
  let s := snd bundle T
  have pair := conflict_poly.comp (p.fst'.fst'.prod (p.fst'.snd'.fst'.prod (p.snd'.prod s)))
  have check := allWithInput (test := fun (p : (CNF Nat × Nat × Form) × Triple) s =>
    !conflict p.1.1 p.1.2.1 p.2 s) (fst D T).snd'.snd' (bool_not.comp pair)
  exact (allWithInput (test := fun (p : CNF Nat × Nat × Form) r =>
    p.2.2.all fun s => !conflict p.1 p.2.1 r s) (snd C (encPair N F)).snd' check).of_enc_eq
    (fun p => by unfold allowed; rfl)

theorem exterior_poly :
    ComputableInPolyTime (fun p : Query × Nat => exterior p.1 p.2) X Q := by
  let q := fst Q N
  let p := snd Q N
  exact (Pivot.erase_poly.comp (q.fst'.prod p)).prod q.snd'

theorem eligible_poly : ComputableInPolyTime (fun p : Query × Nat => eligible p.1 p.2) X B := by
  let q := fst Q N
  let p := snd Q N
  have noHi := ComputableInPolyTime.bne p q.snd'.fst'
  have noLo := ComputableInPolyTime.bne p q.snd'.snd'
  have frame := seed_poly.comp exterior_poly
  have inside := Pivot.incident_poly.comp (q.fst'.prod p)
  have probe := allowed_poly.comp (frame.prod (p.prod inside))
  exact bool_and' (bool_and' noHi noLo) probe

theorem candidates_poly : ComputableInPolyTime candidates Q V :=
  (AutarkyProfile.dedup_poly N).comp (Pivot.names_poly.comp (fst F E))

theorem pick_poly : ComputableInPolyTime pick Q (encOption N) :=
  findWithInput (test := fun q p => eligible q p) candidates_poly eligible_poly

theorem step_poly : ComputableInPolyTime step Q Q := by
  have run := optionElimWithInput (body := fun q p => exterior q p) pick_poly id' exterior_poly
  exact run.of_enc_eq (fun q => by cases h : pick q <;> simp [step,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
