import ModThreeResidueLocalShareCheckNative

/-! Include proposal discovery, certificate checking, emission and the
exact-three syntax guard in the bit-time bound. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2100000
set_option maxRecDepth 20500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encElem
private abbrev CE := encCell
private abbrev CS := encList CE
private abbrev S := encSite
private abbrev P := encProposal
private abbrev PS := encList P
private abbrev SS := encList S
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev I := encPair CS S
private abbrev A := encPair N CS
private abbrev Q := encPair A PS

private abbrev PairRequest := List Cell × (Nat × Nat)
private abbrev ReductionInput := (Nat × List Cell) × List Proposal

private theorem local_pairs_poly :
    ComputableInPolyTime (fun a : F × F => localPairs a.1 a.2) (encPair E E) SS :=
  .of_finite _

attribute [local irreducible] localPairs readCell certified

private theorem pole_at_poly :
    ComputableInPolyTime (fun a : List Cell × Nat => (readCell a.1 a.2).pole)
      (encPair CS N) E := by
  have pole : ComputableInPolyTime Cell.pole CE E := by fun_prop
  exact pole.comp read_cell_poly

private theorem candidates_poly :
    ComputableInPolyTime (fun a : PairRequest => candidates a.1 a.2.1 a.2.2) I PS := by
  let start := fst CS S
  let slots := snd CS S
  let left := pole_at_poly.comp (start.prod slots.fst')
  let right := pole_at_poly.comp (start.prod slots.snd')
  let a := fst S S
  let b := snd S S
  have tag : ComputableInPolyTime (fun p : Site × Site => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      (encPair S S) P := (a.fst'.prod b.fst').prod (a.snd'.prod b.snd')
  exact mapWith tag slots (local_pairs_poly.comp (left.prod right))

attribute [local irreducible] candidates in
theorem pick_poly :
    ComputableInPolyTime (fun a : PairRequest => pick a.1 a.2.1 a.2.2) I (encOption P) :=
  findWith certified_poly (fst CS S) candidates_poly

private theorem place_poly :
    ComputableInPolyTime (fun a : Nat × Site => place a.1 a.2) (encPair N S) N := by
  let pair := snd N S
  exact binary_add' (binary_add' (fst N S) (binary_mul' (const 128) pair.fst')) pair.snd'

theorem plan_poly : ComputableInPolyTime (fun a : ReductionInput => plan a.1.1 a.1.2 a.2) Q SS := by
  let width := fst N P
  let p := snd N P
  have pair : ComputableInPolyTime (fun a : Nat × Proposal => (place a.1 a.2.1,place a.1 a.2.2))
      (encPair N P) S :=
    (place_poly.comp (width.prod p.fst')).prod (place_poly.comp (width.prod p.snd'))
  have chosen : ComputableInPolyTime (fun a : ReductionInput => a.2.filter (certified a.1.2)) Q PS :=
    filterWith certified_poly (fst A PS).snd' (snd A PS)
  exact mapWith pair (fst A PS).fst' chosen

theorem representative_poly :
    ComputableInPolyTime (fun a : List Site × Nat => representative a.1 a.2) (encPair SS N) N := by
  let J := encPair SS N
  let find := findWithInput (test := fun (a : List Site × Nat) (s : Site) => s.1 == a.2)
    (fst SS N) (beq (snd J S).fst' (fst J S).snd')
  have eliminate : ComputableInPolyTime
      (fun a : List Site × Nat => ((a.1.find? fun r => r.1 == a.2).elim a.2 Prod.snd)) J N :=
    optionElimWithInput (body := fun (_ : List Site × Nat) (p : Site) => p.2)
      find (snd SS N) (snd J S).snd'
  exact eliminate.of_enc_eq (fun a => by cases h : a.1.find? (fun r => r.1 == a.2) <;>
    simp [representative,h])

private theorem relabel_poly :
    ComputableInPolyTime (fun a : List Site × CNF Nat => a.2.relabel (representative a.1))
      (encPair SS C) C := by
  have literal : ComputableInPolyTime
      (fun p : List Site × Literal Nat => (representative p.1 p.2.1,p.2.2))
      (encPair SS L) L :=
    (representative_poly.comp ((fst SS L).prod (snd SS L).fst')).prod (snd SS L).snd'
  have row : ComputableInPolyTime
      (fun p : List Site × Clause Nat => p.2.relabel (representative p.1)) (encPair SS R) R :=
    mapWith literal (fst SS R) (snd SS R)
  exact mapWith row (fst SS C) (snd SS C)

theorem reduce_poly :
    ComputableInPolyTime (fun a : ReductionInput => reduce a.1.1 a.1.2 a.2) Q C := by
  let start := assemble_poly.comp (fst A PS)
  let candidate := relabel_poly.comp (plan_poly.prod start)
  exact (PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.comp candidate).ite
    candidate start

private theorem option_list_poly :
    ComputableInPolyTime (@Option.toList Proposal) (encOption P) PS := by
  let O := encOption P
  have compute : ComputableInPolyTime (fun a : Option Proposal => a.elim [] (fun p => [p])) O PS :=
    optionElimWithInput (body := fun (_ : Option Proposal) p => [p]) id' (const [])
      (cons' (snd O P) (const []))
  exact compute.of_enc_eq (by intro a; cases a <;> rfl)

attribute [local irreducible] pick reduce in
theorem share_between_poly :
    ComputableInPolyTime (fun a : (Nat × List Cell) × (Nat × Nat) =>
      shareBetween a.1.1 a.1.2 a.2.1 a.2.2) (encPair A S) C := by
  let base := fst A S
  let ask := base.snd'.prod (snd A S)
  exact reduce_poly.comp (base.prod (option_list_poly.comp (pick_poly.comp ask)))

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share
