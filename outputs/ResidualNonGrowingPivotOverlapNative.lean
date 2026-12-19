import ResidualNonGrowingPivotOverlap
import ResidualNonGrowingPivotNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.NonGrowingPivot.Overlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev T := encPair L P
private abbrev I := encPair C R
private abbrev Q := encPair C T
private abbrev W := encPair Q L

private theorem opposite_poly : ComputableInPolyTime (PropagationRepair.opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem mirrored_poly :
    ComputableInPolyTime (fun t : Anchor => mirrored t.1 t.2.1 t.2.2) T C := by
  let l := fst L P
  let m := (snd L P).fst'
  let r := (snd L P).snd'
  let row := cons' l (cons' m (cons' r (const [])))
  exact cons' row (cons' ((map opposite_poly).comp row) (const []))

private theorem common_poly : ComputableInPolyTime common T C := mirrored_poly

private theorem other_poly :
    ComputableInPolyTime (fun p : Anchor × Lit => other p.1 p.2) (encPair T L) C := by
  let anchor := fst T L
  let tail := snd T L
  let first := anchor.fst'
  let second := anchor.snd'.fst'
  let third := anchor.snd'.snd'
  have xy := mirrored_poly.comp (first.prod (second.prod tail))
  have xz := mirrored_poly.comp (first.prod (third.prod tail))
  have yz := mirrored_poly.comp (second.prod (third.prod tail))
  exact listAppend' (listAppend' xy xz) yz

private theorem included_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains) (encPair R R) B :=
  allWithInput (fst R R)
    (PureSweep.contains_poly.comp (((fst (encPair R R) L).snd').prod (snd (encPair R R) L)))

private theorem sameLiterals_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => sameLiterals p.1 p.2) (encPair R R) B :=
  bool_and' included_poly (included_poly.comp ((snd R R).prod (fst R R)))

private theorem clauseCovered_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => p.1.any (sameLiterals p.2)) I B :=
  anyWithInput (fst C R)
    (sameLiterals_poly.comp ((fst I R).snd'.prod (snd I R)))

theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => covered p.1 p.2)
    (encPair C C) B :=
  allWithInput (snd C C)
    (clauseCovered_poly.comp ((fst (encPair C C) R).fst'.prod (snd (encPair C C) R)))

private theorem anchor_poly : ComputableInPolyTime anchor R T := by
  let head := headD (encA := L) (encL := R) (0,false)
  let rest := tail (encA := L) (encL := R)
  exact head.prod ((head.comp rest).prod (head.comp (rest.comp rest)))

private theorem tailTest_poly : ComputableInPolyTime tailTest W B := by
  let data := fst Q L
  let tail := snd Q L
  let t := data.snd'
  let x := tail.fst'
  let neX := bool_not.comp (beq x t.fst'.fst')
  let neY := bool_not.comp (beq x t.snd'.fst'.fst')
  let neZ := bool_not.comp (beq x t.snd'.snd'.fst')
  let coverage := covered_poly.comp (data.fst'.prod (other_poly.comp (t.prod tail)))
  exact bool_and' (bool_and' (bool_and' neX neY) neZ) coverage

theorem tails_poly : ComputableInPolyTime tails Q R :=
  filterWithInput ((AutarkyProfile.dedup_poly L).comp ((flatten L).comp (fst C T))) tailTest_poly

private theorem baseTest_poly : ComputableInPolyTime baseTest I B := by
  let row := snd C R
  have len := decide_eq' ((length_list L).comp row) (const (encOut := encUnary) 3)
  exact bool_and' len (covered_poly.comp ((fst C R).prod (common_poly.comp (anchor_poly.comp row))))

private theorem firstTwo_poly : ComputableInPolyTime firstTwo R (encOption P) := by
  let head := headD (encA := L) (encL := R) (0,false)
  let pair := head.prod (head.comp (tail (encA := L) (encL := R)))
  exact ((unary_le' (const (encOut := encUnary) 2) (length_list L)).ite
    ((optionSome P).comp pair) (const none)).of_enc_eq (fun xs => by
      by_cases h : 2 ≤ xs.length <;> simp [firstTwo,h])

theorem offer_poly : ComputableInPolyTime offer I (encOption P) :=
  baseTest_poly.ite (firstTwo_poly.comp (tails_poly.comp ((fst C R).prod
    (anchor_poly.comp (snd C R))))) (const none)

theorem pick_poly : ComputableInPolyTime pick C (encOption P) :=
  findSome_poly id' offer_poly

private theorem substitute_poly : ComputableInPolyTime (fun p : Alias × Nat => substitute p.1 p.2)
    (encPair P N) (encPair N B) := by
  let a := fst P N
  let v := snd P N
  let choose := beq v a.snd'.fst'
  let sign := bool_xor.comp (a.fst'.snd'.prod a.snd'.snd')
  exact choose.ite (a.fst'.fst'.prod sign) (v.prod (const false))

private theorem renamed_literal_poly : ComputableInPolyTime
    (fun p : Alias × Lit => SignedPropagationSubstitution.rename (substitute p.1) p.2)
    (encPair P L) L := by
  let l := snd P L
  let address := substitute_poly.comp ((fst P L).prod l.fst')
  have bit := address.snd'.ite (bool_not.comp l.snd') l.snd'
  exact address.fst'.prod bit

private theorem relabel_poly : ComputableInPolyTime (fun p : CNF Nat × Alias => relabel p.2 p.1)
    (encPair C P) C := by
  let row := mapWithInput (f := fun (p : Alias × Clause Nat) l =>
    SignedPropagationSubstitution.rename (substitute p.1) l) (snd P R)
    (renamed_literal_poly.comp ((fst (encPair P R) L).fst'.prod (snd (encPair P R) L)))
  exact mapWithInput (f := fun (p : CNF Nat × Alias) r =>
    r.map (SignedPropagationSubstitution.rename (substitute p.2))) (fst C P)
    (row.comp ((fst (encPair C P) R).snd'.prod (snd (encPair C P) R)))

theorem contract_poly : ComputableInPolyTime (fun p : CNF Nat × Alias => contract p.1 p.2)
    (encPair C P) C := by
  let a := snd C P
  exact (beq a.fst'.fst' a.snd'.fst').ite (const ([[]] : CNF Nat))
    (normalize_poly.comp relabel_poly)

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := contract) pick_poly id' contract_poly

/-- Contract a detected overlap before using the non-growing resolution saturation. -/
def prepare (f : CNF Nat) : CNF Nat := NonGrowingPivot.prepare (step f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (NonGrowingPivot.prepare_sat (step f)).trans (step_sat f)

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  NonGrowingPivot.prepare_poly.comp step_poly

end CanonicalResidual.NonGrowingPivot.Overlap
