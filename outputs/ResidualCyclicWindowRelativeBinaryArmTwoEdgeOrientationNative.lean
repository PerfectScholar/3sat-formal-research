
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeOrientation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev Side := encPair U B
private abbrev Job := encPair Side G

private theorem size_poly : ComputableInPolyTime size U U :=
  unary_add' (unary_mul' (const 3) id') (const 2)

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2) (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

private theorem oppositeGuard_poly : ComputableInPolyTime oppositeGuard B N :=
  ComputableInPolyTime.of_finite _

private theorem path_poly : ComputableInPolyTime
    (fun p : (Nat × Bool) × Nat => atPath p.1.1 p.1.2 p.2) (encPair Side U) F := by
  let p := fst Side U
  let phase := p.snd'
  let i := unary_to_binary.comp (snd Side U)
  let k := unary_to_binary.comp (size_poly.comp p.fst')
  let base := binary_mul' (const (encOut := N) 3) i
  let l := binary_add' base (const (encOut := N) 2)
  let r := binary_add' base (const (encOut := N) 3)
  let m := binary_add' base (const (encOut := N) 4)
  let t := binary_add' k m
  let row {x : (Nat × Bool) × Nat → Nat} {y : (Nat × Bool) × Nat → Bool}
      (guard : ComputableInPolyTime x (encPair Side U) N)
      (sign : ComputableInPolyTime y (encPair Side U) B) :=
    cons' (guard.prod (const (encOut := B) false)) (cons' (t.prod sign) (const (encOut := R) []))
  unfold atPath left right middle
  exact cons' (row l phase) (cons' (row r (bool_not.comp phase))
    (cons' (row m (const true)) (const (encOut := F) [])))

attribute [local irreducible] oppositeGuard atPath in
theorem formula_poly : ComputableInPolyTime (fun p : Nat × Bool => formula p.1 p.2) Side F := by
  let flag := snd U B
  let guard := (oppositeGuard_poly.comp flag).prod (const (encOut := B) false)
  let unit := cons' guard (const (encOut := R) [])
  let indices := range.comp (fst U B)
  let rests := flatMapWithInput (f := fun (p : Nat × Bool) i => atPath p.1 p.2 i) indices path_poly
  unfold formula
  exact cons' unit rests

attribute [local irreducible] formula size pin in
theorem conditioned_poly :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => conditioned p.1.1 p.1.2 p.2) Job S := by
  let base := fst Side G
  let label := unary_to_binary.comp (size_poly.comp base.fst')
  let phase := pin_poly.comp (label.prod base.snd')
  unfold conditioned
  exact (cons' phase (snd Side G)).prod (formula_poly.comp base)

private theorem project_poly : ComputableInPolyTime AffineRelativeBasis.project S S := by
  let ns := AffineAbsorption.hidden_poly.comp (id'.prod (const (encOut := Ns) []))
  exact (AffineRows.project_poly.comp ((fst G F).prod ns)).prod (snd G F)

theorem reduced_poly :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => reduced p.1.1 p.1.2 p.2) Job S :=
  project_poly.comp conditioned_poly

attribute [local irreducible] board size Boundary.header topology Implication.implies in
theorem recognized_poly : ComputableInPolyTime recognized S B := by
  let f := snd G F
  let g := fst G F
  let pair := encPair S U
  let s := fst S U
  let n := snd S U
  let shape := (f.comp s).decide_eq' (board_poly.comp (size_poly.comp n))
  let test := Implication.implies_poly.comp ((g.comp s).prod (topology_poly.comp n))
  unfold recognized
  exact (bool_and' shape test).comp (id'.prod header_poly)

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

theorem solveBranch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => solveBranch cap p.1.1 p.1.2 p.2) Job O :=
  (Boundary.finish_poly cap).comp reduced_poly

attribute [local irreducible] recognized Boundary.header solveBranch merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let input := encPair U G
  let m := fst U G
  let r := snd U G
  let scan (flag : Bool) := (solveBranch_poly cap).comp ((m.prod (const (encOut := B) flag)).prod r)
  let both := merge_poly.comp ((scan false).prod (scan true))
  let prepared : ComputableInPolyTime (fun s : State => (Boundary.header s,s.1)) S input :=
    header_poly.prod (fst G F)
  unfold attempt
  exact recognized_poly.ite (both.comp prepared) (const none)

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (Boundary.attempt_poly cap)
    (BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (UniformPath.PathCut.solveMixed_poly cap))

#print axioms formula_poly
#print axioms conditioned_poly
#print axioms reduced_poly
#print axioms recognized_poly
#print axioms attempt_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation
