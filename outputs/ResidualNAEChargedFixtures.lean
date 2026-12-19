import ResidualNAEPhaseSymmetry
import ResidualNAEWidthBarrier

namespace CanonicalResidual.NAE

private def fano : Hypergraph :=
  {{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}}

private def fanoKey := signedKey fano
private def fanoChild := fixed fano 0 true

#guard (vars fanoKey).card = 7
#guard (vars fanoChild).card = 6
#guard BatchSeparators.childMenu fanoKey {0} = {fixed fano 0 false,fanoChild}
#guard ChargedSplits.choose (ChargedSplits.powerWeight 2) (fun _ => 1) fanoKey 1 = none
#guard pickEliminate fanoKey = none
#guard flipKey (fun _ => true) (fixed fano 0 false) = fanoChild
#guard ((vars fanoChild).powerset.filter fun s =>
  flipKey (fun v => decide (v ∈ s)) fanoChild == fanoChild).card = 1

private def twoPins : Hypergraph := {{2,3,4},{4,5,6},{0,2,3},{1,5,6}}
private def secondFalse := restrict (fixed twoPins 0 true) 1 false
private def secondTrue := restrict (fixed twoPins 0 true) 1 true

#guard scopes secondFalse = scopes secondTrue
#guard (vars secondFalse).card == 5 && (vars secondTrue).card == 5
#guard BatchSeparators.childMenu (fixed twoPins 0 true) {1} = {secondFalse,secondTrue}
#guard !(decide (ChargedSplits.Affordable (ChargedSplits.powerWeight 2) (fun _ => 1)
  (fixed twoPins 0 true) {1}))
#guard secondFalse != secondTrue
#guard flipKey (fun _ => true) secondFalse != secondTrue

theorem no_second_flip : ¬ ∃ mask : Nat → Bool, flipKey mask secondFalse = secondTrue := by
  have left : UniformSigns secondFalse := restrict_uniform (fixed_uniform twoPins 0 true) 1 false
  have right : UniformSigns secondTrue := restrict_uniform (fixed_uniform twoPins 0 true) 1 true
  rw [uniform_flip_iff left right (by decide : vars secondFalse ∈ Components.blocks secondFalse)]
  decide

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.no_second_flip
