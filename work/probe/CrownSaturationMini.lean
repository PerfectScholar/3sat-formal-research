import ResidualColourCrownSaturation

namespace CanonicalResidual.ColourApexFold.CrownAdmission

private def pad (g : Graph) : Graph := CrownLift.lift 4 (CrownFrame.frame g)

private def snapshot (s : SweepState) : Nat × Nat × Bool := (s.1.1.length,s.1.2.length,s.2)

private def firstFour (g : Graph) : List (Nat × Nat × Bool) :=
  let s := (CutFactor.prepare g,false)
  let s1 := tick s
  let s2 := tick s1
  let s3 := tick s2
  [snapshot s,snapshot s1,snapshot s2,snapshot s3]

#eval firstFour (pad ([],[]))
#eval firstFour (pad (pad ([],[])))

end CanonicalResidual.ColourApexFold.CrownAdmission
