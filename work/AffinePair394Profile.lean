import ResidualChoiceAffinePairBinaryReplay
open CanonicalResidual CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.AffinePairSaturation
open Cslib.Logic.PL Cslib.Complexity
def timed (label : String) (path : String) (last : IO.Ref Nat) : IO Unit := do
  let now ← IO.monoMsNow
  let before ← last.get
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn s!"{label}: {now - before}"
  h.flush
  last.set now
def main (args : List String) : IO Unit := do
  let path := args[0]?.getD "work/affine-pair-394-profile.txt"
  IO.FS.writeFile path ""
  let last ← IO.mkRef (← IO.monoMsNow)
  let q := AffinePhaseClosure.cofactor (AffinePhaseClosure.cofactor Strict.input (1,true)) (2,true)
  let u := q.unitPropagate
  timed s!"units: {u.length}" path last
  let ext := NarrowAffine.strengthen u
  timed s!"strengthen: {ext.length}" path last
  let x := Packed.extract ext
  timed s!"extract: {x.length}" path last
  timed s!"xorsat: {XORSAT.solve x}" path last
  timed s!"initial singles: {Packed.findFailed Strict.input}" path last
  timed s!"first input learned: {(Packed.inspect (Strict.input,BinaryAffine.boundary Strict.input) (1,true)).length}" path last
  timed s!"all input learned match proposed: {Packed.learned Strict.input == Strict.firstFacts}" path last
  timed s!"first appended singles: {Packed.findFailed Strict.first}" path last
  let mut p := Strict.prepared
  for i in [:p.numVars+1] do
    let flag := Packed.refutes p
    let pick := Packed.findFailed p
    timed s!"old step {i}: {(flag,pick)}" path last
    if flag then break
    match pick with
    | none => break
    | some l => p := AffinePhaseClosure.cofactor p (Unate.flip l)
