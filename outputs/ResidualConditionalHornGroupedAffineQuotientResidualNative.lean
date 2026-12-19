import ResidualConditionalHornGroupedAffineQuotientResidual
import ResidualConditionalHornGroupedAffineQuotientExactNative
import ResidualHornOrientationNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := XORSAT.encoding
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev M := encPair E C
private abbrev Q := encPair E (encPair C Gs)
private abbrev S := encPair B C
private abbrev V := encPair R O
private abbrev Vs := encList V
private abbrev F := encPair C (encPair C Vs)

attribute [local irreducible] binary in
private theorem inspectBoard_poly : ComputableInPolyTime inspectBoard S O := by
  let live := fst B C
  let short := TwoSAT.computableInPolyTime_solve.comp (binary_poly.comp (snd B C))
  let dead := bool_or' (bool_not.comp live) (bool_not.comp short)
  let thin := (computableInPolyTime_all_length_le 2).comp (snd B C)
  exact dead.ite (const (some false)) (thin.ite (const (some true)) (const none))

attribute [local irreducible] inspectBoard summary in
theorem inspectWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (fun p : Mixed => inspectWith ask p.1 p.2) M O :=
  (orElse_poly inspectBoard_poly (native.comp (snd B C))).comp summary_poly

attribute [local irreducible] inspectWith in
theorem scanWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (scanWith ask) Q Vs := by
  let data := fst Q G
  let g := snd Q G
  let board := listAppend' g.snd' data.snd'.fst'
  let reply := (inspectWith_poly native).comp (data.fst'.prod board)
  exact mapWithInput
    (f := fun (p : Input) (g : Group) => (g.1,inspectWith ask p.1 (g.2 ++ p.2.1)))
    (snd E (encPair C Gs)).snd' (g.fst'.prod reply)

attribute [local irreducible] finish in
private theorem route_poly : ComputableInPolyTime (fun p : Rows × Rows × Votes => route p.1 p.2.1 p.2.2) F O := by
  have yes : ComputableInPolyTime accepts V B := beq (snd R O) (const (some true))
  have no : ComputableInPolyTime rejects V B := beq (snd R O) (const (some false))
  have anyYes : ComputableInPolyTime (fun v : Votes => v.any accepts) Vs B :=
    anyWithInput (test := fun (_ : Votes) v => accepts v) id' (yes.comp (snd Vs V))
  have learned : ComputableInPolyTime denials Vs C := (map (fst R O)).comp (filter no)
  let votes := (snd C (encPair C Vs)).snd'
  let frame := listAppend' (snd C (encPair C Vs)).fst' (learned.comp votes)
  exact (anyYes.comp votes).ite (const (some true)) (finish_poly.comp ((fst C (encPair C Vs)).prod frame))

attribute [local irreducible] setup scanWith route in
theorem attemptWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (attemptWith ask) C O := by
  let data := snd C Q
  let parsed := (fst C Q).prod (data.snd'.fst'.prod ((scanWith_poly native).comp data))
  exact (computableInPolyTime_all_length_le 3).ite
    (route_poly.comp (parsed.comp (id'.prod setup_poly))) (const none)

attribute [local irreducible] attemptWith Compact.solve in
theorem solveWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (solveWith ask) C O :=
  orElse_poly (attemptWith_poly native) Compact.solve_poly

theorem solve_poly : ComputableInPolyTime solve C O :=
  solveWith_poly Orientation.decideHorn_poly

theorem cofactorInspection_poly : ComputableInPolyTime inspectBoard S O :=
  inspectBoard_poly

#print axioms inspectWith_poly
#print axioms scanWith_poly
#print axioms attemptWith_poly
#print axioms solveWith_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual
