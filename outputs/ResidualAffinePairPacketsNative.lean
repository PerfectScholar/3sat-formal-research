import ResidualAffinePairPackets
import ResidualCoveredPairClosureNative
import ResidualPrivatePivotBinaryInterfaceNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairPackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)
open TwoNameComponentQuotient (Names exterior)
open AffineAbsorption (State)
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover
  (Four phases phases_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
  (findSome_poly)

set_option maxHeartbeats 1750000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encList (encPair R R)
private abbrev TS := encList T
private abbrev E := encPair N N
private abbrev CC := encPair C C
private abbrev F := encPair CC CC
private abbrev Fs := encList C
private abbrev W := encPair F K
private abbrev Row := encAffineEquation encNat
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Result := encOption S
private abbrev Verdict := encOption B
private abbrev Q := encPair C K

theorem ends_poly : ComputableInPolyTime ends T (encOption E) := by
  let ns := TwoNameComponentQuotient.exterior_poly
  let size := (length_list N).comp ns
  let first := (headD (encA := N) (encL := K) 0).comp ns
  let second := (listGetD (encA := N) (encL := K) 0).comp (ns.prod (const (encOut := U) 1))
  let pack := optionSome E
  let firstCase := pack.comp (first.prod first)
  let secondCase := pack.comp (first.prod second)
  have test (k : Nat) := decide_eq' size (const (encOut := U) k)
  apply ((test 1).ite firstCase ((test 2).ite secondCase (const none))).of_enc_eq
  intro b
  cases h : exterior b with
  | nil => simp [ends,h,Function.comp_apply]
  | cons v tail =>
    cases tail with
    | nil => simp [ends,h,Function.comp_apply]
    | cons w rest => cases rest <;> simp [ends,h,Function.comp_apply]

private theorem cell_poly (x y : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Ends => cell p.1 p.2 x y) (encPair C E) C := by
  let p := snd C E
  let first := TwoTerminal.restrict_poly.comp ((fst C E).prod (p.fst'.prod (const x)))
  exact TwoTerminal.restrict_poly.comp (first.prod (p.snd'.prod (const y)))

theorem four_poly :
    ComputableInPolyTime (fun p : Block × Ends => four p.1 p.2) (encPair T E) F := by
  let p := (PrivatePivotBinaryInterface.raw_poly.comp (fst T E)).prod (snd T E)
  exact (((cell_poly false false).prod (cell_poly false true)).prod
    ((cell_poly true false).prod (cell_poly true true))).comp p

private theorem narrow_poly : ComputableInPolyTime narrow W B :=
  SemanticJointPivot.allBinary_poly.comp (phases_poly.comp (fst F K))

theorem ordinary_poly : ComputableInPolyTime ordinary W (encOption C) := by
  let fs := JointPivot.prune_poly.comp (phases_poly.comp (fst F K))
  let one := CoveredPairProjection.absorber_poly.comp fs
  let two := JointPhaseHull.checked_poly.comp fs
  have run := optionElimWithInput (body := fun (_ : Sheet) g => some g) one two
    ((optionSome C).comp (snd W C))
  apply run.of_enc_eq
  intro p
  change (encOption C) (ordinary p) = (encOption C)
    ((CoveredPairProjection.absorber (prune p)).elim (JointPhaseHull.checked (prune p)) some)
  cases h : CoveredPairProjection.absorber (prune p) <;> simp [ordinary,h]

theorem recognize_poly : ComputableInPolyTime recognize W Result := by
  let base := optionMapWithInput (f := fun (_ : Sheet) g => ([],g)) ordinary_poly
    ((const (encOut := G) []).prod (snd W C))
  let matrix := optionMapWithInput (f := fun (_ : Sheet) h => (h,[])) PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.check_poly
    ((snd W G).prod (const (encOut := C) []))
  have run := optionElimWithInput (body := fun (_ : Sheet) g => some g) base matrix
    ((optionSome S).comp (snd W S))
  apply (narrow_poly.ite run (const none)).of_enc_eq
  intro p
  cases h : ordinary p <;> simp [recognize,h]

theorem report_poly : ComputableInPolyTime report T Result := by
  let ordinary := (optionSome S).comp ((const (encOut := G) []).prod PrivatePivotBinaryInterface.raw_poly)
  let query := four_poly.prod (BinaryComponentInterface.inside_poly.comp (fst T E))
  let affine := recognize_poly.comp query
  let projected := optionElimWithInput (body := fun b p => recognize (four b p, BinaryComponentInterface.inside b))
    ends_poly (const none) affine
  exact (PrivatePivotBinaryInterface.binary_poly.ite ordinary projected).of_enc_eq (fun p => by
    cases h : ends p <;> simp [report,h])

private abbrev Reports := encList Result
private abbrev Jobs := encList S

theorem merge_poly : ComputableInPolyTime merge Reports Result := by
  have ready : ComputableInPolyTime (fun rs : List (Option State) => rs.all Option.isSome) Reports B :=
    allWithInput (test := fun (_ : List (Option State)) p => p.isSome) id' (optionIsSome (snd Reports Result))
  let jobs := (map (optionGetDWithInput (id' (encIn := Result)) (const (encOut := S) ([],[]))))
  have cores : ComputableInPolyTime (fun xs : List State => xs.flatMap Prod.fst) Jobs G :=
    flatMapWithInput (f := fun (_ : List State) p => p.1) id' ((snd Jobs S).fst')
  have rows : ComputableInPolyTime (fun xs : List State => xs.flatMap Prod.snd) Jobs C :=
    flatMapWithInput (f := fun (_ : List State) p => p.2) id' ((snd Jobs S).snd')
  let combined := ((AutarkyProfile.dedup_poly Row).comp cores).prod
    ((AutarkyProfile.dedup_poly R).comp rows)
  exact ready.ite ((optionSome S).comp (combined.comp jobs)) (const none)

theorem prepare_poly : ComputableInPolyTime prepare Q Result :=
  merge_poly.comp ((map report_poly).comp
    (GuardComponents.splitComponents_poly.comp GuardComponents.splitRows_poly))

theorem finish_poly : ComputableInPolyTime finish S Verdict := by
  let empty := decide_eq' ((length_list R).comp (snd G C)) (const (encOut := U) 0)
  apply (empty.ite ((optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G C)))
    (AffineRelativeBasis.solveRank_poly 2)).of_enc_eq
  intro s
  cases h : s.2 <;> simp [finish,h,Function.comp_apply]

theorem decide_cut_poly : ComputableInPolyTime decideCut Q Verdict := by
  have run := optionElimWithInput (body := fun (_ : Query) p => finish p)
    prepare_poly (const none) (finish_poly.comp (snd Q S))
  exact run.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

private abbrev Task := encPair U C

attribute [local irreducible] locate CoveredPairClosure.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  have run := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd U C)) CoveredPairClosure.solve_with_poly ((optionSome B).comp (snd Task B))
  exact run.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,Function.comp_apply,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task := CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairPackets
