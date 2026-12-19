import ResidualCyclicWindowRelativeBinaryDeferred
import ResidualCyclicWindowRelativeBinaryNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopeConsistency (Tables Word)
open ScopeAffineSamples (visible)
open PhaseJoin.AffineRows (encSystem)
open RelativeBinary (Plan erase_poly foldStep_poly labels_poly visible_poly
  emit_poly check_poly support_poly prepare_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryTorsoPath.Mixed (orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ws := encList (encList B)
private abbrev T := encPair Ns Ws
private abbrev Ts := encList T
private abbrev G := encSystem
private abbrev O := encOption B
private abbrev F := encCNF
private abbrev P := encList (encPair Ns (encPair Ws F))
private abbrev SweepQ := encPair P (encPair Ns Ns)
private abbrev Q := encPair G (encPair P Ns)

attribute [local irreducible] RelativeBinary.pick in
theorem sweep_poly : ComputableInPolyTime
    (fun p : Plan × (List Nat × List Nat) => sweep p.1 p.2.1 p.2.2) SweepQ Ns := by
  let base := encPair SweepQ Ns
  let q := fst base N
  let args := ((q.fst'.fst'.prod q.fst'.snd'.fst').prod q.snd').prod (snd base N)
  have folded : ComputableInPolyTime (fun p : ((Plan × (List Nat × List Nat)) × List Nat) × Nat =>
      RelativeBinary.pick p.1.1.1 p.1.2 p.2) (encPair base N) Ns := foldStep_poly.comp args
  have bound : ∀ (p : Plan × (List Nat × List Nat)) keep v, v ∈ p.2.2 →
      (Ns (RelativeBinary.pick p.1 keep v)).length ≤ (Ns keep).length + 0 :=
    fun p keep v _ => length_encList_sublist N (RelativeBinary.pick_sublist p.1 keep v)
  exact foldlWithInput_of_bounded_growth (encA := N) (encL := Ns) (step := fun p => RelativeBinary.pick p.1)
    (snd P (encPair Ns Ns)).fst'
    ⟨(snd P (encPair Ns Ns)).snd',folded,inferInstance,inferInstance⟩ ⟨.const 0,bound⟩

attribute [local irreducible] sweep RelativeBinary.eraseName RelativeBinary.pick in
theorem defer_poly : ComputableInPolyTime
    (fun q : (Plan × List Nat) × Nat => defer q.1.1 q.1.2 q.2) (encPair (encPair P Ns) N) Ns := by
  let base := encPair P Ns
  let x := fst base N
  let v := snd base N
  let ordered := erase_poly.comp (x.snd'.prod v)
  let rest := sweep_poly.comp (x.fst'.prod (x.snd'.prod ordered))
  exact foldStep_poly.comp ((x.prod rest).prod v)

theorem dropped_poly : ComputableInPolyTime (fun p : List Nat × List Nat => dropped p.1 p.2)
    (encPair Ns Ns) Ns := by
  let x := encPair Ns Ns
  let test := bool_not.comp (contains (fst x N).snd' (snd x N))
  exact filterWithInput (test := fun (p : List Nat × List Nat) v => !p.2.contains v) (fst Ns Ns) test

attribute [local irreducible] RelativeBinary.emit AffineBinaryAbsorption.solveBinary in
theorem answerAt_poly : ComputableInPolyTime
    (fun p : XORSAT.System × (Plan × List Nat) => answerAt p.1 p.2.1 p.2.2) Q O := by
  let rows := (CNF.computableInPolyTime_relabel visible_poly).comp (emit_poly.comp (snd G (encPair P Ns)))
  exact AffineBinaryAbsorption.solveBinary_poly.comp ((fst G (encPair P Ns)).prod rows)

attribute [local irreducible] defer answerAt in
private theorem scan_poly :
    ComputableInPolyTime (fun p : (XORSAT.System × (Plan × List Nat)) × List Nat =>
      scan p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair Q Ns) O := by
  let state := encPair Q Ns
  let size := (fst Q Ns).snd'.snd'
  let candidates := dropped_poly.comp (size.prod (snd Q Ns))
  let top := (fst state N).fst'
  let keep := defer_poly.comp (top.snd'.prod (snd state N))
  let trial := answerAt_poly.comp (top.fst'.prod (top.snd'.fst'.prod keep))
  exact findSome_poly candidates trial

attribute [local irreducible] answerAt scan RelativeBinary.support RelativeBinary.check in
theorem choose_poly :
    ComputableInPolyTime (fun p : XORSAT.System × (Plan × List Nat) => choose p.1 p.2.1 p.2.2) Q O := by
  let top := fst Q Ns
  let early := answerAt_poly.comp (top.fst'.prod (top.snd'.fst'.prod (snd Q Ns)))
  let decide := orElse_poly early scan_poly
  let p := snd G (encPair P Ns)
  let prepared := (id' (encIn := Q)).prod (support_poly.comp p)
  exact (check_poly.comp p).ite (decide.comp prepared) (const none)

attribute [local irreducible] ProjectedAffine.guide RelativeBinary.prepare RelativeBinary.labels in
theorem finish_poly : ComputableInPolyTime finish Ts O := by
  let g := fst G Ts
  let t := snd G Ts
  let packed := g.prod (prepare_poly.prod (labels_poly.comp t))
  exact (choose_poly.comp packed).comp (ProjectedAffine.guide_poly.prod id')

attribute [local irreducible] finish ProjectedAffine.close in
theorem solveTables_poly : ComputableInPolyTime solveTables Ts O :=
  finish_poly.comp ProjectedAffine.close_poly

#print axioms sweep_poly
#print axioms defer_poly
#print axioms choose_poly
#print axioms solveTables_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred
