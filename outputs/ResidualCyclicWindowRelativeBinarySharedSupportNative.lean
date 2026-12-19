import ResidualCyclicWindowRelativeBinarySharedSupport
import ResidualCyclicWindowRelativeBinaryDeferredNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SharedSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopeConsistency (Tables)
open ScopeAffineSamples (visible)
open PhaseJoin
open PhaseJoin.AffineRows (encSystem)
open RelativeBinary (Item Plan erase_poly labels_poly visible_poly check_poly prepare_poly)
open Deferred (sweep_poly answerAt_poly dropped_poly)
open BinaryTorsoPath.Mixed (orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev T := encPair Ns Ws
private abbrev Ts := encList T
private abbrev G := encSystem
private abbrev O := encOption B
private abbrev I := encPair Ns (encPair Ws encCNF)
private abbrev P := encList I
private abbrev V := encPair P Ns
private abbrev Q := encPair G V

private theorem demand_poly : ComputableInPolyTime demand P P :=
  filter (bool_not.comp ((listIsEmpty' W).comp (snd Ns (encPair Ws encCNF)).fst'))

private theorem shared_poly :
    ComputableInPolyTime (fun p : List Item × Nat => shared p.1 p.2) (encPair P N) B := by
  let r := encPair P N
  let seen := contains (snd r I).fst' (fst r I).snd'
  let selected := filterWithInput (test := fun (p : List Item × Nat) i => i.1.contains p.2) (fst P N) seen
  exact unary_le' (const 2) ((length_list I).comp selected)

attribute [local irreducible] shared demand in
private theorem sharedNames_poly :
    ComputableInPolyTime (fun p : Plan × List Nat => sharedNames p.1 p.2) V Ns := by
  let known := demand_poly.comp (fst P Ns)
  let task := fst V N
  let test := shared_poly.comp (task.fst'.prod (snd V N))
  let filterList := filterWithInput (test := fun (p : List Item × List Nat) v => shared p.1 v)
    (snd P Ns) test
  exact filterList.comp (known.prod (snd P Ns))

attribute [local irreducible] sharedNames Deferred.sweep in
theorem preferred_poly : ComputableInPolyTime (fun p : Plan × List Nat => preferred p.1 p.2) V Ns := by
  let S := encPair V Ns
  let v := fst V Ns
  let shares := snd V Ns
  let others : ComputableInPolyTime (fun p : (Plan × List Nat) × List Nat => privateNames p.1.2 p.2) S Ns :=
    dropped_poly.comp (v.snd'.prod shares)
  let pass := sweep_poly.comp (v.fst'.prod (v.snd'.prod others))
  let whole := sweep_poly.comp (v.fst'.prod (pass.prod shares))
  exact whole.comp (id'.prod sharedNames_poly)

attribute [local irreducible] RelativeBinary.check RelativeBinary.eraseName in
theorem mandatory_poly : ComputableInPolyTime (fun p : Plan × List Nat => mandatory p.1 p.2) V Ns := by
  let job := fst V N
  let omitted := erase_poly.comp (job.snd'.prod (snd V N))
  let test := bool_not.comp (check_poly.comp (job.fst'.prod omitted))
  exact filterWithInput (test := fun (p : Plan × List Nat) v => !check p.1 (eraseName p.2 v))
    (snd P Ns) test

theorem hidden_poly :
    ComputableInPolyTime (fun p : XORSAT.System × List Nat => hidden p.1 p.2) (encPair G Ns) Ns := by
  let e := encPair G Ns
  let names := AffineRows.labels_poly.comp (fst G Ns)
  let out := bool_not.comp (contains (fst e N).snd' (snd e N))
  exact filterWithInput (test := fun (p : XORSAT.System × List Nat) v => !p.2.contains v) names out

attribute [local irreducible] hidden in
theorem narrow_poly :
    ComputableInPolyTime (fun p : XORSAT.System × List Nat => narrow p.1 p.2) (encPair G Ns) B := by
  let reduced := AffineRows.project_poly.comp ((fst G Ns).prod hidden_poly)
  exact optionIsSome (AffineWidthTwo.replace_poly.comp reduced)

attribute [local irreducible] narrow mandatory in
theorem possible_poly :
    ComputableInPolyTime (fun p : XORSAT.System × (Plan × List Nat) => possible p.1 p.2.1 p.2.2) Q B := by
  let required := (map visible_poly).comp (mandatory_poly.comp (snd G V))
  exact narrow_poly.comp ((fst G V).prod required)

attribute [local irreducible] RelativeBinary.check possible preferred Deferred.answerAt Deferred.choose in
theorem choose_poly :
    ComputableInPolyTime (fun p : XORSAT.System × (Plan × List Nat) => choose p.1 p.2.1 p.2.2) Q O := by
  let data := snd G V
  let accept := bool_and' (check_poly.comp data) possible_poly
  let names := preferred_poly.comp data
  let chosen := answerAt_poly.comp ((fst G V).prod (data.fst'.prod names))
  exact accept.ite (orElse_poly chosen Deferred.choose_poly) (const none)

attribute [local irreducible] choose ProjectedAffine.guide RelativeBinary.prepare RelativeBinary.labels in
theorem finish_poly : ComputableInPolyTime finish Ts O := by
  have pack : ComputableInPolyTime (fun p : XORSAT.System × Tables =>
      (p.1,(prepare p.1 p.2,labels p.2))) (encPair G Ts) Q :=
    (fst G Ts).prod (prepare_poly.prod (labels_poly.comp (snd G Ts)))
  have ready : ComputableInPolyTime (fun ts : Tables => (ProjectedAffine.guide ts,ts)) Ts (encPair G Ts) :=
    ProjectedAffine.guide_poly.prod id'
  change ComputableInPolyTime (fun ts : Tables => choose (ProjectedAffine.guide ts)
    (prepare (ProjectedAffine.guide ts) ts) (labels ts)) Ts O
  exact (choose_poly.comp pack).comp ready

attribute [local irreducible] finish ProjectedAffine.close in
theorem solveTables_poly : ComputableInPolyTime solveTables Ts O :=
  finish_poly.comp ProjectedAffine.close_poly

#print axioms preferred_poly
#print axioms mandatory_poly
#print axioms narrow_poly
#print axioms solveTables_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SharedSupport
