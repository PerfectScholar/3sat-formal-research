import ResidualRetainedPolarityHornRepair

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 5500
set_option maxHeartbeats 1250000

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encList N
private abbrev G := encPair C W
private abbrev J := encPair W C

theorem keepLit_poly : ComputableInPolyTime (fun x : Word × Literal Nat => keepLit x.1 x.2)
    (encPair W L) B := by
  let l := snd W L
  let positive := bool_not.comp l.snd'
  let denied := bool_not.comp (contains (fst W L) l.fst')
  exact (bool_or' positive denied).of_enc_eq (fun _ => rfl)

attribute [local irreducible] keepLit in
theorem strip_poly : ComputableInPolyTime (fun x : Word × Clause Nat => strip x.1 x.2)
    (encPair W R) R :=
  (AutarkyProfile.dedup_poly L).comp
    (filterWithInput (test := fun (x : Word × Clause Nat) l => keepLit x.1 l) (snd W R)
      (keepLit_poly.comp ((fst (encPair W R) L).fst'.prod (snd (encPair W R) L))))

theorem isHornRow_poly : ComputableInPolyTime isHornRow R B := by
  fun_prop [isHornRow]

theorem units_poly : ComputableInPolyTime units W C := by
  let name := snd W N
  exact mapWithInput (f := fun (_ : Word) v => [(v,false)]) id'
    (cons' (name.prod (const (encOut := B) false)) (const (encOut := R) []))

attribute [local irreducible] strip units isHornRow in
theorem core_poly : ComputableInPolyTime (fun x : CNF Nat × Word => core x.1 x.2) G C := by
  let left := units_poly.comp (snd C W)
  let stripped := mapWithInput (f := fun (x : CNF Nat × Word) r => strip x.2 r)
    (fst C W) (strip_poly.comp ((fst G R).snd'.prod (snd G R)))
  let horns := filterWithInput (test := fun (_ : CNF Nat × Word) r => isHornRow r)
    stripped (isHornRow_poly.comp (snd G R))
  exact listAppend' left horns

attribute [local irreducible] HornSAT.solve in
theorem impossible_poly : ComputableInPolyTime (fun x : CNF Nat × Nat => impossible x.1 x.2)
    (encPair C N) B := by
  let positive := (snd C N).prod (const (encOut := B) true)
  let row := cons' positive (const (encOut := R) [])
  let pinned := cons' row (fst C N)
  exact (bool_not.comp (HornSAT.computableInPolyTime_solve.comp pinned)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] core impossible in
theorem step_poly : ComputableInPolyTime (fun x : CNF Nat × Word => step x.1 x.2) G W := by
  let kernel := encPair G C
  let ctx := fst kernel N
  let key := snd kernel N
  let already := contains ctx.fst'.snd' key
  let blocked := impossible_poly.comp (ctx.snd'.prod key)
  let names := SAT.computableInPolyTime_vars.comp (fst G C).fst'
  let applyStep := filterWithInput
    (test := fun (x : (CNF Nat × Word) × CNF Nat) v => x.1.2.contains v || impossible x.2 v)
    names (bool_or' already blocked)
  exact applyStep.comp (id'.prod core_poly)

attribute [local irreducible] step in
theorem deniedFix_poly : ComputableInPolyTime deniedFix C W := by
  have roundCount : ComputableInPolyTime (fun f : CNF Nat => f.numVars + 1) C encUnary := by fun_prop
  exact iterateWith id' roundCount (const []) step_poly SAT.computableInPolyTime_vars.polyBounded_length
    (fun f n _ => length_encList_sublist N (deniedAfter_sublist f n))

attribute [local irreducible] deniedFix core in
theorem frame_poly : ComputableInPolyTime frame C C :=
  core_poly.comp (id'.prod deniedFix_poly)

attribute [local irreducible] frame HornSAT.assignment in
theorem completion_poly : ComputableInPolyTime
    (fun x : CNF Nat × Nat => completion x.1 x.2) (encPair C N) B :=
  HornSAT.computableInPolyTime_assignment.comp ((frame_poly.comp (fst C N)).prod (snd C N))

attribute [local irreducible] frame HornSAT.solve HornSAT.assignment in
theorem run_poly : ComputableInPolyTime run C O := by
  let ctx := encPair C C
  let input := fst ctx N
  let assignment := HornSAT.computableInPolyTime_assignment.comp (input.snd'.prod (snd ctx N))
  let verified := CNF.computableInPolyTime_eval
    (σ := fun (x : CNF Nat × CNF Nat) v => HornSAT.assignment x.2 v) (fst C C) assignment
  let blocked := bool_not.comp (HornSAT.computableInPolyTime_solve.comp (snd C C))
  let decision := ite' blocked (const (encOut := O) (some false))
    (ite' verified (const (encOut := O) (some true)) (const none))
  exact (decision.comp (id'.prod frame_poly)).of_enc_eq (fun _ => rfl)

theorem oriented_poly : ComputableInPolyTime oriented J C := by
  have flip : ComputableInPolyTime (fun x : Word × Nat => mask x.1 x.2) (encPair W N) B :=
    (bool_not.comp (contains (fst W N) (snd W N))).of_enc_eq (fun _ => rfl)
  exact PolarityChange.formula_poly flip

attribute [local irreducible] oriented completion in
theorem restored_poly : ComputableInPolyTime (fun x : Job × Nat => restored x.1 x.2) (encPair J N) B := by
  let old := (fst J N).fst'
  let name := snd J N
  let flip := (bool_not.comp (contains old name))
  let keep := completion_poly.comp ((oriented_poly.comp (fst J N)).prod name)
  exact ite' flip (bool_not.comp keep) keep

attribute [local irreducible] oriented run in
theorem solve_poly : ComputableInPolyTime solve J O := run_poly.comp oriented_poly

attribute [local irreducible] solve runPair in
theorem runOrPair_poly : ComputableInPolyTime runOrPair C O := by
  let starting := initial_poly.comp (id'.prod (const ([] : CNF Nat)))
  let branch := solve_poly.comp (starting.prod id')
  let combined := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    branch runPair_poly ((optionSome B).comp (snd C B))
  exact combined.of_enc_eq (fun f => by cases h : solve (initial f [],f) <;> simp [runOrPair,h])

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn
