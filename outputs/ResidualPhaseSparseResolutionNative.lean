import ResidualPhaseSparseResolutionCost
import ResidualPhaseSparseResolutionCoverage

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encQuery := encPair encSplit encNat
private abbrev encGroup := encPair encPhases encPhases
private abbrev encV := encList encNat

theorem leftPhases_poly : ComputableInPolyTime leftPhases encSplit encPhases :=
  ((flatten encCNF).comp (map (fst encPhases encPhases))).comp (snd encPairCNF encGroups)

private theorem rightPhases_poly : ComputableInPolyTime rightPhases encSplit encPhases :=
  ((flatten encCNF).comp (map (snd encPhases encPhases))).comp (snd encPairCNF encGroups)

theorem leftNames_poly : ComputableInPolyTime leftNames encSplit encV :=
  (CNF.computableInPolyTime_distinctVars encNat).comp
    (listAppend' (fst encPairCNF encGroups).fst' ((flatten BatchBinary.encRow).comp leftPhases_poly))

theorem rightNames_poly : ComputableInPolyTime (fun s => (rightRows s).vars) encSplit encV :=
  (CNF.computableInPolyTime_vars encNat).comp
    (listAppend' (fst encPairCNF encGroups).snd' ((flatten BatchBinary.encRow).comp rightPhases_poly))

private theorem header_poly : ComputableInPolyTime header encQuery encPairCNF :=
  Rectangle.slice_poly.comp ((fst encSplit encNat).fst'.fst'.prod (cons' (snd encSplit encNat) (const [])))

private theorem branch_poly : ComputableInPolyTime (fun p : Query × CNF Nat => branch p.1 p.2)
    (encPair encQuery encCNF) (encPair encCNF encNat) :=
  (listAppend' (header_poly.fst'.comp (fst encQuery encCNF)) (snd encQuery encCNF)).prod
    (fst encQuery encCNF).snd'

theorem admissible_poly : ComputableInPolyTime admissible encQuery encBool := by
  let onGroup := encPair encQuery encGroup
  have free := bool_not.comp (contains (rightNames_poly.comp (fst encSplit encNat)) (snd encSplit encNat))
  have onBranch := (SinglePairPivot.eligible_poly.comp branch_poly).comp
    ((fst onGroup encCNF).fst'.prod (snd onGroup encCNF))
  have each : ComputableInPolyTime (fun p : Query × Group =>
      p.2.1.all fun f => SinglePairPivot.eligible (branch p.1 f)) onGroup encBool :=
    allWithInput (test := fun (p : Query × Group) f => SinglePairPivot.eligible (branch p.1 f))
      (snd encQuery encGroup).fst' onBranch
  have all := allWithInput (test := fun (p : Query) (g : Group) =>
    g.1.all fun f => SinglePairPivot.eligible (branch p f)) (fst encSplit encNat).snd' each
  exact bool_and' free all

theorem resolve_poly : ComputableInPolyTime resolve encQuery encSplit := by
  let onGroup := encPair encQuery encGroup
  have project := BoundedPivot.output_poly.comp (branch_poly.comp
    ((fst onGroup encCNF).fst'.prod (snd onGroup encCNF)))
  have left := mapWithInput (f := fun (p : Query × Group) f => BoundedPivot.output (branch p.1 f))
    (snd encQuery encGroup).fst' project
  have groups := mapWithInput (f := fun (p : Query) (g : Group) =>
    (g.1.map (BoundedPivot.output ∘ branch p),g.2)) (fst encSplit encNat).snd'
      (left.prod (snd encQuery encGroup).snd')
  exact (header_poly.snd'.prod (fst encSplit encNat).fst'.snd').prod groups

theorem pick_poly : ComputableInPolyTime pick encSplit (encOption encNat) :=
  findWithInput (test := fun (s : Split) v => admissible (s,v)) leftNames_poly admissible_poly

theorem reduce_poly : ComputableInPolyTime reduce encSplit encSplit :=
  optionElimWithInput (body := fun (s : Split) v => resolve (s,v)) pick_poly id' resolve_poly

theorem prepare_poly : ComputableInPolyTime prepare encSplit encSplit := by
  have fuel := (length_list encNat).comp leftNames_poly
  have cap : PolyBounded (fun s : Split => (encSplit s).length) (fun s =>
      (encSplit s).length + 8 * ((encSplit s).length * (encSplit s).length)) :=
    PolyBounded.self.add ((PolyBounded.const 8).mul (PolyBounded.self.mul PolyBounded.self))
  exact (iterate_spec fuel id' reduce_poly (fun s _ now => resource now ≤ resource s)
    (fun _ => le_rfl) (fun _ _ now _ ok => (reduce_resource now).trans ok) cap
    (fun _ _ now _ ok => (Nat.le_add_right (encSplit now).length _).trans (ok.trans (resource_bound _)))).1

theorem step_resource (s : Split) (v : Nat) : resource (step s v) ≤ resource s := by
  unfold step
  split
  · exact resolve_resource (by assumption)
  · exact le_rfl

theorem run_resource (s : Split) (order : List Nat) : resource (run s order) ≤ resource s := by
  induction order generalizing s with
  | nil => exact le_rfl
  | cons v order ih =>
    rw [run,List.foldl_cons,← run]
    exact (ih _).trans (step_resource s v)

theorem step_poly : ComputableInPolyTime (fun p : Query => step p.1 p.2) encQuery encSplit :=
  admissible_poly.ite resolve_poly (fst encSplit encNat)

abbrev encSchedule := encPair encSplit encV

theorem run_poly : ComputableInPolyTime (fun p : Split × List Nat => run p.1 p.2) encSchedule encSplit := by
  let init := fst encSplit encV
  have size := init.polyBounded_length
  have cap : PolyBounded (fun p : Split × List Nat => (encSchedule p).length) (fun p =>
      (encSplit p.1).length + 8 * ((encSplit p.1).length * (encSplit p.1).length)) :=
    size.add ((PolyBounded.const 8).mul (size.mul size))
  exact (foldl_spec (encL := encV) (step := step) (snd encSplit encV) init step_poly
    (fun p _ now => resource now ≤ resource p.1) (fun _ => le_rfl)
    (fun _ _ now v _ ok => (step_resource now v).trans ok) cap
    (fun _ _ now _ ok => (Nat.le_add_right (encSplit now).length _).trans (ok.trans (resource_bound _)))).1

end CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.admissible_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.prepare_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.run_poly
