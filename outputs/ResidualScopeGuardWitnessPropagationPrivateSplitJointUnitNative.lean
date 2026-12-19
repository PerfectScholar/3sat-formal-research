import ResidualScopeGuardWitnessPropagationPrivateSplitJointUnit

/-! Charge propagation, recognition of same-support rows and the full removal loop. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Peel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev P := encPair C R

theorem rowCheck_poly : ComputableInPolyTime rowCheck R encBool := by
  let Q := encPair R L
  let outer := fst Q L
  let q := snd Q L
  have distinct := anyWithInput (test := fun (p : Clause Nat × Literal Nat) (q : Literal Nat) => p.2.1 != q.1)
    (fst R L) (bool_not.comp (beq outer.snd'.fst' q.fst'))
  have signs := allWithInput (test := fun (p : Clause Nat × Literal Nat) (q : Literal Nat) => q.2 == p.2.2)
    (fst R L) (beq q.snd' outer.snd'.snd')
  exact anyWithInput (test := fun (r : Clause Nat) (l : Literal Nat) =>
    (r.any fun q => l.1 != q.1) && (r.all fun q => q.2 == l.2)) id' (bool_and' distinct signs)

theorem oneSupport_poly : ComputableInPolyTime oneSupport (encPair P N) encBool := by
  let A := encPair P N
  let p := fst A R
  let r := snd A R
  have touches := containsName_poly.comp (r.prod p.snd')
  have same := equalNames_poly.comp (r.prod p.fst'.snd')
  exact allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Nat) (q : Clause Nat) =>
    !(containsName (q,p.2)) || equalNames (q,p.1.2)) (fst P N).fst' (bool_or' (bool_not.comp touches) same)

theorem leaf_poly : ComputableInPolyTime leaf P encBool :=
  anyWithInput (test := fun (p : CNF Nat × Clause Nat) (l : Literal Nat) => oneSupport (p,l.1))
    (snd C R) (oneSupport_poly.comp ((fst P L).prod (snd P L).fst'))

theorem pick_poly : ComputableInPolyTime pick C (encOption R) :=
  findWithInput (test := fun (f : CNF Nat) (r : Clause Nat) => leaf (f,r)) id' leaf_poly

theorem erase_poly : ComputableInPolyTime erase P C :=
  filterWithInput (test := fun (p : CNF Nat × Clause Nat) (r : Clause Nat) => !(equalNames (r,p.2)))
    (fst C R) (bool_not.comp (equalNames_poly.comp ((snd P R).prod (fst P R).snd')))

theorem step_poly : ComputableInPolyTime step C C := by
  have run := optionElimWithInput (body := fun (f : CNF Nat) r => erase (f,r)) pick_poly id' erase_poly
  exact run.of_enc_eq (fun f => by cases h : pick f <;> simp [step,h])

theorem core_poly : ComputableInPolyTime core C C := by
  have loop := iterateWith_of_bounded_growth (step := fun (_ : CNF Nat) f => step f)
    (id' (encIn := C)) (length_list R) id' (step_poly.comp (snd C C))
    (id' (encIn := C)).polyBounded_length
    (fun (seed state : CNF Nat) => (length_encList_sublist R (step_sublist state)).trans (Nat.le_add_right _ _))
  exact loop.of_enc_eq (fun _ => rfl)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Peel

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Unit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev P := encPair C R
private abbrev O := encOption encBool

theorem augmented_poly : ComputableInPolyTime augmented P C := by
  have unit := cons' (id' (encIn := L)) (const (encOut := R) [])
  exact listAppend' ((map unit).comp (snd C R)) (fst C R)

theorem residual_poly : ComputableInPolyTime residual P C := Probe.unit_poly.comp augmented_poly

theorem finish_poly : ComputableInPolyTime finish C O := by
  have empty : ComputableInPolyTime (List.isEmpty : CNF Nat → Bool) C encBool := by fun_prop
  have rows := allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => Peel.rowCheck r) id'
    (Peel.rowCheck_poly.comp (snd C R))
  have erased := bool_and' rows (empty.comp Peel.core_poly)
  have chooses := erased.ite (const (encOut := O) (some true)) (const none)
  have withConflict := (contains (id' (encIn := C)) (const (encOut := R) [])).ite (const (encOut := O) (some false)) chooses
  exact withConflict.of_enc_eq (fun f => by by_cases h : [] ∈ f <;> simp [finish,h])

theorem solve_poly : ComputableInPolyTime solve P O := finish_poly.comp residual_poly

theorem solvePatch_poly : ComputableInPolyTime solvePatch (encPair (encPair C C) R) O :=
  solve_poly.comp ((gather_poly.comp (fst (encPair C C) R)).prod (snd (encPair C C) R))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Unit
