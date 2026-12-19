import ResidualPhaseAffineProjection
import ResidualPhaseSparseResolutionNative

namespace CanonicalResidual.PhaseJoin.AffineRows

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encNames := encList encNat
abbrev encEqn := encAffineEquation encNat
abbrev encSystem := XORSAT.encoding
private abbrev encStep := encPair (encPair encNames encSystem) encNat

theorem labels_poly : ComputableInPolyTime XORSAT.labels encSystem encNames := by
  change ComputableInPolyTime XORSAT.labels (encList encEqn) encNames
  unfold XORSAT.labels
  fun_prop

private theorem coefficient_poly : ComputableInPolyTime (fun p : List Nat × Nat => XORSAT.coefficient p.1 p.2)
    (encPair encNames encNat) encBool := by
  have bits : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map fun w => decide (w = p.2))
      (encPair encNames encNat) encBits := by fun_prop
  exact XORSAT.computableInPolyTime_sum.comp bits

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) encEqn encNames :=
  encAffineEquation_vars_polyTime encNat id'

private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) encEqn encBool :=
  encAffineEquation_rhs_polyTime encNat id'

private theorem make_poly : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
    (encPair encNames encBool) encEqn := by fun_prop

theorem canonical_poly : ComputableInPolyTime (fun p : List Nat × Eqn => canonical p.1 p.2)
    (encPair encNames encEqn) encEqn := by
  let arg := encPair encNames encEqn
  let framed := (fst arg encNat).snd'
  have selected := filterWithInput (test := fun (p : List Nat × Eqn) v => XORSAT.coefficient p.2.vars v)
    (fst encNames encEqn) (coefficient_poly.comp ((vars_poly.comp framed).prod (snd arg encNat)))
  exact make_poly.comp (selected.prod (rhs_poly.comp (snd encNames encEqn)))

theorem plus_poly : ComputableInPolyTime (fun p : List Nat × (Eqn × Eqn) => plus p.1 p.2.1 p.2.2)
    (encPair encNames (encPair encEqn encEqn)) encEqn := by
  let two := encPair encEqn encEqn
  let input := encPair encNames two
  let both := snd encNames two
  let rows := (fst input encNat).snd'
  let v := snd input encNat
  have coeffA := coefficient_poly.comp ((vars_poly.comp rows.fst').prod v)
  have coeffB := coefficient_poly.comp ((vars_poly.comp rows.snd').prod v)
  have support := filterWithInput (test := fun (p : List Nat × (Eqn × Eqn)) v =>
    XORSAT.coefficient p.2.1.vars v + XORSAT.coefficient p.2.2.vars v) (fst encNames two)
      (bool_xor.comp (coeffA.prod coeffB))
  have rhs := bool_xor.comp ((rhs_poly.comp both.fst').prod (rhs_poly.comp both.snd'))
  exact make_poly.comp (support.prod rhs)

private theorem trim_poly : ComputableInPolyTime trim encSystem encSystem := by
  have empty : ComputableInPolyTime (List.isEmpty (α := Nat)) encNames encBool := by fun_prop
  have useful : ComputableInPolyTime nontrivial encEqn encBool :=
    bool_or' (bool_not.comp (empty.comp vars_poly)) rhs_poly
  exact (AutarkyProfile.dedup_poly encEqn).comp (filter useful)

theorem normalize_poly : ComputableInPolyTime (fun p : List Nat × Equations => normalize p.1 p.2)
    (encPair encNames encSystem) encSystem := by
  let arg := encPair encNames encSystem
  have entries := mapWithInput (f := fun (p : List Nat × Equations) e => canonical p.1 e)
    (snd encNames encSystem) (canonical_poly.comp ((fst arg encEqn).fst'.prod (snd arg encEqn)))
  exact trim_poly.comp entries

theorem step_poly : ComputableInPolyTime (fun p : (List Nat × Equations) × Nat => step p.1.1 p.2 p.1.2)
    encStep encSystem := by
  let arg := encStep
  let whole := fst (encPair encNames encSystem) encNat
  let rows := whole.snd'
  let read := fst arg encEqn
  let item := snd arg encEqn
  have locate := findWithInput (test := fun (p : (List Nat × Equations) × Nat) e => e.vars.contains p.2)
    rows (contains (vars_poly.comp item) read.snd')
  let pack := encPair arg encEqn
  let base := fst pack encEqn
  let raw := snd pack encEqn
  let prev := snd arg encEqn
  let view := (fst arg encEqn).fst'.fst'
  let focus := (fst arg encEqn).snd'
  have test := contains (vars_poly.comp raw) (focus.comp base)
  have sum := plus_poly.comp ((view.comp base).prod (raw.prod (prev.comp base)))
  have selected : ComputableInPolyTime (fun p : (((List Nat × Equations) × Nat) × Eqn) × Eqn =>
      clear p.1.1.1.1 p.1.1.2 p.1.2 p.2) (encPair pack encEqn) encEqn := test.ite sum raw
  have mapRows := mapWithInput (f := fun (p : ((List Nat × Equations) × Nat) × Eqn) e =>
    clear p.1.1.1 p.1.2 p.2 e) (rows.comp (fst arg encEqn)) selected
  exact optionElimWithInput (body := fun (p : (List Nat × Equations) × Nat) e =>
    trim (p.1.2.map (clear p.1.1 p.2 e))) locate rows (trim_poly.comp mapRows)

theorem board_size {ns : List Nat} {rows : Equations} (fit : Board ns rows) :
    (encSystem rows).length ≤ rows.length * (4 * (encNames ns).length + 5) := by
  induction rows with
  | nil => simp [encSystem,XORSAT.encoding]
  | cons e rows ih =>
    have nameBound := length_encList_sublist encNat (fit e List.mem_cons_self)
    change (encList encNat e.vars).length ≤ (encNames ns).length at nameBound
    have tail := ih (fun h hh => fit h (List.mem_cons_of_mem _ hh))
    change (encList encEqn (e::rows)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,encAffineEquation_apply,length_encPair]
    simp only [encBool_apply,List.length_nil,List.length_cons]
    rw [Nat.succ_mul rows.length (4 * (encNames ns).length + 5)]
    change (encList encEqn rows).length ≤ _ at tail
    omega

theorem project_size (rows : Equations) (hidden : List Nat) : (encSystem (project rows hidden)).length ≤
    rows.length * (4 * (encNames (XORSAT.labels rows)).length + 5) :=
  (board_size (project_board rows hidden)).trans (Nat.mul_le_mul_right _ (project_length rows hidden))

set_option maxHeartbeats 800000 in
theorem project_poly : ComputableInPolyTime (fun p : Equations × List Nat => project p.1 p.2)
    (encPair encSystem encNames) encSystem := by
  let source := fst encSystem encNames
  let names := labels_poly.comp source
  let n := (length_list encEqn).comp source
  have count : PolyBounded (fun p : Equations × List Nat => (encPair encSystem encNames p).length)
      (fun p => p.1.length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using n.polyBounded_length
  have cap := count.mul ((((PolyBounded.const 4).mul names.polyBounded_length)).add (PolyBounded.const 5))
  let inv (p : Equations × List Nat) (_ : List Nat) (rows : Equations) : Prop :=
    Board (XORSAT.labels p.1) rows ∧ rows.length ≤ p.1.length
  exact (foldlWith_spec (step := fun ns rows v => step ns v rows) names (snd encSystem encNames)
    (normalize_poly.comp (names.prod source)) step_poly inv
    (fun p => ⟨normalize_board (XORSAT.labels p.1) p.1,normalize_length (XORSAT.labels p.1) p.1⟩)
    (fun p _ rows v _ h => ⟨step_board v h.1,(step_length _ _ _).trans h.2⟩) cap
    (fun _ _ rows _ h => (board_size h.1).trans (Nat.mul_le_mul_right _ h.2))).1

end CanonicalResidual.PhaseJoin.AffineRows

#print axioms CanonicalResidual.PhaseJoin.AffineRows.project_size
#print axioms CanonicalResidual.PhaseJoin.AffineRows.project_poly
