import ResidualPhaseRelativeBorderClauseRefutationRun

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseSubclause (removeLiteral)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev A := encPair C R
private abbrev Q := encPair A L
private abbrev O := encOption encBool

set_option maxHeartbeats 1150000

private theorem applyPins_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.restrictList p.2) A C :=
  (foldl_spec (encA := L) (encL := R) (step := fun (f : CNF Nat) (l : Literal Nat) => CNF.restrict f l.1 l.2)
    (snd C R) (fst C R) TwoTerminal.restrict_poly
    (fun p _ g => Minimum.bits g ≤ Minimum.bits p.1) (fun _ => le_rfl)
    (fun _ _ g l _ h => (ForcedBatch.restrict_one_bits g l).trans h)
    PolyBounded.self (fun p _ g _ h => h.trans (by
      change (C p.1).length ≤ (A p).length
      rw [length_encPair]
      omega))).1

theorem refutes_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => refutes p.1 p.2) A encBool := by
  unfold refutes
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (ForcedBatch.binary_poly.comp applyPins_poly))

theorem canDrop_poly : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat =>
    canDrop p.1.1 p.1.2 p.2) Q encBool := by
  let row := (fst A L).snd'
  have tail := Learn.without_poly.comp (row.prod (snd A L))
  have denial := (map Learn.flip_poly).comp tail
  have disproves := refutes_poly.comp ((fst A L).fst'.prod denial)
  unfold canDrop
  exact Learn.canDrop_poly.ite (const true) disproves

theorem shorten_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => shorten p.1 p.2) A R := by
  let row := snd C R
  have find := findWithInput (test := fun (p : CNF Nat × Clause Nat) l => canDrop p.1 p.2 l) row canDrop_poly
  exact optionElimWithInput (body := fun (p : CNF Nat × Clause Nat) l => removeLiteral p.2 l)
    find row (Learn.without_poly.comp ((fst A L).snd'.prod (snd A L)))

theorem sweep_poly : ComputableInPolyTime sweep C C := mapWithInput (f := shorten) id' shorten_poly

attribute [local irreducible] ForcedBatch.step sweep HullSplit.solve

theorem step_poly : ComputableInPolyTime step C C := by
  unfold step
  exact ForcedBatch.step_poly.comp sweep_poly

theorem run_poly : ComputableInPolyTime run C C := by
  have names := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have count : ComputableInPolyTime Learn.rank C encUnary := by
    apply (unary_add' (encoding_length C) names).of_enc_eq
    intro f
    change encUnary ((C f).length + f.numVars) = encUnary ((C f).length + f.distinctVars.length)
    rw [CNF.length_distinctVars]
  exact (iterate_spec count id' step_poly (fun (f : CNF Nat) _ g => Minimum.bits g ≤ Minimum.bits f)
    (fun _ => le_rfl) (fun _ _ g _ h => (step_bits g).trans h)
    (size := Minimum.bits) PolyBounded.self (fun _ _ _ _ h => h)).1

theorem solve_poly : ComputableInPolyTime solve C O := by
  have fallback := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) HullSplit.solve_poly
    Pool.solve_poly ((optionSome encBool).comp (snd C encBool))
  apply (fallback.comp run_poly).of_enc_eq
  intro f
  change O ((HullSplit.solve (run f)).orElse fun _ => Pool.solve (run f)) =
    O ((HullSplit.solve (run f)).elim (Pool.solve (run f)) some)
  cases HullSplit.solve (run f) <;> rfl

abbrev FixedThree := {f : CNF Nat // (∀r∈f, r.length≤3) ∧ Ready f ∧
  ForcedBatch.forced f=[] ∧ Learn.jointStep f=f}

def encFixed : FixedThree ↪ List Bool := (Function.Embedding.subtype _).trans C

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f=true ↔ ∀r∈f, r.length≤3 := by
  simp [widthCheck,List.all_eq_true]

def reduceToFixed (f : CNF Nat) : FixedThree :=
  if wide : widthCheck f then
    ⟨run f,run_width ((widthCheck_iff f).mp wide),run_fixed f⟩
  else
    ⟨run [[]],run_width (by simp),run_fixed [[]]⟩

theorem reduceToFixed_poly : ComputableInPolyTime reduceToFixed C encFixed := by
  have test : ComputableInPolyTime widthCheck C encBool := computableInPolyTime_all_length_le 3
  apply (test.ite run_poly (const (run [[]]))).of_enc_eq
  intro f
  by_cases h : widthCheck f=true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_exact (f : CNF Nat) : (reduceToFixed f).val.Satisfiable ↔ f∈ThreeSAT := by
  change (reduceToFixed f).val.Satisfiable ↔ (∀r∈f, r.length≤3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f=true
  · simpa [reduceToFixed,h] using run_sat f
  · have no : ¬ (run [[]]).Satisfiable := by
      rw [run_sat]
      simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

theorem P_eq_NP_of_fixed_solver (ask : FixedThree → Bool) (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀f, ask f=true ↔ f.val.Satisfiable) {Input : Type} (encoding : Input ↪ List Bool) :
    P encoding = NP encoding :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_exact f)) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation
