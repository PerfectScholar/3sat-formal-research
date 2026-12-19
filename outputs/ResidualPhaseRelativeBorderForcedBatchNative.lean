import ResidualPhaseRelativeBorderForcedBatchRun

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encList encNat
private abbrev O := encOption encBool

set_option maxHeartbeats 1000000
attribute [local irreducible] HullSplit.solve

theorem binary_poly : ComputableInPolyTime HornHull.binaryPart C C :=
  filter (unary_le' (length_list L) (const 2))

theorem rejects_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => rejects p.1 p.2) (encPair C L) encBool := by
  let l := snd C L
  have pin := TwoTerminal.restrict_poly.comp ((fst C L).prod (l.fst'.prod (bool_not.comp l.snd')))
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (binary_poly.comp pin))

private theorem signed_poly : ComputableInPolyTime ConsequenceClosure.signedNames N R := by
  have one (b : Bool) : ComputableInPolyTime (fun p : List Nat × Nat => (p.2,b)) (encPair N encNat) L :=
    (snd N encNat).prod (const b)
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' (one false) (cons' (one true) (const [])))

theorem forced_poly : ComputableInPolyTime forced C R :=
  filterWithInput (test := rejects) (signed_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) rejects_poly

theorem restrict_poly : ComputableInPolyTime restrict C C :=
  (foldl_spec (encA := L) (encL := R) (step := fun (f : CNF Nat) (l : Literal Nat) => CNF.restrict f l.1 l.2)
    forced_poly id' TwoTerminal.restrict_poly
    (fun x _ g => Minimum.bits g ≤ Minimum.bits x) (fun _ => le_rfl)
    (fun _ _ g l _ h => (restrict_one_bits g l).trans h)
    (size := Minimum.bits) PolyBounded.self (fun _ _ _ _ h => h)).1

attribute [local irreducible] Learn.jointStep restrict

theorem step_poly : ComputableInPolyTime step C C := by
  unfold step
  exact Learn.jointStep_poly.comp restrict_poly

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

theorem solveFixed_poly : ComputableInPolyTime solveFixed C O := by
  have fallback := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) HullSplit.solve_poly
    Pool.solve_poly ((optionSome encBool).comp (snd C encBool))
  apply (fallback.comp run_poly).of_enc_eq
  intro f
  change O ((HullSplit.solve (run f)).orElse fun _ => Pool.solve (run f)) =
    O ((HullSplit.solve (run f)).elim (Pool.solve (run f)) some)
  cases HullSplit.solve (run f) <;> rfl

theorem solve_poly : ComputableInPolyTime solve C O := by
  have first := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) HullSplit.solve_poly
    solveFixed_poly ((optionSome encBool).comp (snd C encBool))
  apply (first.comp restrict_poly).of_enc_eq
  intro f
  change O ((HullSplit.solve (restrict f)).orElse fun _ => solveFixed (restrict f)) =
    O ((HullSplit.solve (restrict f)).elim (solveFixed (restrict f)) some)
  cases HullSplit.solve (restrict f) <;> rfl

abbrev FixedThree := {f : CNF Nat // (∀r∈f, r.length ≤ 3) ∧ forced f = [] ∧ Learn.jointStep f = f}

def encFixed : FixedThree ↪ List Bool := (Function.Embedding.subtype _).trans C

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀r∈f, r.length ≤ 3 := by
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
  by_cases h : widthCheck f = true <;> simp [reduceToFixed,h,encFixed]

theorem reduceToFixed_exact (f : CNF Nat) : (reduceToFixed f).val.Satisfiable ↔ f ∈ ThreeSAT := by
  change (reduceToFixed f).val.Satisfiable ↔ (∀r∈f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases h : widthCheck f = true
  · simpa [reduceToFixed,h] using run_sat f
  · have no : ¬ (run [[]]).Satisfiable := by
      rw [run_sat]
      simp [CNF.Satisfiable,CNF.eval_cons]
    simp [reduceToFixed,h,no]

theorem P_eq_NP_of_fixed_solver (ask : FixedThree → Bool) (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀f, ask f = true ↔ f.val.Satisfiable) {Input : Type} (encoding : Input ↪ List Bool) :
    P encoding = NP encoding :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceToFixed)
    (native.comp reduceToFixed_poly) (fun f => (correct _).trans (reduceToFixed_exact f)) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.ForcedBatch
