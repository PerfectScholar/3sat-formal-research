import ResidualPhaseRelativeBorderNeutralPivotRun
import ResidualPureSweepNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encNat
private abbrev N := encList V
private abbrev O := encOption encBool
private abbrev Query := CNF Nat × Nat
private abbrev RowQuery := Query × Clause Nat
private abbrev A := encPair C V
private abbrev B := encPair A R

set_option maxHeartbeats 1150000

private theorem only_poly (b : Bool) :
    ComputableInPolyTime (fun p : Nat × Clause Nat => only p.1 b p.2) (encPair V R) encBool := by
  let name := fst V R
  let row := snd V R
  have has (s : Bool) := PureSweep.contains_poly.comp (row.prod (name.prod (const s)))
  exact bool_and' (has b) (bool_not.comp (has (!b)))

theorem clash_poly : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Clause Nat =>
    clash p.1.1 p.1.2 p.2) (encPair (encPair V R) R) encBool := by
  let env := encPair (encPair V R) R
  let input := fst env L
  let lit := snd env L
  have apart := bool_not.comp (beq lit.fst' input.fst'.fst')
  have other := PureSweep.contains_poly.comp (input.snd'.prod (Learn.flip_poly.comp lit))
  exact anyWithInput (test := fun (p : (Nat × Clause Nat) × Clause Nat) (l : Literal Nat) =>
    (l.1 != p.1.1) && p.2.contains (Unate.flip l))
    (fst (encPair V R) R).snd' (bool_and' apart other)

theorem neutral_poly :
    ComputableInPolyTime (fun p : Query => neutral p.1 p.2) A encBool := by
  let incoming := fst B R
  let name := incoming.fst'.snd'
  let q := snd B R
  let r := incoming.snd'
  let candidate := (fst A R).snd'.prod (snd A R)
  have excludes := bool_not.comp ((only_poly false).comp (name.prod q))
  have conflict := clash_poly.comp ((name.prod r).prod q)
  have pair := bool_or' excludes conflict
  have inner := allWithInput
    (test := fun (p : RowQuery) q => !only p.1.2 false q || clash p.1.2 p.2 q)
    (fst A R).fst' pair
  have outer := bool_or' (bool_not.comp ((only_poly true).comp candidate)) inner
  exact allWithInput (test := fun (p : Query) r => !only p.2 true r ||
    p.1.all fun q => !only p.2 false q || clash p.2 r q) (fst C V) outer

theorem candidates_poly : ComputableInPolyTime candidates C N :=
  filterWithInput (test := neutral) (CNF.computableInPolyTime_distinctVars encNat) neutral_poly

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod candidates_poly)

attribute [local irreducible] sweep ClauseRefutation.step HullSplit.solve

theorem step_poly : ComputableInPolyTime step C C := by
  let original := fst C C
  let reduced := snd C C
  have branch := (beq reduced original).ite (ClauseRefutation.step_poly.comp original) reduced
  apply (branch.comp (id'.prod sweep_poly)).of_enc_eq
  intro f
  change C (step f)=C (if (sweep f == f) then ClauseRefutation.step f else sweep f)
  simp [step,beq_iff_eq]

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

abbrev FixedThree := {f : CNF Nat // (∀r∈f, r.length≤3) ∧ candidates f=[] ∧ ClauseRefutation.step f=f}

def encFixed : FixedThree ↪ List Bool := (Function.Embedding.subtype _).trans C

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length≤3)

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

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot
