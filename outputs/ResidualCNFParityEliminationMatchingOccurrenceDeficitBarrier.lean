import ResidualCNFParityEliminationMatchingOccurrenceRank

/-! Raising the fixed reservation cap cannot make this branch cover the hard
image: satisfiability-preserving padding forces the exact deficit above any cap. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

private def widthNormalize (f : CNF Nat) : CNF Nat :=
  if widthCheck f then f else [[]]

private theorem widthNormalize_width (f : CNF Nat) : WidthThree (widthNormalize f) := by
  by_cases good : widthCheck f = true
  · rw [widthNormalize,ite_eq_left good]
    exact (widthCheck_exact f).mp good
  · rw [widthNormalize,ite_eq_right good]
    intro r h
    obtain rfl := List.mem_singleton.mp h
    decide

private theorem widthNormalize_exact (f : CNF Nat) : widthNormalize f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  by_cases good : widthCheck f = true
  · simp [widthNormalize,good]
  · rw [widthNormalize,ite_eq_right good]
    have no : ¬ WidthThree f := fun yes => good ((widthCheck_exact f).mpr yes)
    change ((WidthThree ([[]] : CNF Nat) ∧ CNF.Satisfiable ([[]] : CNF Nat)) ↔
      WidthThree f ∧ f.Satisfiable)
    simp [no,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]

private theorem widthNormalize_poly : ComputableInPolyTime widthNormalize encCNF encCNF :=
  widthCheck_poly.ite id' (const ([[]] : CNF Nat))

private theorem padded_width {f : CNF Nat} (width : WidthThree f) : WidthThree (padded f) := by
  intro r used
  rcases List.mem_append.mp used with prefixRow | rest
  · simp only [padding,List.mem_cons,List.not_mem_nil,or_false] at prefixRow
    rcases prefixRow with rfl | rfl | rfl <;> decide
  · obtain ⟨old,seen,rfl⟩ := List.mem_map.mp rest
    simpa [Clause.relabel] using width old seen

private theorem iterate_width {f : CNF Nat} (width : WidthThree f) (n : Nat) : WidthThree (padded^[n] f) := by
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact padded_width ih

private theorem iterate_sat (f : CNF Nat) (n : Nat) : (padded^[n] f).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (padded_sat _).trans ih

private theorem iterate_length (f : CNF Nat) (n : Nat) : (padded^[n] f).length = f.length + 3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have add (g : CNF Nat) : (padded g).length = 3 + g.length := by
      simp [padded,padding,CNF.relabel]
      omega
    rw [add,ih]
    omega

private theorem iterate_poly (n : Nat) : ComputableInPolyTime (padded^[n]) encCNF encCNF := by
  induction n with
  | zero => exact id'
  | succ n ih =>
    have comp := padded_poly.comp ih
    exact comp.of_enc_eq (fun f => by rw [Function.iterate_succ_apply']; rfl)

private def preparedSource (k : Nat) (f : CNF Nat) : CNF Nat :=
  (padded^[k+1]) (widthNormalize f)

def aboveCapImage (k : Nat) (f : CNF Nat) : ParityCNF :=
  boundedImage (repeatRows (preparedSource k f))

theorem aboveCapImage_poly (k : Nat) : ComputableInPolyTime (aboveCapImage k) encCNF encParityCNF :=
  boundedImage_poly.comp (repeatRows_poly.comp ((iterate_poly (k+1)).comp widthNormalize_poly))

private theorem prepared_width (k : Nat) (f : CNF Nat) : WidthThree (preparedSource k f) :=
  iterate_width (widthNormalize_width f) _

theorem aboveCapImage_declines (k : Nat) (f : CNF Nat) : deficitProbe k (aboveCapImage k f) = none := by
  have upper : k < 2 * (preparedSource k f).length := by
    unfold preparedSource
    rw [iterate_length]
    omega
  have test := repeatRows_deficit_exact (prepared_width k f) k
  change (deficitProbe k (aboveCapImage k f)).isSome = decide (2*(preparedSource k f).length ≤ k) at test
  by_cases returned : deficitProbe k (aboveCapImage k f) = none
  · exact returned
  · cases h : deficitProbe k (aboveCapImage k f) with
    | none => rfl
    | some b => simp [h,Nat.not_le_of_lt upper] at test

theorem aboveCapImage_exact (k : Nat) (f : CNF Nat) :
    (∃ a, parityEval (aboveCapImage k f) a = true) ↔ f ∈ ThreeSAT := by
  have widthP := prepared_width k f
  have widthN := widthNormalize_width f
  have normalized : preparedSource k f ∈ ThreeSAT ↔ widthNormalize f ∈ ThreeSAT := by
    change (WidthThree (preparedSource k f) ∧ (preparedSource k f).Satisfiable) ↔
      WidthThree (widthNormalize f) ∧ (widthNormalize f).Satisfiable
    have sat := iterate_sat (widthNormalize f) (k+1)
    exact ⟨fun p => ⟨widthN,sat.mp p.2⟩,fun p => ⟨widthP,sat.mpr p.2⟩⟩
  exact (boundedImage_exact _).trans ((repeatRows_threeSAT _).trans
    (normalized.trans (widthNormalize_exact f)))

theorem aboveCapImage_compiles (k : Nat) (f : CNF Nat) :
    compile (Fundamental.prepare (aboveCapImage k f)) = some (compiledInput (aboveCapImage k f)) := by
  let source := repeatRows (preparedSource k f)
  obtain ⟨_,admit,small⟩ := boundedImage_keeps_class source
  exact compile_succeeds admit (guarded_menus_width (split_bounds source).1) small

def AboveCap (k : Nat) : Set ParityCNF :=
  {g | Shape g ∧ ready (Fundamental.prepare g) = true ∧ SmallComponents g ∧
    compile (Fundamental.prepare g) = some (compiledInput g) ∧ deficitProbe k g = none ∧
      ∃ a, parityEval g a = true}

theorem aboveCap_npHard (k : Nat) : NPHard encParityCNF (AboveCap k) := by
  apply ThreeSAT_npHard.trans
  refine ⟨aboveCapImage k,aboveCapImage_poly k,fun f => ?_⟩
  obtain ⟨shape,admit,small⟩ := boundedImage_keeps_class (repeatRows (preparedSource k f))
  exact ⟨fun yes => ⟨shape,admit,small,aboveCapImage_compiles k f,
      aboveCapImage_declines k f,(aboveCapImage_exact k f).mpr yes⟩,
    fun yes => (aboveCapImage_exact k f).mp yes.2.2.2.2.2⟩

theorem P_eq_NP_if_decides_above_cap (k : Nat) (solve : ParityCNF → Bool)
    (cost : ComputableInPolyTime solve encParityCNF encBool)
    (correct : ∀ g, Shape g → ready (Fundamental.prepare g) = true → SmallComponents g →
      compile (Fundamental.prepare g) = some (compiledInput g) →
      deficitProbe k g = none → (solve g = true ↔ ∃ a, parityEval g a = true))
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨solve ∘ aboveCapImage k,cost.comp (aboveCapImage_poly k),fun f => ?_⟩
  obtain ⟨shape,admit,small⟩ := boundedImage_keeps_class (repeatRows (preparedSource k f))
  exact ((correct _ shape admit small (aboveCapImage_compiles k f) (aboveCapImage_declines k f)).trans
    (aboveCapImage_exact k f)).symm

private def twoUnits (sign : Bool) : CNF Nat := [[(0,true)],[(0,sign)]]

private theorem twoUnits_width (b : Bool) : WidthThree (twoUnits b) := by
  intro r used
  simp only [twoUnits,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp

private theorem twoUnits_repeated (b : Bool) : RepeatedNames (twoUnits b) := by
  intro v used
  have key : v = 0 := by simpa [twoUnits,CNF.vars] using used
  subst v
  simp [twoUnits,CNF.vars]

theorem opposite_unit_images_deficit_two (b : Bool) (k : Nat) :
    (solveThreeSATAtDeficit k (twoUnits b)).isSome = decide (2 ≤ k) :=
  repeated_source_cap_exact (twoUnits_width b) (twoUnits_repeated b) k

theorem opposite_unit_images_decide_at_two :
    solveThreeSATAtDeficit 2 (twoUnits true) = some true ∧
      solveThreeSATAtDeficit 2 (twoUnits false) = some false := by
  have good : twoUnits true ∈ ThreeSAT :=
    ⟨twoUnits_width true,fun _ => true,by decide +kernel⟩
  have bad : twoUnits false ∉ ThreeSAT := by
    rintro ⟨_,a,h⟩
    cases e : a 0 <;> simp [twoUnits,CNF.eval_cons,Clause.eval_cons,Literal.eval,e] at h
  constructor
  · cases h : solveThreeSATAtDeficit 2 (twoUnits true) with
    | none => have test := opposite_unit_images_deficit_two true 2; simp [h] at test
    | some b => exact congrArg some ((solveThreeSATAtDeficit_exact h).mpr good)
  · cases h : solveThreeSATAtDeficit 2 (twoUnits false) with
    | none => have test := opposite_unit_images_deficit_two false 2; simp [h] at test
    | some b =>
      exact congrArg some (Bool.eq_false_iff.mpr (fun yes => bad ((solveThreeSATAtDeficit_exact h).mp yes)))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
