import ResidualCNFParityEliminationIsolatedTrianglesOccurrenceEscape
import ResidualWidthFreePivotNative

/-! Iterate width-preserving projections that keep occurrence counts at three or lower. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def threeReadCheck (f : CNF Nat) : Bool := f.vars.all fun v => decide (f.vars.count v ≤ 3)

theorem threeReadCheck_exact (f : CNF Nat) : threeReadCheck f = true ↔ ∀ v, f.vars.count v ≤ 3 := by
  simp only [threeReadCheck,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro checks v
    by_cases used : v ∈ f.vars
    · exact checks v used
    · simp only [List.count_eq_zero.mpr used,Nat.zero_le]
  · exact fun checks v _ => checks v

private theorem threeReadCheck_poly : ComputableInPolyTime threeReadCheck encCNF encBool := by
  have names := CNF.computableInPolyTime_vars encNat
  have count := countWithInput (names.comp (fst encCNF encNat)) (snd encCNF encNat)
  have bound := unary_le' count (const 3)
  exact allWithInput (test := fun (f : CNF Nat) (v : Nat) => decide (f.vars.count v ≤ 3)) names bound

def threeReadEligible (p : BoundedPivot.Input) : Bool :=
  BoundedPivot.admissible p && threeReadCheck (BoundedPivot.output p)

def pickThreeRead (f : CNF Nat) : Option Nat := f.vars.find? (fun v => threeReadEligible (f,v))

def threeReadStep (f : CNF Nat) : CNF Nat := (pickThreeRead f).elim f (fun v => BoundedPivot.output (f,v))

private theorem picked_three {f : CNF Nat} {v : Nat} (found : pickThreeRead f = some v) :
    BoundedPivot.admissible (f,v) = true ∧ (∀ w, (BoundedPivot.output (f,v)).vars.count w ≤ 3) := by
  have h : threeReadEligible (f,v) = true := List.find?_some (p := fun v => threeReadEligible (f,v)) found
  obtain ⟨narrow,cap⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨narrow,(threeReadCheck_exact _).mp cap⟩

theorem threeReadStep_sat (f : CNF Nat) : (threeReadStep f).Satisfiable ↔ f.Satisfiable := by
  cases found : pickThreeRead f with
  | none => simp [threeReadStep,found]
  | some v => simpa only [threeReadStep,found,Option.elim_some] using BoundedPivot.output_sat (f,v)

theorem threeReadStep_strict {f : CNF Nat} {v : Nat} (found : pickThreeRead f = some v) :
    (threeReadStep f).length < f.length := by
  simpa only [threeReadStep,found,Option.elim_some] using BoundedPivot.output_decreases (picked_three found).1

theorem threeReadStep_preserves (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) (cap : ∀ w, f.vars.count w ≤ 3) :
    (∀ r ∈ threeReadStep f, r.length ≤ 3) ∧ (∀ w, (threeReadStep f).vars.count w ≤ 3) := by
  cases found : pickThreeRead f with
  | none => simpa only [threeReadStep,found,Option.elim_none] using And.intro width cap
  | some v =>
    simp only [threeReadStep,found,Option.elim_some]
    refine ⟨?_,(picked_three found).2⟩
    intro r used
    exact (BoundedPivot.output_row_cases (picked_three found).1 used).elim (width r) id

private theorem step_ancestry {initial f : CNF Nat} (inherited : f.length ≤ initial.length ∧
    ∀ r ∈ f, r.Subperm initial.flatten) : (threeReadStep f).length ≤ initial.length ∧
    ∀ r ∈ threeReadStep f, r.Subperm initial.flatten := by
  cases found : pickThreeRead f with
  | none => simpa only [threeReadStep,found,Option.elim_none] using inherited
  | some v =>
    refine ⟨(threeReadStep_strict found).le.trans inherited.1,?_⟩
    simp only [threeReadStep,found,Option.elim_some]
    exact fun _ hr => WidthFreePivot.output_row_subperm (p := (f,v)) inherited.2 hr

theorem threeReadStep_poly : ComputableInPolyTime threeReadStep encCNF encCNF := by
  have test : ComputableInPolyTime threeReadEligible (encPair encCNF encNat) encBool :=
    bool_and' BoundedPivot.admissible_poly (threeReadCheck_poly.comp BoundedPivot.output_poly)
  have pick := findWithInput (test := fun f v => threeReadEligible (f,v)) (CNF.computableInPolyTime_vars encNat) test
  exact optionElimWithInput (body := fun f v => BoundedPivot.output (f,v)) pick id' BoundedPivot.output_poly

def finishThreeRead (f : CNF Nat) : CNF Nat := threeReadStep^[f.length] f

theorem finishThreeRead_fixed (f : CNF Nat) : pickThreeRead (finishThreeRead f) = none := by
  have stops (g : CNF Nat) (n : Nat) (enough : g.length ≤ n) : pickThreeRead (threeReadStep^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have nil : g = [] := List.length_eq_zero_iff.mp (by omega)
      subst g
      rfl
    | succ n ih =>
      cases found : pickThreeRead g with
      | none =>
        have fixed : threeReadStep g = g := by simp [threeReadStep,found]
        rw [Function.iterate_fixed fixed,found]
      | some v =>
        rw [Function.iterate_succ_apply]
        have less := threeReadStep_strict found
        exact ih _ (by omega)
  exact stops f f.length le_rfl

theorem finishThreeRead_sat (f : CNF Nat) : (finishThreeRead f).Satisfiable ↔ f.Satisfiable := by
  unfold finishThreeRead
  generalize f.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',threeReadStep_sat,ih]

theorem finishThreeRead_preserves (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) (cap : ∀ w, f.vars.count w ≤ 3) :
    (∀ r ∈ finishThreeRead f, r.length ≤ 3) ∧ (∀ w, (finishThreeRead f).vars.count w ≤ 3) := by
  unfold finishThreeRead
  generalize f.length = n
  induction n with
  | zero => exact ⟨width,cap⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact threeReadStep_preserves _ ih.1 ih.2

theorem finishThreeRead_poly : ComputableInPolyTime finishThreeRead encCNF encCNF := by
  apply iterate (length_list BatchBinary.encRow) id' threeReadStep_poly
    (PolyBounded.self.mul PolyBounded.self)
  intro f n enough
  clear enough
  have inherited : let g := threeReadStep^[n] f; g.length ≤ f.length ∧ ∀ r ∈ g, r.Subperm f.flatten := by
    induction n with
    | zero => exact ⟨le_rfl,fun r used => (WidthFreePivot.row_in_flatten used).subperm⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_ancestry ih
  have size := WidthFreePivot.encoding_bound inherited.1 inherited.2
  exact size.trans (Nat.mul_le_mul_right _ (length_le_length_encList BatchBinary.encRow f))

def solveThreeRead (f : CNF Nat) : Option Bool := solveSettled (finishThreeRead f)

theorem solveThreeRead_exact {f : CNF Nat} {b : Bool} (hit : solveThreeRead f = some b) : b = true ↔ f.Satisfiable :=
  (solveSettled_exact hit).trans (finishThreeRead_sat f)

theorem solveThreeRead_poly : ComputableInPolyTime solveThreeRead encCNF (encOption encBool) :=
  solveSettled_poly.comp finishThreeRead_poly

def overlappingThree : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,false)]]

theorem overlappingThree_decided : solveSettled overlappingThree = none ∧ solveThreeRead overlappingThree = some true :=
  by decide

theorem capEscape_refused : pickThreeRead capEscape = none ∧ solveThreeRead capEscape = none := by decide

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.threeReadStep_preserves
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.finishThreeRead_fixed
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.finishThreeRead_preserves
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveThreeRead_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveThreeRead_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.overlappingThree_decided
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.capEscape_refused
