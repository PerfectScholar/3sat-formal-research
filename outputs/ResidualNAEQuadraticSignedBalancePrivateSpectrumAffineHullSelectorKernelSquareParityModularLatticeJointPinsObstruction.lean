import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsCoverage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 3000000

def removeCoord (is : List Nat) (i : Nat) : List Nat := is.filter (fun j=> !(j==i))

theorem remove_mem (is : List Nat) (i j : Nat) :
    j∈removeCoord is i↔j∈is∧j≠i := by simp [removeCoord]

theorem remove_subset (is : List Nat) (i : Nat) : removeCoord is i⊆is :=
  fun _ h=>(remove_mem is i _).mp h |>.1

theorem remove_mono (is js : List Nat) (i : Nat) (sub : js⊆is) :
    removeCoord js i⊆removeCoord is i := by
  intro j jm
  obtain ⟨mem,ne⟩ := (remove_mem js i j).mp jm
  exact (remove_mem is i j).mpr ⟨sub mem,ne⟩

def trimStep (n : Nat) (rs : Rows) (kept : List Nat) (i : Nat) : List Nat :=
  let rest := removeCoord kept i
  if directionTest n rs rest then kept else rest

theorem trim_subset (n : Nat) (rs : Rows) (kept : List Nat) (i : Nat) :
    trimStep n rs kept i⊆kept := by
  by_cases h : directionTest n rs (removeCoord kept i)=true
  · simp [trimStep,h]
  · simpa [trimStep,h] using (remove_subset kept i)

theorem trim_fails (n : Nat) (rs : Rows) (kept : List Nat) (i : Nat)
    (no : directionTest n rs kept=false) : directionTest n rs (trimStep n rs kept i)=false := by
  unfold trimStep
  cases h : directionTest n rs (removeCoord kept i) <;> simp [h,no]

theorem trim_tested (n : Nat) (rs : Rows) (kept : List Nat) (i : Nat)
    (inside : i∈trimStep n rs kept i) :
    directionTest n rs (removeCoord (trimStep n rs kept i) i)=true := by
  unfold trimStep at inside ⊢
  cases h : directionTest n rs (removeCoord kept i)
  · simp only [h,Bool.false_eq_true,ite_false] at inside
    exact False.elim (((remove_mem kept i i).mp inside).2 rfl)
  · simp [h]

theorem fold_subset (n : Nat) (rs : Rows) (todo kept : List Nat) :
    todo.foldl (trimStep n rs) kept⊆kept := by
  induction todo generalizing kept with
  | nil => exact List.Subset.refl _
  | cons i todo ih =>
    exact fun _ h=>trim_subset n rs kept i (ih (trimStep n rs kept i) h)

theorem fold_fails (n : Nat) (rs : Rows) (todo kept : List Nat)
    (no : directionTest n rs kept=false) : directionTest n rs (todo.foldl (trimStep n rs) kept)=false := by
  induction todo generalizing kept with
  | nil => exact no
  | cons i todo ih =>
    exact ih (trimStep n rs kept i) (trim_fails n rs kept i no)

theorem fold_tested (n : Nat) (rs : Rows) (todo kept : List Nat) (i : Nat)
    (tested : i∈todo) (inside : i∈todo.foldl (trimStep n rs) kept) :
    directionTest n rs (removeCoord (todo.foldl (trimStep n rs) kept) i)=true := by
  induction todo generalizing kept with
  | nil => simp at tested
  | cons j todo ih =>
    rcases List.mem_cons.mp tested with eq|tail
    · subst j
      let next := trimStep n rs kept i
      have sub := fold_subset n rs todo next
      have pass := trim_tested n rs kept i (sub inside)
      exact direction_test_mono _ _ _ _ (remove_mono next _ i sub) pass
    · exact ih (trimStep n rs kept j) tail inside

theorem direction_dedup (n : Nat) (rs : Rows) (is : List Nat) :
    directionTest n rs is.dedup=directionTest n rs is := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨direction_test_mono n rs is.dedup is (fun _ h=>List.mem_dedup.mpr h),
    direction_test_mono n rs is is.dedup (fun _ h=>List.mem_dedup.mp h)⟩

def shrink (n : Nat) (rs : Rows) (is : List Nat) : List Nat :=
  is.foldl (trimStep n rs) is

def minimalSet (n : Nat) (rs : Rows) (is : List Nat) : List Nat :=
  shrink n rs is.dedup

theorem minimal_subset (n : Nat) (rs : Rows) (is : List Nat) :
    minimalSet n rs is⊆is :=
  fun _ h=>List.mem_dedup.mp (fold_subset n rs is.dedup is.dedup h)

theorem minimal_fails (n : Nat) (rs : Rows) (is : List Nat) (no : directionTest n rs is=false) :
    directionTest n rs (minimalSet n rs is)=false :=
  fold_fails n rs is.dedup is.dedup ((direction_dedup n rs is).trans no)

theorem minimal_removal (n : Nat) (rs : Rows) (is : List Nat) (i : Nat) (im : i∈minimalSet n rs is) :
    directionTest n rs (removeCoord (minimalSet n rs is) i)=true := by
  have sub := fold_subset n rs is.dedup is.dedup
  exact fold_tested n rs is.dedup is.dedup i (sub im) im

theorem minimal_proper (n : Nat) (rs : Rows) (is js : List Nat)
    (sub : js⊆minimalSet n rs is) (proper : ∃ i∈minimalSet n rs is,i∉js) :
    directionTest n rs js=true := by
  obtain ⟨i,im,no⟩ := proper
  apply direction_test_mono n rs _ js _ (minimal_removal n rs is i im)
  intro j jm
  have ne : j≠i := fun eq=>no (eq ▸ jm)
  exact (remove_mem _ _ _).mpr ⟨sub jm,ne⟩

theorem minimal_nonempty (n : Nat) (rs : Rows) (is : List Nat) (no : directionTest n rs is=false) :
    minimalSet n rs is≠[] := by
  intro eq
  have h := minimal_fails n rs is no
  rw [eq,direction_empty] at h
  contradiction

def missingUnit (n : Nat) (rs : Rows) (is : List Nat) : Option Nat :=
  let d := sharedDivisor n rs is
  is.find? (fun i=> !(unitQuery n rs is d i))

theorem missing_unit_sound (n : Nat) (rs : Rows) (is : List Nat) (i : Nat) (scope : Scoped n is)
    (found : missingUnit n rs is=some i) :
    i∈is∧¬∃ z,HomogeneousSolution n rs z∧Pins is (oneAt i) z := by
  unfold missingUnit at found
  have mem := List.mem_of_find?_eq_some found
  have no := List.find?_some found
  refine ⟨mem,fun h=>?_⟩
  rw [(shared_query_exact n rs is i scope).mpr h] at no
  contradiction

theorem missing_unit_exists (n : Nat) (rs : Rows) (is : List Nat) (scope : Scoped n is)
    (no : directionTest n rs is=false) : ∃ i,missingUnit n rs is=some i := by
  cases h : missingUnit n rs is with
  | some i => exact ⟨i,rfl⟩
  | none =>
    unfold missingUnit at h
    have pass : (is.all (unitQuery n rs is (sharedDivisor n rs is)))=true := by
      apply List.all_eq_true.mpr
      intro i im
      have test := List.find?_eq_none.mp h i im
      simpa using test
    have eq : directionTest n rs is=true := by
      simp [directionTest,(valid_pins_exact n is).mpr scope,pass]
    rw [eq] at no
    contradiction

def targetOf (pattern : Option Nat) (j : Nat) : Int :=
  match pattern with
  | none => 0
  | some i => oneAt i j

def forbiddenPattern (n : Nat) (rs : Rows) (is : List Nat) : Option (Option Nat) :=
  if integerSolve n (pinSystem n rs is (fun _=>0)) then
    (missingUnit n rs is).map some
  else some none

theorem forbidden_pattern_sound (n : Nat) (rs : Rows) (is : List Nat) (pattern : Option Nat)
    (scope : Scoped n is) (found : forbiddenPattern n rs is=some pattern) :
    ¬Covered n rs is (targetOf pattern) := by
  unfold forbiddenPattern at found
  cases zero : integerSolve n (pinSystem n rs is (fun _=>0))
  · simp only [zero,Bool.false_eq_true,ite_false,Option.some.injEq] at found
    subst pattern
    intro h
    have ok := (pinned_solve_exact n rs is _ scope).mpr h
    change integerSolve n (pinSystem n rs is (fun _=>0))=true at ok
    rw [zero] at ok
    contradiction
  · simp only [zero,ite_true] at found
    cases miss : missingUnit n rs is with
    | none => simp [miss] at found
    | some i =>
      simp only [miss,Option.map_some,Option.some.injEq] at found
      subst pattern
      intro h
      have z := (pinned_solve_exact n rs is _ scope).mp zero
      obtain ⟨x,xfit,xpin⟩ := z
      obtain ⟨y,yfit,ypin⟩ := h
      have bad := (missing_unit_sound n rs is i scope miss).2
      apply bad
      refine ⟨fun j=>y j-x j,fun r rm=>?_,fun j jm=>?_⟩
      · rw [difference_value,yfit r rm,xfit r rm,sub_self]
      · change y j-x j=oneAt i j
        rw [ypin j jm,xpin j jm,sub_zero]
        rfl

theorem forbidden_pattern_exists (n : Nat) (rs : Rows) (is : List Nat) (scope : Scoped n is)
    (no : directionTest n rs is=false) : ∃ pattern,forbiddenPattern n rs is=some pattern := by
  unfold forbiddenPattern
  cases zero : integerSolve n (pinSystem n rs is (fun _=>0))
  · exact ⟨none,by simp⟩
  · obtain ⟨i,eq⟩ := missing_unit_exists n rs is scope no
    exact ⟨some i,by simp [eq]⟩

def obstruction (n : Nat) (rs : Rows) (is : List Nat) : Option (List Nat×Option Nat) :=
  if validPins n is && !(directionTest n rs is) then
    let small := minimalSet n rs is
    (forbiddenPattern n rs small).map (fun p=>(small,p))
  else none

theorem obstruction_exists (n : Nat) (rs : Rows) (is : List Nat) (scope : Scoped n is)
    (no : directionTest n rs is=false) : ∃ result,obstruction n rs is=some result := by
  let small := minimalSet n rs is
  have fit : Scoped n small := fun i im=>scope i (minimal_subset n rs is im)
  obtain ⟨p,h⟩ := forbidden_pattern_exists n rs small fit (minimal_fails n rs is no)
  exact ⟨(small,p),by simp [obstruction,(valid_pins_exact n is).mpr scope,no,small,h]⟩

theorem obstruction_sound (n : Nat) (rs : Rows) (is js : List Nat) (p : Option Nat)
    (found : obstruction n rs is=some (js,p)) :
    Scoped n js∧js⊆is∧js≠[]∧directionTest n rs js=false∧
      (∀ i∈js,directionTest n rs (removeCoord js i)=true)∧¬Covered n rs js (targetOf p) := by
  unfold obstruction at found
  split at found
  · rename_i tests
    have facts := Bool.and_eq_true_iff.mp tests
    have scope := (valid_pins_exact n is).mp facts.1
    have no : directionTest n rs is=false := by simpa using facts.2
    let small := minimalSet n rs is
    have fit : Scoped n small := fun i im=>scope i (minimal_subset n rs is im)
    cases h : forbiddenPattern n rs small with
    | none => simp [small,h] at found
    | some bad =>
      have eq : (small,bad)=(js,p) := by simpa [small,h] using found
      have ej : small=js := congrArg Prod.fst eq
      have ep : bad=p := congrArg Prod.snd eq
      rw [←ej,←ep]
      exact ⟨fit,minimal_subset n rs is,minimal_nonempty n rs is no,minimal_fails n rs is no,
        fun i im=>minimal_removal n rs is i im,forbidden_pattern_sound n rs _ _ fit h⟩
  · simp at found

#print axioms trim_subset
#print axioms fold_tested
#print axioms direction_dedup
#print axioms minimal_fails
#print axioms minimal_removal
#print axioms minimal_proper
#print axioms minimal_nonempty
#print axioms missing_unit_sound
#print axioms missing_unit_exists
#print axioms forbidden_pattern_sound
#print axioms forbidden_pattern_exists
#print axioms obstruction_exists
#print axioms obstruction_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

