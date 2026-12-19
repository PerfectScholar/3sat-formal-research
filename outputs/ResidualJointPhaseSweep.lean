import ResidualJointPhaseHullPivot
import ResidualMixedPivotNative

/-! Saturate the single pivots and the strengthened pair pivots with the same storage bound. -/
namespace CanonicalResidual.JointPhaseSelection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Ends := Nat × Nat

def testPair (p : PairProjection.Input) : Bool := (p.2.1 != p.2.2) && JointPhaseHullPivot.eligible p

def pickPair (f : CNF Nat) : Option Ends :=
  (TwoTerminal.endpointPairs f.distinctVars).find? fun ends => testPair (f,ends)

def usePair (f : CNF Nat) : CNF Nat := (pickPair f).elim f (fun ends => JointPhaseHullPivot.output (f,ends))

def step (f : CNF Nat) : CNF Nat :=
  if (WidthFreePivot.pick f).isSome then WidthFreePivot.reduce f else usePair f

def fixed (f : CNF Nat) : Prop := WidthFreePivot.pick f = none ∧ pickPair f = none

private theorem picked {f : CNF Nat} {b : Ends} (h : pickPair f = some b) :
    b.1 ∈ f.vars ∧ b.2 ∈ f.vars ∧ b.1 ≠ b.2 ∧ JointPhaseHullPivot.eligible (f,b) = true := by
  have tested := List.find?_some (p := fun b => testPair (f,b)) h
  have covered := List.mem_of_find?_eq_some h
  obtain ⟨x,y⟩ := b
  have names : x ∈ f.vars ∧ y ∈ f.vars := by
    simpa [TwoTerminal.endpointPairs,List.mem_flatMap,CNF.mem_distinctVars] using covered
  have good : x ≠ y ∧ JointPhaseHullPivot.eligible (f,(x,y)) = true := by
    simpa [testPair,Bool.and_eq_true] using tested
  exact ⟨names.1,names.2,good.1,good.2⟩

private theorem pair_names {p : PairProjection.Input} {v : Nat} (seen : v ∈ (JointPhaseHullPivot.output p).vars) :
    v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨r,hr,b,entry⟩ := CNF.mem_vars.mp seen
  obtain ⟨source,left,right⟩ := JointPhaseHullPivot.output_literals p (List.mem_flatten.mpr ⟨r,hr,entry⟩)
  obtain ⟨s,hs,yes⟩ := List.mem_flatten.mp source
  exact ⟨CNF.mem_vars.mpr ⟨s,hs,b,yes⟩,left,right⟩

theorem step_stops {f : CNF Nat} (h : fixed f) : step f = f := by
  simp [step,usePair,h.1,h.2]

theorem step_decreases {f : CNF Nat} (h : ¬ fixed f) :
    (step f).vars.toFinset.card < f.vars.toFinset.card := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_name_count hs
  | none =>
    cases hp : pickPair f with
    | none => exact (h ⟨hs,hp⟩).elim
    | some b =>
      have exactStep : step f = JointPhaseHullPivot.output (f,b) := by simp [step,hs,usePair,hp]
      rw [exactStep]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => List.mem_toFinset.mpr ?_,?_⟩
      · exact (pair_names (p := (f,b)) (List.mem_toFinset.mp hv)).1
      · intro same
        have occurs : b.1 ∈ f.vars.toFinset := List.mem_toFinset.mpr (picked hp).1
        have persists : b.1 ∈ (JointPhaseHullPivot.output (f,b)).vars.toFinset := same.symm ▸ occurs
        exact (pair_names (p := (f,b)) (List.mem_toFinset.mp persists)).2.1 rfl

private theorem step_invariant (f : CNF Nat) :
    (step f).length ≤ f.length ∧ ((step f).vars ⊆ f.vars) ∧
      ∀ initial : CNF Nat, (∀ r ∈ f, r.Subperm initial.flatten) → ∀ r ∈ step f, r.Subperm initial.flatten := by
  cases hs : WidthFreePivot.pick f with
  | some v =>
    have chosen : step f = WidthFreePivot.reduce f := by simp [step,hs]
    rw [chosen]
    exact ⟨WidthFreePivot.reduce_rows f,WidthFreePivot.reduce_vars f,fun _ hist => WidthFreePivot.reduce_row_subperm hist⟩
  | none =>
    cases hp : pickPair f with
    | none => rw [step_stops ⟨hs,hp⟩]; exact ⟨le_rfl,fun _ hv => hv,fun _ rows => rows⟩
    | some b =>
      have chosen : step f = JointPhaseHullPivot.output (f,b) := by simp [step,hs,usePair,hp]
      rw [chosen]
      exact ⟨JointPhaseHullPivot.output_rows (p := (f,b)) (picked hp).2.2.2,
        fun _ hv => (pair_names (p := (f,b)) hv).1,
        fun _ hist => JointPhaseHullPivot.output_row_subperm (p := (f,b)) hist⟩

theorem step_rows (f : CNF Nat) : (step f).length ≤ f.length :=
  (step_invariant f).1

theorem step_row_subperm {seed f : CNF Nat} (ancestry : ∀ r ∈ f, r.Subperm seed.flatten) :
    ∀ r ∈ step f, r.Subperm seed.flatten :=
  (step_invariant f).2.2 seed ancestry

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (step f).vars, b v = a v) ∧ f.eval b = true := by
  cases hs : WidthFreePivot.pick f with
  | some v => simpa [step,hs] using WidthFreePivot.reduce_exact f a
  | none =>
    cases hp : pickPair f with
    | none =>
      rw [step_stops ⟨hs,hp⟩]
      exact ⟨fun m => ⟨a,fun _ _ => rfl,m⟩,fun ⟨_,same,m⟩ => (CNF.eval_congr same).symm.trans m⟩
    | some b =>
      have chosen : step f = JointPhaseHullPivot.output (f,b) := by simp [step,hs,usePair,hp]
      rw [chosen]
      constructor
      · intro m
        obtain ⟨w,agrees,ok⟩ := (JointPhaseHullPivot.output_exact (f,b) a).mp m
        exact ⟨w,fun v hv => agrees v (pair_names (p := (f,b)) hv).2.1 (pair_names (p := (f,b)) hv).2.2,ok⟩
      · rintro ⟨w,agrees,ok⟩
        have wmodel := (JointPhaseHullPivot.output_exact (f,b) w).mpr ⟨w,fun _ _ _ => rfl,ok⟩
        exact (CNF.eval_congr agrees).symm.trans wmodel

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

private theorem iterate_fixed (n : Nat) (f : CNF Nat) (bound : f.vars.toFinset.card ≤ n) : fixed (step^[n] f) := by
  induction n generalizing f with
  | zero =>
    change fixed f
    by_contra h
    have := step_decreases h
    omega
  | succ n ih =>
    by_cases h : fixed f
    · rw [Function.iterate_fixed (step_stops h) (n+1)]
      exact h
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := step_decreases h; omega)

theorem prepare_fixed (f : CNF Nat) : fixed (prepare f) :=
  iterate_fixed _ _ (CNF.length_distinctVars f).ge

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∈ (prepare f).vars, b v = a v) ∧ f.eval b = true := by
  unfold prepare
  generalize f.distinctVars.length = n
  induction n generalizing a with
  | zero => exact ⟨fun m => ⟨a,fun _ _ => rfl,m⟩,fun ⟨_,same,m⟩ => (CNF.eval_congr same).symm.trans m⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := step^[n] f
    constructor
    · intro m
      obtain ⟨y,ya,hy⟩ := (step_exact g a).mp m
      obtain ⟨w,wy,hw⟩ := (ih y).mp hy
      exact ⟨w,fun v hv => (wy v ((step_invariant g).2.1 hv)).trans (ya v hv),hw⟩
    · rintro ⟨w,same,model⟩
      exact (step_exact g a).mpr ⟨w,same,(ih w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

private abbrev encEnds := encPair encNat encNat
private abbrev encInput := PairProjection.encInput
private abbrev encRow := BatchBinary.encRow

private theorem pickPair_poly : ComputableInPolyTime pickPair encCNF (encOption encEnds) := by
  let ends := snd encCNF encEnds
  have test : ComputableInPolyTime testPair encInput encBool :=
    bool_and' (bool_not.comp (beq ends.fst' ends.snd')) JointPhaseHullPivot.eligible_poly
  exact findWithInput (test := fun f p => testPair (f,p))
    (TwoTerminal.endpointPairs_poly.comp (CNF.computableInPolyTime_distinctVars encNat)) test

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have joint : ComputableInPolyTime usePair encCNF encCNF :=
    optionElimWithInput (body := fun f p => JointPhaseHullPivot.output (f,p)) pickPair_poly id'
      JointPhaseHullPivot.output_poly
  exact (optionIsSome WidthFreePivot.pick_poly).ite WidthFreePivot.reduce_poly joint

theorem iterate_encoding (f : CNF Nat) (n : Nat) :
    (encCNF (step^[n] f)).length ≤ f.length * (encCNF f).length := by
  have trace : let g := step^[n] f; g.length ≤ f.length ∧ ∀ r ∈ g, r.Subperm f.flatten := by
    induction n with
    | zero => exact ⟨le_rfl,fun _ hr => (WidthFreePivot.row_in_flatten hr).subperm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have law := step_invariant (step^[n] f)
      exact ⟨law.1.trans ih.1,law.2.2 f ih.2⟩
  exact WidthFreePivot.encoding_bound trace.1 trace.2

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have rounds := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact iterate rounds id' step_poly (PolyBounded.self.mul PolyBounded.self)
    (fun f n _ => (iterate_encoding f n).trans (Nat.mul_le_mul_right (encCNF f).length
      (length_le_length_encList encRow f)))

end CanonicalResidual.JointPhaseSelection

#print axioms CanonicalResidual.JointPhaseSelection.prepare_fixed
#print axioms CanonicalResidual.JointPhaseSelection.prepare_exact
#print axioms CanonicalResidual.JointPhaseSelection.iterate_encoding
#print axioms CanonicalResidual.JointPhaseSelection.prepare_poly
