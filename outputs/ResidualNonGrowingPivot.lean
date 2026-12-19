import ResidualBoundedPivotNative
import ResidualFourLiteralCollapseNative
import ResidualWidthThreeProjection

namespace CanonicalResidual.NonGrowingPivot

open Cslib.Logic.PL
open BoundedPivot (Input localRows outsideRows phase output summary_length)

set_option maxHeartbeats 1150000
set_option maxRecDepth 18500

/-- Canonical signed-literal sets, without repeated clauses or tautologies. -/
def normalize (f : CNF Nat) : CNF Nat :=
  (FourLiteralCollapse.normal (GuardSupport.SourceProjection.tidy f)).dedup

theorem normalize_exact (f : CNF Nat) (a : Nat → Bool) :
    (normalize f).eval a = true ↔ f.eval a = true := by
  rw [normalize,WidthThreeProjection.dedup_eval,FourLiteralCollapse.normal_exact,
    GuardSupport.SourceProjection.tidy_eval]

theorem normalize_sat (f : CNF Nat) : (normalize f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (normalize_exact f)

theorem normalize_length (f : CNF Nat) : (normalize f).length ≤ f.length := by
  apply (List.dedup_sublist _).length_le.trans
  simpa [FourLiteralCollapse.normal,GuardSupport.SourceProjection.tidy,HornPair.clean] using
    (List.length_filter_le (l := f) (fun r => !SignedPropagationSubstitution.tautology r))

theorem normalize_row_nodup (f : CNF Nat) {r : Clause Nat} (used : r ∈ normalize f) : r.Nodup := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact (List.nodup_dedup _).filter _

theorem normalize_subset_literals (f : CNF Nat) : (normalize f).flatten ⊆ f.flatten := by
  intro l used
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  have fromS := (ThreeLiteralClosure.in_ordered.mp hl).2
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  exact List.mem_flatten.mpr ⟨t,(List.mem_filter.mp ht).1,List.mem_dedup.mp fromS⟩

/-- Decide whether to expand a pivot using only the two cofactor row counts.
Equality is allowed, since a successful step removes a variable. -/
def allowed (p : Input) : Bool :=
  decide ((phase p false).length * (phase p true).length ≤ (localRows p).length)

theorem allowed_iff (p : Input) :
    allowed p = true ↔ (phase p false).length * (phase p true).length ≤ (localRows p).length := by
  simp [allowed]

theorem output_length (p : Input) (pass : allowed p = true) : (output p).length ≤ p.1.length := by
  have split : p.1.length = (localRows p).length + (outsideRows p).length := by
    simpa [BoundedPivot.localRows,BoundedPivot.outsideRows,PairProjection.localRows,
      PairProjection.outsideRows,BoundedPivot.endpoints,List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (PairProjection.touches (p.2,p.2)) (l := p.1)
  have paid := (allowed_iff p).mp pass
  simp only [output,List.length_append,summary_length]
  omega

def pick (f : CNF Nat) : Option Nat := f.distinctVars.find? fun v => allowed (f,v)

def step (f : CNF Nat) : CNF Nat :=
  (pick f).elim f (fun v => normalize (output (f,v)))

theorem pick_exact (f : CNF Nat) :
    pick f = none ↔ ∀ v ∈ f.distinctVars, allowed (f,v) = false := by
  unfold pick
  rw [List.find?_eq_none]
  simp only [Bool.eq_false_iff]


theorem step_fixed_of_none {f : CNF Nat} (fixed : pick f = none) : step f = f := by
  simp [step,fixed]

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases selected : pick f with
  | none => rw [step_fixed_of_none selected]
  | some v => simpa only [step,selected,Option.elim_some] using
      (normalize_sat (output (f,v))).trans (BoundedPivot.output_sat (f,v))

theorem step_length (f : CNF Nat) : (step f).length ≤ f.length := by
  cases selected : pick f with
  | none => simp [step,selected]
  | some v =>
    rw [step,selected,Option.elim_some]
    have check := List.find?_some (p := fun w => allowed (f,w)) selected
    exact (normalize_length _).trans (output_length _ check)

theorem step_literals (f : CNF Nat) : (step f).flatten ⊆ f.flatten := by
  cases selected : pick f with
  | none => simp [step,selected]
  | some v =>
    rw [step,selected,Option.elim_some]
    intro l hl
    exact BoundedPivot.output_literals (p := (f,v)) (normalize_subset_literals _ hl)

private theorem name_subset_of_literals {f g : CNF Nat} (h : g.flatten ⊆ f.flatten) :
    g.distinctVars ⊆ f.distinctVars := by
  intro v used
  obtain ⟨r,hr,b,inside⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  obtain ⟨s,hs,seen⟩ := List.mem_flatten.mp (h (List.mem_flatten.mpr ⟨r,hr,inside⟩))
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,b,seen⟩)

theorem step_removes {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    v ∉ (step f).distinctVars := by
  rw [step,h,Option.elim_some]
  intro used
  exact BoundedPivot.output_notMem (f,v)
    (CNF.mem_distinctVars.mp (name_subset_of_literals (normalize_subset_literals _) used))

theorem step_decreases_names {f : CNF Nat} {v : Nat} (h : pick f = some v) :
    (step f).distinctVars.length < f.distinctVars.length := by
  have newNames := name_subset_of_literals (step_literals f)
  have before : v ∈ f.distinctVars := List.mem_of_find?_eq_some h
  have smaller : (step f).distinctVars.toFinset ⊂ f.distinctVars.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w used => List.mem_toFinset.mpr
      (newNames (List.mem_toFinset.mp used)),?_⟩
    intro eq
    exact step_removes h (List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr before))
  have lt := Finset.card_lt_card smaller
  rwa [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at lt

theorem step_row_nodup {f : CNF Nat} (clean : ∀ r ∈ f,r.Nodup) :
    ∀ r ∈ step f,r.Nodup := by
  cases selected : pick f with
  | none => simpa [step,selected] using clean
  | some v => simpa [step,selected] using (fun r (h : r ∈ normalize (output (f,v))) => normalize_row_nodup _ h)

theorem iterate_sat (f : CNF Nat) (n : Nat) : ((step^[n]) f).Satisfiable ↔ f.Satisfiable := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih

theorem iterate_fixed {f : CNF Nat} {n : Nat} (enough : f.distinctVars.length ≤ n) :
    pick ((step^[n]) f) = none := by
  induction n generalizing f with
  | zero =>
    change pick f = none
    cases next : pick f with
    | none => rfl
    | some v =>
      have present : v ∈ f.distinctVars := List.mem_of_find?_eq_some next
      have live := List.length_pos_of_mem present
      omega
  | succ n ih =>
    cases next : pick f with
    | none =>
      rw [Function.iterate_fixed (step_fixed_of_none next)]
      exact next
    | some v =>
      rw [Function.iterate_succ_apply]
      have fewer := step_decreases_names next
      exact ih (by omega)

def close (f : CNF Nat) : CNF Nat := (step^[f.distinctVars.length]) f

def prepare (f : CNF Nat) : CNF Nat := close (normalize f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (iterate_sat _ _).trans (normalize_sat f)

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none := iterate_fixed le_rfl

theorem prepare_eq_if_fixed {f : CNF Nat} (h : pick (normalize f) = none) :
    prepare f = normalize f :=
  Function.iterate_fixed (step_fixed_of_none h) _

/-- Arithmetic form of the pre-expansion row budget on disjoint polarities. -/
theorem product_le_sum_iff (p q : Nat) :
    p*q ≤ p+q ↔ p ≤ 1 ∨ q ≤ 1 ∨ (p = 2 ∧ q = 2) := by
  constructor
  · intro cost
    by_cases hp : p ≤ 1
    · exact .inl hp
    by_cases hq : q ≤ 1
    · exact .inr (.inl hq)
    have twoP : 2 ≤ p := by omega
    have twoQ : 2 ≤ q := by omega
    have upperP : p ≤ 2 := by
      have inequality := Nat.mul_le_mul_left (p-1) (show 1 ≤ q-1 by omega)
      have left : p-1+1 = p := by omega
      have right : q-1+1 = q := by omega
      have expand : (p-1)*(q-1) + p + q = p*q+1 := by
        conv_rhs => rw [← left,← right]
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega
      omega
    have upperQ : q ≤ 2 := by
      have inequality := Nat.mul_le_mul_right (q-1) (show 1 ≤ p-1 by omega)
      have left : p-1+1 = p := by omega
      have right : q-1+1 = q := by omega
      have expand : (p-1)*(q-1) + p + q = p*q+1 := by
        conv_rhs => rw [← left,← right]
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega
      omega
    exact .inr (.inr ⟨by omega,by omega⟩)
  · rintro (one | one | ⟨rfl,rfl⟩)
    · exact (Nat.mul_le_mul_right q one).trans (by omega)
    · exact (Nat.mul_le_mul_left p one).trans (by omega)
    · decide

end CanonicalResidual.NonGrowingPivot
