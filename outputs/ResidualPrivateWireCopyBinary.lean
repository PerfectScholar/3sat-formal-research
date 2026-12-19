
import ResidualPrivateWireRecoveryImage
import ResidualBinaryPairScan

/-! The short-clause models of a recovered core are exactly the copy lifts of the original
short-clause models. This identifies which cross-variable aliases can survive relay recovery. -/
namespace CanonicalResidual.PrivateWireContraction.CopyFold

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)
open ChainMatching.Resource.PrivateTickets (source)
open ChainMatching.Resource.PrivateTickets.MixedOrientation.Image
  (coordinate coordinate_inj hard_source_mixed preSpread preSpread_width)
open ConflictTransversal.ClassRelaxation.SeparateRows (spread original)
open Recovery (actual_recovery checked_numbered original_live restoreCore)
open Image (projectedHard)

abbrev Copy := Nat × Nat × Nat

def short {V : Type} (f : CNF V) : CNF V := f.filter fun r => decide (r.length ≤ 2)

def links (f : CNF Nat) : CNF Copy :=
  f.distinctVars.flatMap fun v => CNF.implicationCycle (f.occurrenceCopies v)

def mark {V W : Type} (s : V → W × Bool) (l : Literal V) : Literal W :=
  ((s l.1).1, signedValue l.2 (s l.1).2)

def paint {V W : Type} (s : V → W × Bool) (f : CNF V) : CNF W :=
  f.map fun r => r.map (mark s)

def unpack {V W : Type} (s : V → W × Bool) (a : W → Bool) (x : V) : Bool :=
  signedValue (a (s x).1) (s x).2

theorem paint_eval {V W : Type} (s : V → W × Bool) (f : CNF V) (a : W → Bool) :
    (paint s f).eval a = f.eval (unpack s a) := by
  have lit (l : Literal V) : (mark s l).eval a = l.eval (unpack s a) := by
    unfold Literal.eval mark unpack
    cases l.2 <;> cases (s l.1).2 <;> cases a (s l.1).1 <;> rfl
  have row (r : Clause V) : Clause.eval a (r.map (mark s)) = r.eval (unpack s a) := by
    induction r with
    | nil => rfl
    | cons l rest ih => simp only [List.map_cons,Clause.eval_cons,ih,lit]
  induction f with
  | nil => rfl
  | cons r tail ih =>
    change CNF.eval a (r.map (mark s) :: paint s tail) = _
    rw [CNF.eval_cons,CNF.eval_cons,row,ih]

theorem short_paint {V W : Type} (s : V → W × Bool) (f : CNF V) :
    short (paint s f) = paint s (short f) := by
  simp [short,paint,List.filter_map,Function.comp_def]

theorem short_split (f : CNF Nat) :
    short f.toThreeOccurrence = short f.occurrenceClauses ++ links f := by
  change short (f.occurrenceClauses ++ links f) = _
  unfold short
  rw [List.filter_append]
  congr 1
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨v,_,on⟩ := List.mem_flatMap.mp hr
  simp [CNF.length_of_mem_implicationCycle _ on]

theorem short_payload (f : CNF Nat) :
    (short f.occurrenceClauses).relabel Prod.fst = short f := by
  have commute (g : CNF Copy) :
      short (g.relabel Prod.fst) = (short g).relabel Prod.fst := by
    simp [short,CNF.relabel,Clause.relabel,List.filter_map,Function.comp_def]
  rw [← commute,CNF.relabel_occurrenceClauses]

theorem copy_live_iff (f : CNF Nat) (x : Copy) :
    x ∈ f.toThreeOccurrence.vars ↔ x ∈ f.occurrenceClauses.vars := by
  simp only [← List.count_pos_iff,CNF.count_vars_toThreeOccurrence]
  omega

theorem copy_source_live {f : CNF Nat} {x : Copy} (h : x ∈ f.occurrenceClauses.vars) :
    x.1 ∈ f.vars := by
  rw [← CNF.map_fst_vars_occurrenceClauses]
  exact List.mem_map_of_mem h

theorem copy_exists {f : CNF Nat} {v : Nat} (h : v ∈ f.vars) :
    ∃ x ∈ f.occurrenceClauses.vars, (x : Copy).1 = v := by
  rw [← CNF.map_fst_vars_occurrenceClauses] at h
  exact List.mem_map.mp h

theorem binary_copy_model (f : CNF Nat) (τ : Copy → Bool) :
    (short f.toThreeOccurrence).eval τ = true ↔
      ∃ σ : Nat → Bool, (short f).eval σ = true ∧
        ∀ x ∈ f.occurrenceClauses.vars, σ x.1 = τ x := by
  have payload (σ : Nat → Bool) (linked : ∀ x ∈ f.occurrenceClauses.vars, σ x.1 = τ x) :
      (short f.occurrenceClauses).eval τ = (short f).eval σ := by
    calc
      _ = (short f.occurrenceClauses).eval (σ ∘ Prod.fst) := by
        apply CNF.eval_congr
        intro x hx
        obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hx
        exact (linked x (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,lit⟩)).symm
      _ = _ := by rw [← CNF.eval_relabel,short_payload]
  rw [short_split,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨model,cycles⟩
    classical
    have same {x y : Copy} (hx : x ∈ f.occurrenceClauses.vars) (hy : y ∈ f.occurrenceClauses.vars)
        (eq : x.1 = y.1) : τ x = τ y := by
      have vLive := CNF.mem_distinctVars.mpr (copy_source_live hx)
      have cycle := (CNF.eval_flatMap_eq_true_iff τ _ _).mp cycles x.1 vLive
      apply (CNF.eval_implicationCycle τ _).mp cycle
      · exact List.mem_filter.mpr ⟨hx,beq_self_eq_true _⟩
      · exact List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr eq.symm⟩
    let σ (v : Nat) := if h : ∃ x ∈ f.occurrenceClauses.vars, (x : Copy).1 = v
      then τ (Classical.choose h) else false
    have binds (x : Copy) (hx : x ∈ f.occurrenceClauses.vars) : σ x.1 = τ x := by
      have found : ∃ y ∈ f.occurrenceClauses.vars, (y : Copy).1 = x.1 := ⟨x,hx,rfl⟩
      simp only [σ,dite_eq_left found]
      exact same (Classical.choose_spec found).1 hx (Classical.choose_spec found).2
    exact ⟨σ,(payload σ binds).symm.trans model,binds⟩
  · rintro ⟨σ,model,binds⟩
    refine ⟨(payload σ binds).trans model,(CNF.eval_flatMap_eq_true_iff τ _ _).mpr fun v _ => ?_⟩
    apply (CNF.eval_implicationCycle τ _).mpr
    intro x hx y hy
    obtain ⟨hx,atX⟩ := List.mem_filter.mp hx
    obtain ⟨hy,atY⟩ := List.mem_filter.mp hy
    rw [← binds x hx,← binds y hy,beq_iff_eq.mp atX,beq_iff_eq.mp atY]

theorem cycle_binary_live {f : CNF Nat} {x : Copy} (used : x ∈ f.occurrenceClauses.vars) :
    x ∈ (short f.toThreeOccurrence).vars := by
  have on : x ∈ f.occurrenceCopies x.1 := List.mem_filter.mpr ⟨used,beq_self_eq_true _⟩
  have pos : x ∈ (CNF.implicationCycle (f.occurrenceCopies x.1)).vars := by
    rw [← List.count_pos_iff,CNF.count_vars_implicationCycle]
    have := List.count_pos_iff.mpr on
    omega
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp pos
  rw [short_split]
  exact CNF.mem_vars.mpr ⟨r,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x.1,CNF.mem_distinctVars.mpr (copy_source_live used),hr⟩),b,lit⟩

theorem paint_live {V W : Type} (s : V → W × Bool) (f : CNF V) {x : V}
    (seen : x ∈ f.vars) : (s x).1 ∈ (paint s f).vars := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp seen
  exact CNF.mem_vars.mpr ⟨r.map (mark s),List.mem_map_of_mem hr,
    signedValue b (s x).2,List.mem_map_of_mem (f := mark s) lit⟩

noncomputable def copyMark (f : CNF Nat) (x : Copy) : Nat × Bool :=
  coordinate (source f) (original (ThreeSATThree.numberCopy x))

theorem recovered_paint {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) :
    (projectedHard f).Perm (paint (copyMark f) f.toThreeOccurrence) := by
  have exactCore := actual_recovery width nonempty
  rw [checked_numbered width nonempty,
    CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.numbered_split
      width] at exactCore
  have rendering : restoreCore (coordinate (source f))
      (f.toThreeOccurrence.relabel ThreeSATThree.numberCopy) = paint (copyMark f) f.toThreeOccurrence := by
    simp only [restoreCore,CNF.relabel,Clause.relabel,List.map_map,Function.comp_def,paint]
    rfl
  rw [rendering] at exactCore
  exact exactCore

theorem copyMark_inj {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) : Set.InjOn (fun x => (copyMark f x).1) {x | x ∈ f.occurrenceClauses.vars} := by
  intro x hx y hy same
  have live {z : Copy} (hz : z ∈ f.occurrenceClauses.vars) :
      original (ThreeSATThree.numberCopy z) ∈ (source f).vars := by
    change original (ThreeSATThree.numberCopy z) ∈ (spread (preSpread f)).vars
    apply original_live (preSpread_width f)
    rw [checked_numbered width nonempty,
      CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.numbered_split
        width,CNF.vars_relabel]
    exact List.mem_map_of_mem ((copy_live_iff f z).mpr hz)
  have eq := coordinate_inj (hard_source_mixed f) (live hx) (live hy) same
  unfold original at eq
  exact ThreeSATThree.numberCopy_injective (by omega)

theorem actual_binary_models {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) (a : Nat → Bool) :
    (short (projectedHard f)).eval a = true ↔
      ∃ σ : Nat → Bool, (short f).eval σ = true ∧
        ∀ x ∈ f.occurrenceClauses.vars, σ x.1 = unpack (copyMark f) a x := by
  have eq := BinaryPairScan.eval_perm ((recovered_paint width nonempty).filter
    (fun r => decide (r.length ≤ 2))) a
  change (short (projectedHard f)).eval a = (short (paint (copyMark f) f.toThreeOccurrence)).eval a at eq
  rw [eq,short_paint,paint_eval,binary_copy_model]

theorem actual_binary_lift {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) {σ : Nat → Bool} (yes : (short f).eval σ = true) :
    ∃ a, (short (projectedHard f)).eval a = true ∧
      ∀ x ∈ f.occurrenceClauses.vars, σ x.1 = unpack (copyMark f) a x := by
  classical
  let a (n : Nat) := if h : ∃ x ∈ f.occurrenceClauses.vars, (copyMark f x).1 = n then
    signedValue (σ (Classical.choose h).1) (copyMark f (Classical.choose h)).2 else false
  have bind (x : Copy) (hx : x ∈ f.occurrenceClauses.vars) :
      σ x.1 = unpack (copyMark f) a x := by
    let h : ∃ y ∈ f.occurrenceClauses.vars, (copyMark f y).1 = (copyMark f x).1 := ⟨x,hx,rfl⟩
    have same := copyMark_inj width nonempty (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
    simp only [unpack,a,dite_eq_left h,same]
    cases (copyMark f x).2 <;> simp [signedValue]
  exact ⟨a,(actual_binary_models width nonempty a).mpr ⟨σ,yes,bind⟩,bind⟩

theorem actual_binary_existence {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) :
    (short (projectedHard f)).Satisfiable ↔ (short f).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,yes,_⟩ := (actual_binary_models width nonempty a).mp model
    exact ⟨w,yes⟩
  · rintro ⟨σ,yes⟩
    obtain ⟨a,model,_⟩ := actual_binary_lift width nonempty yes
    exact ⟨a,model⟩

theorem actual_binary_copy_live {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) {x : Copy} (live : x ∈ f.occurrenceClauses.vars) :
    (copyMark f x).1 ∈ (short (projectedHard f)).vars := by
  have eq := (recovered_paint width nonempty).filter (fun r => decide (r.length ≤ 2))
  change (short (projectedHard f)).Perm (short (paint (copyMark f) f.toThreeOccurrence)) at eq
  rw [short_paint] at eq
  exact (Recovery.vars_perm eq).mem_iff.mpr (paint_live _ _ (cycle_binary_live live))

#print axioms binary_copy_model
#print axioms actual_binary_models
#print axioms actual_binary_lift
#print axioms actual_binary_existence
#print axioms actual_binary_copy_live

end CanonicalResidual.PrivateWireContraction.CopyFold
