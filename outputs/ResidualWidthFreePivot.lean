import ResidualBoundedPivotRelation
import ResidualSinglePairPivot

/-! Keep exact projections whose clause count does not increase. -/
namespace CanonicalResidual.WidthFreePivot

open Cslib.Logic.PL
open BoundedPivot (Input localRows outsideRows phase summary output)

def eligible (p : Input) : Bool :=
  decide ((phase p false).length * (phase p true).length ≤ (localRows p).length)

theorem output_rows {p : Input} (ok : eligible p = true) : (output p).length ≤ p.1.length := by
  have count := (List.filter_append_perm (PairProjection.touches (p.2,p.2)) p.1).length_eq
  change ((localRows p) ++ outsideRows p).length = p.1.length at count
  rw [List.length_append] at count
  rw [output,List.length_append,BoundedPivot.summary_length]
  have less : (phase p false).length * (phase p true).length ≤ (localRows p).length :=
    of_decide_eq_true ok
  omega

theorem output_vars (p : Input) : (output p).vars ⊆ p.1.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp (BoundedPivot.output_literals (p := p)
    (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  exact CNF.mem_vars.mpr ⟨s,hs,b,hit⟩

theorem output_row_subperm {initial : CNF Nat} {p : Input}
    (rows : ∀ r ∈ p.1, r.Subperm initial.flatten) {r : Clause Nat} (hr : r ∈ output p) :
    r.Subperm initial.flatten := by
  rcases List.mem_append.mp hr with keep | new
  · exact rows r (List.mem_filter.mp keep).1
  · have unique : r.Nodup := by
      obtain ⟨raw,_,rfl⟩ := List.mem_map.mp new
      exact List.nodup_dedup raw
    apply unique.subperm
    intro l hl
    obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp (BoundedPivot.output_literals (p := p)
      (List.mem_flatten.mpr ⟨r,hr,hl⟩))
    exact (rows s hs).subset hit

def pick (f : CNF Nat) : Option Nat := f.vars.find? fun v => eligible (f,v)

def reduce (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => output (f,v))

theorem reduce_rows (f : CNF Nat) : (reduce f).length ≤ f.length := by
  cases h : pick f with
  | none => simp [reduce,h]
  | some v =>
    have ok := List.find?_some (p := fun u => eligible (f,u)) h
    simpa [reduce,h] using output_rows (p := (f,v)) ok

theorem reduce_vars (f : CNF Nat) : (reduce f).vars ⊆ f.vars := by
  cases h : pick f with
  | none => simp [reduce,h]
  | some v => simpa [reduce,h] using output_vars (f,v)

theorem reduce_row_subperm {initial f : CNF Nat} (rows : ∀ r ∈ f, r.Subperm initial.flatten) :
    ∀ r ∈ reduce f, r.Subperm initial.flatten := by
  cases h : pick f with
  | none => simpa [reduce,h] using rows
  | some v => simpa [reduce,h] using fun _ hr => output_row_subperm (p := (f,v)) rows hr

theorem reduce_exact (f : CNF Nat) (a : Nat → Bool) :
    (reduce f).eval a = true ↔ ∃ w : Nat → Bool, (∀ v ∈ (reduce f).vars, w v = a v) ∧ f.eval w = true := by
  cases h : pick f with
  | none =>
    simp only [reduce,h,Option.elim_none]
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  | some v =>
    simp only [reduce,h,Option.elim_some]
    constructor
    · intro model
      obtain ⟨b,hb⟩ := (BoundedPivot.output_exact (f,v) a).mp model
      refine ⟨Function.update a v b,?_,hb⟩
      intro u hu
      have off : u ≠ v := fun eq => BoundedPivot.output_pivot_absent (f,v) (eq ▸ hu)
      exact Function.update_of_ne off _ _
    · rintro ⟨w,agree,model⟩
      have atModel := (BoundedPivot.output_exact (f,v) w).mpr
        ⟨w v,by simpa only [Function.update_eq_self] using model⟩
      exact (CNF.eval_congr agree).symm.trans atModel

theorem reduce_name_count {f : CNF Nat} {v : Nat} (found : pick f = some v) :
    (reduce f).vars.toFinset.card < f.vars.toFinset.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun _ h => List.mem_toFinset.mpr (reduce_vars f (List.mem_toFinset.mp h)),?_⟩
  intro eq
  have present := List.mem_toFinset.mpr (List.mem_of_find?_eq_some found)
  have missing := BoundedPivot.output_pivot_absent (f,v)
  have persists : v ∈ (reduce f).vars.toFinset := eq.symm ▸ present
  exact missing (by simpa [reduce,found] using List.mem_toFinset.mp persists)

def prepare (f : CNF Nat) : CNF Nat := reduce^[f.vars.length] f

private theorem iterate_fixed (n : Nat) (f : CNF Nat) (enough : f.vars.toFinset.card ≤ n) :
    pick (reduce^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    change pick f = none
    cases h : pick f with
    | none => rfl
    | some v => have := reduce_name_count h; omega
  | succ n ih =>
    cases h : pick f with
    | none =>
      have fixed : reduce f = f := by simp [reduce,h]
      exact (congrArg pick (Function.iterate_fixed fixed (n+1))).trans h
    | some v =>
      rw [Function.iterate_succ_apply]
      have := reduce_name_count h
      exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none :=
  iterate_fixed _ f (List.toFinset_card_le _)

theorem prepare_vars (f : CNF Nat) : (prepare f).vars ⊆ f.vars := by
  unfold prepare
  generalize f.vars.length = n
  induction n with
  | zero => exact fun _ hv => hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hv => ih (reduce_vars _ hv)

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) :
    (prepare f).eval a = true ↔ ∃ w : Nat → Bool, (∀ v ∈ (prepare f).vars, w v = a v) ∧ f.eval w = true := by
  unfold prepare
  generalize f.vars.length = n
  induction n generalizing a with
  | zero =>
    exact ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,fun ⟨_,agree,model⟩ => (CNF.eval_congr agree).symm.trans model⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := reduce^[n] f
    constructor
    · intro model
      obtain ⟨y,ya,hy⟩ := (reduce_exact g a).mp model
      obtain ⟨w,wy,hw⟩ := (ih y).mp hy
      exact ⟨w,fun v hv => (wy v (reduce_vars g hv)).trans (ya v hv),hw⟩
    · rintro ⟨w,agree,model⟩
      have good : g.eval w = true := (ih w).mpr ⟨w,fun _ _ => rfl,model⟩
      exact (reduce_exact g a).mpr ⟨w,agree,good⟩

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,good⟩ := (prepare_exact f a).mp model
    exact ⟨w,good⟩
  · rintro ⟨w,good⟩
    exact ⟨w,(prepare_exact f w).mpr ⟨w,fun _ _ => rfl,good⟩⟩

def staged (f : CNF Nat) : CNF Nat := prepare (SinglePairPivot.prepare f)

theorem staged_sparse_absent (f : CNF Nat) (v : Nat)
    (small : ∀ b, SinglePairPivot.rowCount f (v,b) ≤ 1) : v ∉ (staged f).vars :=
  fun h => SinglePairPivot.prepare_removes f v small (prepare_vars _ h)

theorem staged_sat (f : CNF Nat) : (staged f).Satisfiable ↔ f.Satisfiable :=
  (prepare_sat _).trans (SinglePairPivot.prepare_sat f)

end CanonicalResidual.WidthFreePivot

#print axioms CanonicalResidual.WidthFreePivot.reduce_name_count
#print axioms CanonicalResidual.WidthFreePivot.prepare_fixed
#print axioms CanonicalResidual.WidthFreePivot.prepare_exact
#print axioms CanonicalResidual.WidthFreePivot.staged_sparse_absent
