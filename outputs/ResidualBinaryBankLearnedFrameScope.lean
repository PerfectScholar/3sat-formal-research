import ResidualBinaryBankLearnedFrame

namespace CanonicalResidual.BinaryBankHull.LearnedFrame

open Cslib.Logic.PL
open PairProjection (Input localRows outsideRows touches phase)

set_option maxHeartbeats 770000
set_option maxRecDepth 10000

private theorem restrict_scope (f : CNF Nat) (x : Nat) (b : Bool)
    {v : Nat} (used : v ∈ (f.restrict x b).vars) : v ∈ f.vars ∧ v ≠ x := by
  obtain ⟨r,hr,c,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨old,here,_,read⟩ := CNF.mem_restrict.mp hr
  have inside := (List.mem_filter.mp (read.symm ▸ lit)).1
  exact ⟨CNF.mem_vars.mpr ⟨old,here,c,inside⟩,fun eq => CNF.notMem_vars_restrict f x b (eq ▸ used)⟩

private theorem phase_scope {p : Input} (x y : Bool) {v : Nat} (used : v ∈ (phase p x y).vars) :
    v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  change v ∈ (((localRows p).restrict p.2.1 x).restrict p.2.2 y).vars at used
  obtain ⟨middle,right⟩ := restrict_scope _ _ _ used
  obtain ⟨before,left⟩ := restrict_scope _ _ _ middle
  obtain ⟨c,hc,s,lit⟩ := CNF.mem_vars.mp before
  exact ⟨CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp hc).1,s,lit⟩,left,right⟩

private theorem exterior_scope {p : Input} {v : Nat} (used : v ∈ (outsideRows p).vars) :
    v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨before,test⟩ := List.mem_filter.mp hr
  refine ⟨CNF.mem_vars.mpr ⟨r,before,b,lit⟩,?_⟩
  have clear : touches p.2 r ≠ true := by
    intro found
    simp [found] at test
  constructor
  · intro eq
    exact clear (List.any_eq_true.mpr ⟨(v,b),lit,by simp [eq]⟩)
  · intro eq
    exact clear (List.any_eq_true.mpr ⟨(v,b),lit,by simp [eq]⟩)

theorem bank_scope {p : Input} {f : CNF Nat} (hf : f ∈ banks p)
    {v : Nat} (used : v ∈ f.vars) : v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with context | choice
  · exact exterior_scope (Outside.frame_vars p (CNF.mem_vars.mpr ⟨r,context,b,lit⟩))
  · have active : v ∈ g.vars := CNF.mem_vars.mpr ⟨r,choice,b,lit⟩
    simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact phase_scope _ _ active

private theorem summary_scope {p : Input} {g : CNF Nat} (found : summary (banks p) = some g)
    {v : Nat} (used : v ∈ g.vars) : v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  unfold summary at found
  split at found
  · cases found
    obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp used
    have contains := (mem_catalogue.mp (List.mem_filter.mp ((compact_sublist _).subset hc)).1).2 (v,b) lit
    obtain ⟨row,hr,s,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp contains)
    obtain ⟨f,hf,here⟩ := List.mem_flatten.mp hr
    exact bank_scope hf (CNF.mem_vars.mpr ⟨row,here,s,hl⟩)
  · contradiction

theorem narrowPass_scope {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    {v : Nat} (used : v ∈ out.vars) : v ∈ p.1.vars ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with summaryRow | outside
  · exact summary_scope hg (CNF.mem_vars.mpr ⟨c,summaryRow,b,lit⟩)
  · exact exterior_scope (CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp outside).1,b,lit⟩)

theorem narrowPass_drops {p : Input} {out : CNF Nat} (hit : narrowPass p = some out)
    (live : p.2.1 ∈ p.1.vars) : out.numVars < p.1.numVars := by
  have sub : out.vars.toFinset ⊆ p.1.vars.toFinset :=
    fun v hv => List.mem_toFinset.mpr (narrowPass_scope hit (List.mem_toFinset.mp hv)).1
  have different : out.vars.toFinset ≠ p.1.vars.toFinset := by
    intro same
    have kept : p.2.1 ∈ out.vars.toFinset := same.symm ▸ List.mem_toFinset.mpr live
    exact (narrowPass_scope hit (List.mem_toFinset.mp kept)).2.1 rfl
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,different⟩)

end CanonicalResidual.BinaryBankHull.LearnedFrame
