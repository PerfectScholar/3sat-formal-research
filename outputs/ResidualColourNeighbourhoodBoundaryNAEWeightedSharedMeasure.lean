import ResidualColourNeighbourhoodBoundaryNAEWeightedThresholdRelation

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SharedMeasure

open Cslib.Logic.PL Cslib.Complexity
open Closure (names_iff)
open Opposed (positions positions_cons positions_append)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient
  (canonical_source flip)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def mass (f : WeightedFormula) : Int := (f.map Prod.snd).sum

theorem mass_cons (r : WeightedRow) (f : WeightedFormula) : mass (r::f)=r.2+mass f := rfl

theorem mass_append (f g : WeightedFormula) : mass (f++g)=mass f+mass g := by
  simp [mass]

theorem mass_perm {f g : WeightedFormula} (h : f.Perm g) : mass f=mass g :=
  (h.map Prod.snd).sum_eq

theorem mass_nonneg (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : 0≤mass f := by
  apply List.sum_nonneg
  intro w wm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp wm
  exact nn r rm

theorem row_le_mass (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) (r : WeightedRow) (rm : r∈f) :
    r.2≤mass f := by
  exact List.single_le_sum (fun w wm=>by
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp wm
    exact nn q qm) r.2 (List.mem_map_of_mem rm)

theorem mass_sublist {f g : WeightedFormula} (sub : f.Sublist g) (nn : ∀ r∈g,0≤r.2) :
    mass f≤mass g := by
  induction sub with
  | slnil => exact le_rfl
  | cons r sub ih =>
    rw [mass_cons]
    have low := nn r List.mem_cons_self
    have bound := ih (fun q qm=>nn q (List.mem_cons_of_mem _ qm))
    omega
  | cons_cons r sub ih =>
    rw [mass_cons,mass_cons]
    exact Int.add_le_add_left (ih (fun q qm=>nn q (List.mem_cons_of_mem _ qm))) _

private theorem partition_mass (rows : WeightedFormula) (p : WeightedRow→Bool) :
    mass (rows.filter p)+mass (rows.filter fun x=> !p x)=mass rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases hit : p r <;> simp only [List.filter_cons,hit,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,mass_cons] <;> omega

private theorem grouped_mass (keys : List Row) (rows : WeightedFormula)
    (unique : keys.Nodup) (covers : ∀ r∈rows,r.1∈keys) :
    mass (keys.map (Sharing.gather rows))=mass rows := by
  induction keys generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons r tail => exact False.elim (List.not_mem_nil (covers r (by simp)))
  | cons key tail ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp unique
    let rest := rows.filter (fun r=> !(r.1==key))
    have keep : ∀ r∈rest,r.1∈tail := by
      intro r hr
      obtain ⟨seen,away⟩ := List.mem_filter.mp hr
      have ne : r.1≠key := by simpa using away
      exact (List.mem_cons.mp (covers r seen)).resolve_left ne
    have remove (k : Row) (hk : k∈tail) : Sharing.byKey rows k=Sharing.byKey rest k := by
      have apart : k≠key := fun eq=>fresh (eq ▸ hk)
      unfold Sharing.byKey rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases h : r.1=k
      · simp [h,apart]
      · simp [h]
    have same : tail.map (Sharing.gather rows)=tail.map (Sharing.gather rest) := by
      apply List.map_congr_left
      intro k hk
      simp only [Sharing.gather,remove k hk]
    rw [List.map_cons,mass_cons,same,ih rest nodup keep]
    exact partition_mass rows (fun r=>r.1==key)

theorem merge_mass (f : WeightedFormula) : mass (Sharing.merge f)=mass f :=
  grouped_mass _ _ (List.nodup_dedup _) (fun _ rm=>List.mem_dedup.mpr (List.mem_map_of_mem rm))

theorem canonical_mass (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : mass (canonical f)≤mass f := by
  induction f with
  | nil => exact le_rfl
  | cons r rs ih =>
    have h : mass (canonicalRow r)≤r.2 := by
      unfold canonicalRow cleanWeighted clean
      split
      · simpa [mass] using nn r List.mem_cons_self
      · change (zeroize (r.1.dedup,r.2)).2+0≤r.2
        unfold zeroize
        split <;> simp
    have tail := ih (fun q qm=>nn q (List.mem_cons_of_mem _ qm))
    change mass (canonicalRow r++canonical rs)≤mass (r::rs)
    rw [mass_append,mass_cons]
    omega

theorem prepare_mass (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : mass (prepare f)≤mass f :=
  (mass_sublist List.filter_sublist (fun q qm=>(canonical_good f nn q qm).2.2)).trans
    (canonical_mass f nn)

theorem aligned_mass (f : WeightedFormula) : mass (f.map Sharing.aligned)=mass f := by
  simp [mass,List.map_map,Function.comp_def,Sharing.aligned]

theorem aligned_positions (f : WeightedFormula) : positions (f.map Sharing.aligned)=positions f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,positions_cons,positions_cons,ih]
    have len : (Sharing.aligned r).1.length=r.1.length := by
      rcases canonical_source r.1 with h | h
      · exact h.length_eq
      · exact h.length_eq.trans (List.length_map ..)
    rw [len]

theorem merge_positions (f : WeightedFormula) : positions (Sharing.merge f)≤positions f := by
  unfold positions names CNF.vars Sharing.merge
  rw [List.map_map]
  change (((f.map Prod.fst).dedup.map id).flatten.map Prod.fst).length≤_
  simp only [List.map_id,List.length_map]
  exact ((List.dedup_sublist (f.map Prod.fst)).flatten).length_le

theorem compact_positions (f : WeightedFormula) : positions (Sharing.compact f)≤positions f := by
  have sub : (Sharing.compact f).Sublist (Sharing.merge ((canonical f).map Sharing.aligned)) := List.filter_sublist
  have le : positions (Sharing.compact f)≤positions (Sharing.merge ((canonical f).map Sharing.aligned)) := by
    unfold positions names CNF.vars
    simp only [List.length_map]
    exact ((sub.map Prod.fst).flatten).length_le
  exact le.trans ((merge_positions _).trans ((aligned_positions _).le.trans (Opposed.canonical_positions f)))

theorem compact_names (f : WeightedFormula) (x : Nat) (h : x∈names (Sharing.compact f)) :
    x∈names f := by
  obtain ⟨q,qm,hit⟩ := (names_iff _ _).mp h
  have qm' := (List.mem_filter.mp qm).1
  obtain ⟨key,km,rfl⟩ := List.mem_map.mp qm'
  have keyMem := List.mem_dedup.mp km
  obtain ⟨row,rowm,roweq⟩ := List.mem_map.mp keyMem
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp rowm
  change (Sharing.aligned r).1=key at roweq
  change carries x key=true at hit
  rw [←roweq,Sharing.aligned_carries] at hit
  obtain ⟨orig,om,src⟩ := List.mem_flatMap.mp rm
  exact (names_iff _ _).mpr ⟨orig,om,canonical_row_names src hit⟩

theorem compact_mass (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) :
    mass (Sharing.compact f)≤mass f := by
  have sub : (Sharing.compact f).Sublist (Sharing.merge ((canonical f).map Sharing.aligned)) := List.filter_sublist
  have n : ∀ r∈(canonical f).map Sharing.aligned,0≤r.2 := by
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    exact (canonical_good f nn q qm).2.2
  have le := mass_sublist sub (Sharing.merge_nonnegative _ n)
  rw [merge_mass,aligned_mass] at le
  exact le.trans (canonical_mass f nn)

theorem replacement_mass (v : Nat) (l : Lit) (f : WeightedFormula) :
    mass (Dominant.replace v l f)=mass f := by
  simp [mass,Dominant.replace,List.map_map,Function.comp_def]

theorem dominant_mass (f out : WeightedFormula) (v : Nat) (g : Good f)
    (hit : Dominant.rawAt f v=some out) : mass out≤mass f := by
  obtain ⟨r,rm,_,_,_,rfl⟩ := Dominant.raw_data f out v hit
  rw [replacement_mass]
  exact mass_sublist List.erase_sublist (fun q qm=>(g q qm).2.2)

theorem opposed_mass (f out : WeightedFormula) (v : Nat) (g : Good f)
    (hit : Opposed.rawAt f v=some out) : mass out≤mass f := by
  obtain ⟨r,rm,s,sm,_,_,_,rfl⟩ := Opposed.raw_data f out v hit
  have pair : (r::s::(f.erase r).erase s).Perm f :=
    (List.Perm.cons r (List.perm_cons_erase sm).symm).trans (List.perm_cons_erase rm).symm
  have input := mass_perm pair
  rw [mass_cons,mass_cons] at input
  have nr := (g r rm).2.2
  have ns := (g s (List.erase_subset sm)).2.2
  rw [mass_append,←input]
  have localBound : mass (Opposed.transfer v (orient v r) (orient v s))≤r.2+s.2 := by
    unfold Opposed.transfer
    split <;> simp [mass,source,orient] <;> omega
  omega

theorem relations_mass (f out : WeightedFormula) (v : Nat) (g : Good f)
    (hit : Relations.rawAt f v=some out) : mass out≤mass f := by
  cases h : Opposed.rawAt f v with
  | none => exact dominant_mass f out v g (by simpa [Relations.rawAt,h] using hit)
  | some c => exact opposed_mass f out v g (by simpa [Relations.rawAt,h] using hit)

#print axioms compact_positions
#print axioms compact_names
#print axioms compact_mass
#print axioms relations_mass

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SharedMeasure
