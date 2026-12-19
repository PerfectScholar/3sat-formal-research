import ResidualCoverageJoin

/-! A safe partial assignment restricts to a safe assignment on any touched copy. -/
namespace CanonicalResidual.CoverageJoin

open Cslib.Logic.PL Finset Phase

private def pull (g : Key) (e : Nat ↪ Nat) (plan : Row) : Row :=
  (literals g).toFinset.filter fun l => litMap e l ∈ plan

private theorem mem_pull {g : Key} {e : Nat ↪ Nat} {plan : Row} {l : Literal Nat} :
    l ∈ pull g e plan ↔ l.1 ∈ vars g ∧ litMap e l ∈ plan := by
  simp only [pull,Finset.mem_filter,List.mem_toFinset,literal_mem]

private theorem pull_consistent {g : Key} {e : Nat ↪ Nat} {plan : Row}
    (consistent : ¬ Tautological plan) : ¬ Tautological (pull g e plan) := by
  rintro ⟨l,a,b⟩
  exact consistent ⟨litMap e l,(mem_pull.mp a).2,(mem_pull.mp b).2⟩

private theorem pull_active {g : Key} {e : Nat ↪ Nat} {plan : Row} :
    Obligation.names (pull g e plan) ⊆ vars g := by
  intro v used
  obtain ⟨s,seen⟩ := Obligation.mem_names.mp used
  exact (mem_pull.mp seen).1

private theorem pull_size (g : Key) (e : Nat ↪ Nat) (plan : Row) :
    (Obligation.names (pull g e plan)).card ≤ (Obligation.names plan).card := by
  have sub : (Obligation.names (pull g e plan)).map e ⊆ Obligation.names plan := by
    intro v used
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp used
    obtain ⟨s,hs⟩ := Obligation.mem_names.mp hx
    exact Obligation.mem_names.mpr ⟨s,(mem_pull.mp hs).2⟩
  simpa only [Finset.card_map] using Finset.card_le_card sub

private theorem pull_safe {whole g : Key} {e : Nat ↪ Nat} {plan : Row}
    (inserted : rename e g ⊆ whole) (safe : Obligation.Safe whole plan) :
    Obligation.Safe g (pull g e plan) := by
  intro row used
  obtain ⟨known,l,hl,assigned⟩ := mem_touched.mp used
  obtain ⟨s,marked⟩ := Obligation.mem_names.mp assigned
  have mapped : row.map (litMap e) ∈ whole := inserted (mem_rename.mpr ⟨row,known,rfl⟩)
  have named : (litMap e l).1 ∈ Obligation.names plan :=
    Obligation.mem_names.mpr ⟨s,(mem_pull.mp marked).2⟩
  have touchedHere : row.map (litMap e) ∈ touched whole (Obligation.names plan) :=
    mem_touched.mpr ⟨mapped,litMap e l,Finset.mem_map.mpr ⟨l,hl,rfl⟩,named⟩
  obtain ⟨m,hm,selected⟩ := safe _ touchedHere
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hm
  exact ⟨q,hq,mem_pull.mpr ⟨mem_vars.mpr ⟨row,known,q.2,hq⟩,selected⟩⟩

private theorem zero_one (f : Key) :
    0 ∈ vars (SplitSigns.split f) ∧ 1 ∈ vars (SplitSigns.split f) := by
  rw [SplitSigns.same_names]
  exact ⟨Separator.range_in_base f (by decide),Separator.range_in_base f (by decide)⟩

theorem joined_repair_lower (f : Key) {plan : Row}
    (nonempty : plan.Nonempty) (consistent : ¬ Tautological plan)
    (active : Obligation.names plan ⊆ vars (joined (SplitSigns.split f)))
    (safe : Obligation.Safe (joined (SplitSigns.split f)) plan) :
    (Obligation.sourceRoots f).card+1 ≤ (Obligation.names plan).card := by
  let g := SplitSigns.split f
  obtain ⟨⟨v,s⟩,marked⟩ := nonempty
  have live : v ∈ vars (joined g) := active (Obligation.mem_names.mpr ⟨s,marked⟩)
  rw [vars_joined g (zero_one f).1 (zero_one f).2] at live
  have perCopy (e : Nat ↪ Nat) (embed : rename e g ⊆ joined g) (here : v ∈ (vars g).map e) :
      (Obligation.sourceRoots f).card+1 ≤ (Obligation.names plan).card := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp here
    have moved : litMap e (w,s) ∈ plan := by
      change (e w,s) ∈ plan
      rwa [eq]
    have inside : (w,s) ∈ pull g e plan := mem_pull.mpr ⟨hw,moved⟩
    exact (SplitSigns.repair_lower f ⟨(w,s),inside⟩ pull_active (pull_consistent consistent)
      (pull_safe embed safe)).trans (pull_size g e plan)
  rcases Finset.mem_union.mp live with l | r
  · exact perCopy even Finset.subset_union_left l
  · exact perCopy odd (fun _ used => Finset.mem_union_right _ (Finset.mem_union_left _ used)) r

private theorem repair_bound (n : Nat) (large : 7 ≤ n) : 18*(n+2)+1 < 2^(n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 7+k.succ+1 = (7+k+1)+1 by omega,pow_succ]
    omega

theorem joined_log_fixed_of_subset (f : Key) (rows : CNF Nat)
    (included : joined (SplitSigns.split f) ⊆ Obligation.keyOf rows)
    (sameNames : vars (Obligation.keyOf rows) = vars (joined (SplitSigns.split f)))
    (large : 7 ≤ (Obligation.sourceRoots f).card) :
    Obligation.findRepair rows (Obligation.logCap rows) = none := by
  let g := SplitSigns.split f
  have upper : (vars (joined g)).card ≤ 18*((Obligation.sourceRoots f).card+2) := by
    rw [vars_joined_card g (zero_one f).1 (zero_one f).2]
    have base : (vars g).card ≤ 9*((Obligation.sourceRoots f).card+2) := by
      change (vars (SplitSigns.split f)).card ≤ _
      rw [SplitSigns.same_names,← Obligation.reinforced_vars]
      exact Obligation.reinforced_names_bound f
    omega
  have logBound : Obligation.logCap rows ≤ (Obligation.sourceRoots f).card := by
    have power := Obligation.logCap_power_bound rows
    rw [sameNames] at power
    change 2^Obligation.logCap rows ≤ (vars (joined g)).card+1 at power
    have strict := repair_bound _ large
    by_contra high
    have ge : (Obligation.sourceRoots f).card+1 ≤ Obligation.logCap rows := by omega
    have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    omega
  cases outcome : Obligation.findRepair rows (Obligation.logCap rows) with
  | none => rfl
  | some plan =>
    obtain ⟨nonempty,consistent,safe,active,cap⟩ := Obligation.findRepair_sound outcome
    have inherited : Obligation.Safe (joined (SplitSigns.split f)) plan := by
      intro row touchedRow
      obtain ⟨original,l,hl,marked⟩ := mem_touched.mp touchedRow
      exact safe _ (mem_touched.mpr ⟨included original,l,hl,marked⟩)
    have lower := joined_repair_lower f nonempty consistent (sameNames ▸ active) inherited
    have nameCount : (Obligation.names plan).card ≤ plan.card := Finset.card_image_le
    omega

theorem joined_log_fixed (f : Key) (rows : CNF Nat)
    (key : Obligation.keyOf rows = joined (SplitSigns.split f))
    (large : 7 ≤ (Obligation.sourceRoots f).card) :
    Obligation.findRepair rows (Obligation.logCap rows) = none := by
  apply joined_log_fixed_of_subset f rows _ (congrArg vars key) large
  rw [key]

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.joined_repair_lower
#print axioms CanonicalResidual.CoverageJoin.joined_log_fixed
