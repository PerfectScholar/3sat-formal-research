import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignDomain
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPrimitiveSquare

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def signScopeHolds (ns : List Nat) (s : Nat→Int) : Prop := ∀ u∈ns,s u≠0

def scopeStepRows (ns : List Nat) (bs : Charges) : Charges :=
  bs.map fun d=>(d.1,if ns.contains d.1 then 2*d.2 else d.2)

def scopeFieldOffset (ns : List Nat) (bs : Charges) : Int :=
  (bs.map fun d=>if ns.contains d.1 then d.2 else 0).sum

def scopeFieldModulus (ns : List Nat) (bs : Charges) : Nat :=
  baseDivisor (scopeStepRows ns bs)

def modulusDistance (g : Nat) (z : Int) : Nat :=
  let r := (z%(g:Int)).natAbs
  min r (g-r)

def scopeFieldLatticeLower (ns : List Nat) (bs : Charges) : Nat :=
  modulusDistance (scopeFieldModulus ns bs) (scopeFieldOffset ns bs)

theorem coefficient_rows_field (m : Model) (u : Nat) (s : Nat→Int) :
    fieldRows (coefficientRows m u) s=fieldRows (incidentRows m u) s := by
  rw [active_field]
  unfold coefficientRows fieldRows spinField
  have nd : (activeNeighbors m u).Nodup := (List.nodup_dedup _).filter _
  simp only [List.map_map]
  exact (List.sum_toFinset (fun v=>coeff m u v*s v) nd).symm

private theorem scope_field_step_dvd (ns : List Nat) (bs : Charges) {d : Nat×Int}
    (mem : d∈bs) :
    (scopeFieldModulus ns bs:Int) ∣ (if ns.contains d.1 then 2*d.2 else d.2) := by
  let a := fun d : Nat×Int => if ns.contains d.1 then 2*d.2 else d.2
  have hit : (d.1,a d)∈scopeStepRows ns bs := List.mem_map_of_mem mem
  have w : (a d).natAbs∈(scopeStepRows ns bs).map (fun d=>d.2.natAbs) := List.mem_map_of_mem hit
  have h := list_gcd_dvd _ (a d).natAbs w
  apply Int.natAbs_dvd_natAbs.mp
  change (scopeFieldModulus ns bs:Int).natAbs ∣ (a d).natAbs
  simpa [scopeFieldModulus,baseDivisor,listGcd] using h

private theorem scope_row_delta_dvd (ns : List Nat) (bs : Charges) {s : Nat→Int}
    (valid : Ternary s) (scope : signScopeHolds ns s) {d : Nat×Int} (mem : d∈bs) :
    (scopeFieldModulus ns bs:Int) ∣
      d.2*s d.1-(if ns.contains d.1 then d.2 else 0) := by
  have h := scope_field_step_dvd ns bs mem
  by_cases signed : ns.contains d.1=true
  · simp only [signed,ite_true] at h ⊢
    have nonzero := scope d.1 (List.contains_iff_mem.mp signed)
    rcases valid d.1 with a|a|a
    · rw [a]
      have eq : d.2*(-1)-d.2= -(2*d.2) := by ring
      rw [eq]
      exact dvd_neg.mpr h
    · exact (nonzero a).elim
    · simp [a]
  · have off : d.1∉ns := fun hm=>signed (List.contains_iff_mem.mpr hm)
    simp [off] at h ⊢
    exact dvd_mul_of_dvd_left h _

private theorem dvd_sum_difference {α : Type} (g : Int) (xs : List α) (f h : α→Int)
    (each : ∀ d∈xs,g∣f d-h d) : g∣(xs.map f).sum-(xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    have eq : f d+(ds.map f).sum-(h d+(ds.map h).sum)=(f d-h d)+((ds.map f).sum-(ds.map h).sum) := by ring
    rw [eq]
    exact dvd_add (each d List.mem_cons_self) (ih (fun d dm=>each d (List.mem_cons_of_mem _ dm)))

theorem scope_field_lattice_congruence (ns : List Nat) (bs : Charges) {s : Nat→Int}
    (valid : Ternary s) (scope : signScopeHolds ns s) :
    fieldRows bs s%(scopeFieldModulus ns bs:Int)=scopeFieldOffset ns bs%(scopeFieldModulus ns bs:Int) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  exact dvd_sum_difference _ bs _ _ (fun d dm=>scope_row_delta_dvd ns bs valid scope dm)

theorem modulus_distance_lower {g : Nat} {x z : Int}
    (same : x%(g:Int)=z%(g:Int)) : modulusDistance g z≤x.natAbs := by
  unfold modulusDistance
  rw [← same]
  by_cases large : g≤x.natAbs
  · exact (Nat.min_le_right _ _).trans (by omega)
  · have pos : 0<(g:Int) := by omega
    by_cases nonneg : 0≤x
    · have high : x<(g:Int) := by omega
      rw [Int.emod_eq_of_lt nonneg high]
      exact Nat.min_le_left _ _
    · have low : 0≤x+(g:Int) := by omega
      have high : x+(g:Int)<(g:Int) := by omega
      have eq : x%(g:Int)=x+(g:Int) := by
        have h := Int.emod_eq_of_lt low high
        rwa [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod] at h
      rw [eq]
      exact (Nat.min_le_right _ _).trans (by omega)

theorem scope_field_lattice_lower_sound (ns : List Nat) (bs : Charges) {s : Nat→Int}
    (valid : Ternary s) (scope : signScopeHolds ns s) :
    scopeFieldLatticeLower ns bs≤(fieldRows bs s).natAbs :=
  modulus_distance_lower (scope_field_lattice_congruence ns bs valid scope)

def scopeDominantRow (bs : Charges) (d : Nat×Int) : Nat :=
  d.2.natAbs-(baseRadius bs-d.2.natAbs)

def scopeFieldDominantLower (ns : List Nat) (bs : Charges) : Nat :=
  ((bs.filter fun d=>ns.contains d.1).map (scopeDominantRow bs)).foldr max 0

private theorem field_split_erase (bs : Charges) {d : Nat×Int} (mem : d∈bs) (s : Nat→Int) :
    fieldRows bs s=d.2*s d.1+fieldRows (bs.erase d) s ∧ baseRadius bs=d.2.natAbs+baseRadius (bs.erase d) := by
  induction bs with
  | nil => contradiction
  | cons e bs ih =>
    by_cases same : e=d
    · subst e
      simp [List.erase_cons_head,fieldRows,baseRadius]
    · have dm : d∈bs := by simpa [same,Ne.symm same] using mem
      obtain ⟨f,r⟩ := ih dm
      rw [List.erase_cons_tail (by simp [same])]
      change e.2*s e.1+fieldRows bs s=d.2*s d.1+(e.2*s e.1+fieldRows (bs.erase d) s) ∧
        e.2.natAbs+baseRadius bs=d.2.natAbs+(e.2.natAbs+baseRadius (bs.erase d))
      constructor <;> omega

theorem scope_dominant_row_sound (ns : List Nat) (bs : Charges) {s : Nat→Int}
    (valid : Ternary s) (scope : signScopeHolds ns s) {d : Nat×Int}
    (mem : d∈bs) (signed : d.1∈ns) :
    scopeDominantRow bs d≤(fieldRows bs s).natAbs := by
  obtain ⟨field,rad⟩ := field_split_erase bs mem s
  have nz := scope d.1 signed
  have one : (d.2*s d.1).natAbs=d.2.natAbs := by
    rcases valid d.1 with h|h|h
    · simp [h]
    · exact (nz h).elim
    · simp [h]
  have bound := field_radius (bs.erase d) s valid
  have triangle := Int.natAbs_sub_le (fieldRows bs s) (fieldRows (bs.erase d) s)
  have eq : fieldRows bs s-fieldRows (bs.erase d) s=d.2*s d.1 := by omega
  rw [eq,one] at triangle
  unfold scopeDominantRow
  omega

private theorem foldr_max_bound (xs : List Nat) (b : Nat) (valid : ∀ x∈xs,x≤b) : xs.foldr max 0≤b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact max_le (valid x List.mem_cons_self) (ih (fun v vm=>valid v (List.mem_cons_of_mem _ vm)))

theorem scope_field_dominant_lower_sound (ns : List Nat) (bs : Charges) {s : Nat→Int}
    (valid : Ternary s) (scope : signScopeHolds ns s) :
    scopeFieldDominantLower ns bs≤(fieldRows bs s).natAbs := by
  apply foldr_max_bound
  intro x mem
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp mem
  obtain ⟨db,ds⟩ := List.mem_filter.mp dm
  exact scope_dominant_row_sound ns bs valid scope db (List.contains_iff_mem.mp ds)

def scopeFieldLower (ns : List Nat) (m : Model) (u : Nat) : Nat :=
  let bs := coefficientRows m u
  max (scopeFieldLatticeLower ns bs) (scopeFieldDominantLower ns bs)

theorem scope_field_lower_sound (ns : List Nat) (m : Model) (u : Nat) {s : Nat→Int}
    (valid : Ternary s) (scope : signScopeHolds ns s) :
    scopeFieldLower ns m u≤(fieldRows (incidentRows m u) s).natAbs := by
  rw [← coefficient_rows_field]
  exact max_le (scope_field_lattice_lower_sound ns _ valid scope) (scope_field_dominant_lower_sound ns _ valid scope)

#print axioms scope_field_lattice_congruence
#print axioms scope_field_lattice_lower_sound
#print axioms scope_field_dominant_lower_sound
#print axioms scope_field_lower_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
