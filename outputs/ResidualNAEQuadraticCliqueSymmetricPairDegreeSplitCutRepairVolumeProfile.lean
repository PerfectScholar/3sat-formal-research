import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairBoundaryProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1700000

def freeDemands (q : Network) (boundary : List Nat) : Demands :=
  q.1.filter fun d => !boundary.contains d.1

def pinnedDemands (q : Network) (boundary : List Nat) : Demands :=
  q.1.filter fun d => boundary.contains d.1

def freeTotal (q : Network) (boundary : List Nat) : Nat :=
  mass (freeDemands q boundary) (fun _ => true)

def pinnedMass (q : Network) (boundary : List Nat) (pins : Nat → Bool) : Nat :=
  mass (pinnedDemands q boundary) pins

def offsetMargins (q : Network) (boundary : List Nat) (pins : Nat → Bool) (d c : Nat) : CutMargin :=
  ((pinnedMass q boundary pins : Int)+d-c,
   (pinnedMass q boundary (fun v => !pins v) : Int)+(freeTotal q boundary-d : Nat)-c)

def AttainsCost (q : Network) (boundary : List Nat) (pins : Nat → Bool) (d c : Nat) : Prop :=
  ∃ s : Nat → Bool, (∀ v ∈ boundary, s v = pins v) ∧
    mass (freeDemands q boundary) s = d ∧ capacity q.2 s = c

private theorem split_demands (ds : Demands) (keep : Nat → Bool) (s : Nat → Bool) :
    mass ds s = mass (ds.filter fun d => keep d.1) s+mass (ds.filter fun d => !keep d.1) s := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have addLoad : ∀ xs, mass (d::xs) s = (if s d.1 then d.2 else 0)+mass xs s := fun _ => rfl
    cases h : keep d.1
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,addLoad]
      omega
    · simp only [List.filter_cons,h,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,addLoad]
      omega

private theorem pinned_agrees (q : Network) (boundary : List Nat) {pins s : Nat → Bool}
    (face : ∀ v ∈ boundary, s v = pins v) : mass (pinnedDemands q boundary) s = pinnedMass q boundary pins := by
  unfold mass pinnedMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro d used
  have hv := List.contains_iff_mem.mp (List.mem_filter.mp used).2
  rw [face _ hv]

private theorem margins_offset {q : Network} {boundary : List Nat} {pins s : Nat → Bool}
    (face : ∀ v ∈ boundary, s v = pins v) :
    margins q s = offsetMargins q boundary pins (mass (freeDemands q boundary) s) (capacity q.2 s) := by
  have sm := split_demands q.1 boundary.contains s
  have op := split_demands q.1 boundary.contains (fun v => !s v)
  change mass q.1 s = mass (pinnedDemands q boundary) s+mass (freeDemands q boundary) s at sm
  change mass q.1 (fun v => !s v) =
    mass (pinnedDemands q boundary) (fun v => !s v)+mass (freeDemands q boundary) (fun v => !s v) at op
  have other : freeTotal q boundary-mass (freeDemands q boundary) s =
    mass (freeDemands q boundary) (fun v => !s v) := by
    have := mass_complement (freeDemands q boundary) s
    unfold freeTotal
    omega
  rw [pinned_agrees _ _ face] at sm
  rw [pinned_agrees _ _ (fun v hv => congrArg Bool.not (face v hv))] at op
  simp only [margins,offsetMargins,other,sm,op,Nat.cast_add]

theorem attainable_offset_iff (q : Network) (boundary : List Nat) (pins : Nat → Bool) (out : CutMargin) :
    out ∈ Profiles q boundary pins ↔
      ∃ d c, AttainsCost q boundary pins d c ∧ offsetMargins q boundary pins d c = out := by
  constructor
  · rintro ⟨s,face,eq⟩
    exact ⟨_,_,⟨s,face,rfl,rfl⟩,(margins_offset face).symm.trans eq⟩
  · rintro ⟨d,c,⟨s,face,h,k⟩,eq⟩
    exact ⟨s,face,(margins_offset face).trans (by rwa [h,k])⟩

theorem same_mass_dominates (q : Network) (boundary : List Nat) (pins : Nat → Bool) (d : Nat) {cheap costly : Nat}
    (le : cheap ≤ costly) :
    Dominates (offsetMargins q boundary pins d cheap) (offsetMargins q boundary pins d costly) := by
  have lift : (cheap : Int) ≤ costly := Int.ofNat_le.mpr le
  exact ⟨by unfold offsetMargins; dsimp only; omega,by unfold offsetMargins; dsimp only; omega⟩

theorem attained_free_volume {q : Network} {boundary : List Nat} {pins : Nat → Bool} {d c : Nat}
    (att : AttainsCost q boundary pins d c) : d ≤ freeTotal q boundary := by
  obtain ⟨s,_,rfl,_⟩ := att
  have := mass_complement (freeDemands q boundary) s
  unfold freeTotal
  omega

def FreeQuantum (q : Network) (boundary : List Nat) (g : Nat) : Prop :=
  ∀ d ∈ freeDemands q boundary, g ∣ d.2

theorem attained_free_volume_dvd {q : Network} {boundary : List Nat} {pins : Nat → Bool} {d c g : Nat}
    (quantum : FreeQuantum q boundary g) (att : AttainsCost q boundary pins d c) : g ∣ d := by
  obtain ⟨s,_,rfl,_⟩ := att
  unfold mass
  apply List.dvd_sum
  intro a ha
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
  split
  · exact quantum row hr
  · exact dvd_zero _

noncomputable def bestCapacity (q : Network) (boundary : List Nat) (pins : Nat → Bool) (d : Nat) : Option Nat := by
  classical
  exact if h : ∃ c, AttainsCost q boundary pins d c then some (Nat.find h) else none

theorem best_capacity_sound {q : Network} {boundary : List Nat} {pins : Nat → Bool} {d c : Nat}
    (found : bestCapacity q boundary pins d = some c) : AttainsCost q boundary pins d c := by
  classical
  unfold bestCapacity at found
  split at found
  next h =>
    rw [← Option.some.inj found]
    exact Nat.find_spec h
  next => cases found

theorem best_capacity_complete {q : Network} {boundary : List Nat} {pins : Nat → Bool} {d c : Nat}
    (possible : AttainsCost q boundary pins d c) :
    ∃ b, bestCapacity q boundary pins d = some b ∧ b ≤ c := by
  classical
  have h : ∃ c, AttainsCost q boundary pins d c := ⟨c,possible⟩
  exact ⟨Nat.find h,by simp [bestCapacity,h],Nat.find_min' h possible⟩

noncomputable def leastProfiles (q : Network) (boundary : List Nat) (pins : Nat → Bool) (g : Nat) :
    List CutMargin :=
  (List.range (freeTotal q boundary/g+1)).filterMap fun j =>
    (bestCapacity q boundary pins (j*g)).map (offsetMargins q boundary pins (j*g))

theorem least_profiles_size (q : Network) (boundary : List Nat) (pins : Nat → Bool) (g : Nat) :
    (leastProfiles q boundary pins g).length ≤ freeTotal q boundary/g+1 := by
  unfold leastProfiles
  calc
    _ ≤ (List.range (freeTotal q boundary/g+1)).length := List.length_filterMap_le _ _
    _ = _ := List.length_range

theorem least_profiles_sound {q : Network} {boundary : List Nat} {pins : Nat → Bool} {g : Nat} :
    {p | p ∈ leastProfiles q boundary pins g} ⊆ Profiles q boundary pins := by
  intro p used
  obtain ⟨j,_,someRow⟩ := List.mem_filterMap.mp used
  obtain ⟨c,found,rfl⟩ := Option.map_eq_some_iff.mp someRow
  exact (attainable_offset_iff q boundary pins _).mpr ⟨_,_,best_capacity_sound found,rfl⟩

theorem least_profiles_cover {q : Network} {boundary : List Nat} {pins : Nat → Bool} {g : Nat}
    (quantum : FreeQuantum q boundary g) {p : CutMargin} (hit : p ∈ Profiles q boundary pins) :
    ∃ r ∈ leastProfiles q boundary pins g, Dominates r p := by
  obtain ⟨d,c,shown,rfl⟩ := (attainable_offset_iff q boundary pins p).mp hit
  obtain ⟨b,known,le⟩ := best_capacity_complete shown
  have cap := attained_free_volume shown
  have dvd := attained_free_volume_dvd quantum shown
  have id : d/g*g = d := Nat.div_mul_cancel dvd
  have room : d/g < freeTotal q boundary/g+1 := Nat.lt_succ_of_le (Nat.div_le_div_right cap)
  refine ⟨offsetMargins q boundary pins d b,?_ ,same_mass_dominates _ _ _ _ le⟩
  exact List.mem_filterMap.mpr ⟨d/g,List.mem_range.mpr room,by rw [id,known,Option.map_some]⟩

theorem least_profiles_context_exact {a b : Network} {boundary : List Nat} {pins : Nat → Bool} {g : Nat}
    (quantum : FreeQuantum a boundary g) (overlap : MeetsWithin boundary a b) :
    (∃ s : Nat → Bool, (∀ v ∈ boundary, s v = pins v) ∧ violates (joinNetwork a b) s) ↔
      ∃ x ∈ leastProfiles a boundary pins g, ∃ y ∈ Profiles b boundary pins, IsViolation (addMargins x y) :=
  exact_with_dominating_subset overlap least_profiles_sound (fun _ => least_profiles_cover quantum)

#print axioms attainable_offset_iff
#print axioms least_profiles_size
#print axioms least_profiles_context_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
