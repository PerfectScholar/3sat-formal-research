import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTable
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutStructure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 2000000

abbrev HubLeaf := Nat × (Nat × Nat)
abbrev HubInput := (Nat × Nat) × List HubLeaf

def weightedLeafDemand (p : HubLeaf × Nat) : Nat × Nat := (loadName p.2,p.1.1)

def weightedLeafWires (p : HubLeaf × Nat) : Wires :=
  [((0,loadName p.2),p.1.2.1),((1,loadName p.2),p.1.2.2)]

def weightedHub (q : HubInput) : Network :=
  ((0,q.1.1)::(1,q.1.2)::q.2.zipIdx.map weightedLeafDemand,
    q.2.zipIdx.flatMap weightedLeafWires)

def hubChoice (right : Bool) (p : HubLeaf) : CutChoice :=
  (p.1,if right then p.2.2 else 0,p.2.1+(if right then 0 else p.2.2))

def hubChoiceCost (right chosen : Bool) (p : HubLeaf) : Nat :=
  if chosen then (hubChoice right p).2.2 else (hubChoice right p).2.1

def leafMass (ps : List HubLeaf) (start : Nat) (s : Nat → Bool) : Nat :=
  ((ps.zipIdx start).map fun p => if s (loadName p.2) then p.1.1 else 0).sum

def leafCost (ps : List HubLeaf) (start : Nat) (right : Bool) (s : Nat → Bool) : Nat :=
  ((ps.zipIdx start).map fun p => hubChoiceCost right (s (loadName p.2)) p.1).sum

private theorem leaf_mass_cons (p : HubLeaf) (ps : List HubLeaf) (start : Nat) (s : Nat → Bool) :
    leafMass (p::ps) start s = (if s (loadName start) then p.1 else 0)+leafMass ps (start+1) s := by
  simp [leafMass,List.zipIdx_cons]

private theorem leaf_cost_cons (p : HubLeaf) (ps : List HubLeaf) (start : Nat) (right : Bool) (s : Nat → Bool) :
    leafCost (p::ps) start right s =
      hubChoiceCost right (s (loadName start)) p+leafCost ps (start+1) right s := by
  simp [leafCost,List.zipIdx_cons]

theorem leaf_cut_is_choice (ps : List HubLeaf) (start : Nat) (right : Bool) (s : Nat → Bool) :
    Choices (ps.map (hubChoice right)) (leafMass ps start s) (leafCost ps start right s) := by
  induction ps generalizing start with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [leaf_mass_cons,leaf_cost_cons,List.map_cons]
    have tail := ih (start+1)
    cases hit : s (loadName start)
    · simp only [Bool.false_eq_true,ite_false,zero_add,hubChoiceCost]
      exact .inl ⟨_,tail,rfl⟩
    · simp only [ite_true,hubChoiceCost]
      exact .inr ⟨_,_,tail,rfl,rfl⟩

private theorem leaf_outcomes_congr (ps : List HubLeaf) (start : Nat) (right : Bool) {s t : Nat → Bool}
    (agree : ∀ i, start ≤ i → s (loadName i) = t (loadName i)) :
    leafMass ps start s = leafMass ps start t ∧ leafCost ps start right s = leafCost ps start right t := by
  induction ps generalizing start with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨massTail,costTail⟩ := ih (start+1) (fun i hi => agree i (by omega))
    simp only [leaf_mass_cons,leaf_cost_cons,agree start le_rfl,massTail,costTail,and_self]

private theorem assign_leaf_head {ps : List HubLeaf} {right : Bool} {d c : Nat} (start : Nat) (b : Bool)
    (tail : ∃ s : Nat → Bool, s 0 = false ∧ s 1 = right ∧ leafMass ps (start+1) s = d ∧
      leafCost ps (start+1) right s = c) :
    ∃ t : Nat → Bool, t 0 = false ∧ t 1 = right ∧ t (loadName start) = b ∧
      leafMass ps (start+1) t = d ∧ leafCost ps (start+1) right t = c := by
  obtain ⟨s,zero,one,massTail,costTail⟩ := tail
  let t (v : Nat) := if v = loadName start then b else s v
  have unchanged : ∀ i, start+1 ≤ i → t (loadName i) = s (loadName i) := by
    intro i hi
    have distinct : loadName i ≠ loadName start := by unfold loadName; omega
    simp [t,distinct]
  obtain ⟨mv,cv⟩ := leaf_outcomes_congr ps (start+1) right unchanged
  refine ⟨t,?_,?_,by simp [t],mv.trans massTail,cv.trans costTail⟩
  · have distinct : 0 ≠ loadName start := by unfold loadName; omega
    simp [t,distinct,zero]
  · have distinct : 1 ≠ loadName start := by unfold loadName; omega
    simp [t,distinct,one]

theorem every_choice_is_leaf_cut (ps : List HubLeaf) (start : Nat) (right : Bool) {d c : Nat}
    (att : Choices (ps.map (hubChoice right)) d c) :
    ∃ s : Nat → Bool, s 0 = false ∧ s 1 = right ∧ leafMass ps start s = d ∧ leafCost ps start right s = c := by
  induction ps generalizing start d c with
  | nil =>
    obtain ⟨rfl,rfl⟩ := att
    exact ⟨fun v => if v = 1 then right else false,rfl,rfl,rfl,rfl⟩
  | cons p ps ih =>
    rcases att with ⟨z,tail,rfl⟩ | ⟨e,z,tail,rfl,rfl⟩
    · obtain ⟨s,zero,one,b,mv,cv⟩ := assign_leaf_head start false (ih (start+1) tail)
      exact ⟨s,zero,one,by simp only [leaf_mass_cons,b,Bool.false_eq_true,ite_false,zero_add,mv],
        by simp only [leaf_cost_cons,b,hubChoiceCost,Bool.false_eq_true,ite_false,cv]⟩
    · obtain ⟨s,zero,one,b,mv,cv⟩ := assign_leaf_head start true (ih (start+1) tail)
      exact ⟨s,zero,one,by simp only [leaf_mass_cons,b,ite_true,mv,hubChoice],
        by simp only [leaf_cost_cons,b,hubChoiceCost,ite_true,cv]⟩

def hubTotal (q : HubInput) : Nat := q.1.1+q.1.2+(q.2.map Prod.fst).sum

def hubOffset (right : Bool) (q : HubInput) : Nat := if right then q.1.2 else 0

theorem weighted_hub_mass (q : HubInput) (s : Nat → Bool) :
    mass (weightedHub q).1 s = (if s 0 then q.1.1 else 0)+hubOffset (s 1) q+leafMass q.2 0 s := by
  simp only [mass,weightedHub,weightedLeafDemand,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    leafMass,hubOffset,Nat.add_assoc]
  rfl

theorem weighted_hub_total (q : HubInput) : mass (weightedHub q).1 (fun _ => true) = hubTotal q := by
  rw [weighted_hub_mass]
  simp only [ite_true,hubOffset,leafMass,hubTotal]
  congr 1
  have eq := congrArg (fun xs : List HubLeaf => (xs.map Prod.fst).sum) (List.zipIdx_map_fst 0 q.2)
  simpa only [List.map_map,Function.comp_def] using eq

private theorem weighted_cap_aux (xs : List (HubLeaf × Nat)) (s : Nat → Bool)
    (zero : s 0 = false) (one : s 1 = right) :
    capacity (xs.flatMap weightedLeafWires) s =
      (xs.map fun p => hubChoiceCost right (s (loadName p.2)) p.1).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,capacity_append,ih]
    cases right <;> cases b : s (loadName p.2) <;>
      simp [weightedLeafWires,capacity,hubChoiceCost,hubChoice,zero,one,b]

theorem weighted_hub_cap (q : HubInput) (s : Nat → Bool) (zero : s 0 = false) (one : s 1 = right) :
    capacity (weightedHub q).2 s = leafCost q.2 0 right s := by
  exact weighted_cap_aux q.2.zipIdx s zero one

def testHubPhase (right : Bool) (q : HubInput) : Bool :=
  let ps := q.2.map (hubChoice right)
  hasCheapSplit (hubTotal q) (hubOffset right q) 0 (buildCosts (demandLimit ps) ps)

theorem test_hub_phase_exact (right : Bool) (q : HubInput) :
    testHubPhase right q = true ↔ ∃ s : Nat → Bool, s 0 = false ∧ s 1 = right ∧ violates (weightedHub q) s := by
  let ps := q.2.map (hubChoice right)
  have table := has_cheap_split_exact (build_costs_exact (demandLimit ps) ps) le_rfl (hubTotal q) (hubOffset right q) 0
  unfold testHubPhase
  rw [table]
  have evaluate (s : Nat → Bool) (zero : s 0 = false) (one : s 1 = right) :
      violates (weightedHub q) s ↔
        0+leafCost q.2 0 right s < min (hubOffset right q+leafMass q.2 0 s)
          (hubTotal q-(hubOffset right q+leafMass q.2 0 s)) := by
    have whole := mass_complement (weightedHub q).1 s
    rw [weighted_hub_total,weighted_hub_mass q s,zero,one] at whole
    simp only [Bool.false_eq_true,ite_false,zero_add] at whole
    have other : mass (weightedHub q).1 (fun v => !s v) =
        hubTotal q-(hubOffset right q+leafMass q.2 0 s) := by omega
    simp only [violates,weighted_hub_cap q s zero one,other,weighted_hub_mass q s,zero,one,
      Bool.false_eq_true,ite_false,zero_add]
  constructor
  · rintro ⟨d,c,att,cheap⟩
    obtain ⟨s,zero,one,mv,cv⟩ := every_choice_is_leaf_cut q.2 0 right att
    exact ⟨s,zero,one,(evaluate s zero one).mpr (mv.symm ▸ cv.symm ▸ cheap)⟩
  · rintro ⟨s,zero,one,cheap⟩
    exact ⟨_,_,leaf_cut_is_choice q.2 0 right s,(evaluate s zero one).mp cheap⟩

def weightedHubViolation (q : HubInput) : Bool := testHubPhase false q || testHubPhase true q

theorem weighted_hub_violation_exact (q : HubInput) :
    weightedHubViolation q = true ↔ ∃ s : Nat → Bool, violates (weightedHub q) s := by
  rw [weightedHubViolation,Bool.or_eq_true,test_hub_phase_exact,test_hub_phase_exact]
  constructor
  · rintro (⟨s,_,_,bad⟩ | ⟨s,_,_,bad⟩) <;> exact ⟨s,bad⟩
  · rintro ⟨s,bad⟩
    have pin (t : Nat → Bool) (z : t 0 = false) (bad : violates (weightedHub q) t) :
        (∃ u : Nat → Bool, u 0 = false ∧ u 1 = false ∧ violates (weightedHub q) u) ∨
        (∃ u : Nat → Bool, u 0 = false ∧ u 1 = true ∧ violates (weightedHub q) u) := by
      cases b : t 1
      · exact Or.inl ⟨t,z,b,bad⟩
      · exact Or.inr ⟨t,z,b,bad⟩
    cases z : s 0
    · exact pin s z bad
    · exact pin (fun v => !s v) (by simp [z]) ((violates_complement _ _).mpr bad)

#print axioms every_choice_is_leaf_cut
#print axioms test_hub_phase_exact
#print axioms weighted_hub_violation_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
