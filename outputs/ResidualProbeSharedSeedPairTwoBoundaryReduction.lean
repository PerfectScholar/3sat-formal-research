import ResidualProbeSharedSeedPairTwoBoundaryTable

/-! Replace a separated region while preserving the total optimum and decision budget. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity
open Pivot (drop drop_iff)
open Leaves.Closure.Joint.Neighborhood.Crown (incident incident_iff)

def fixed (u v : Nat) (x y : Bool) : List Nat :=
  (if x then [u] else []) ++ (if y then [v] else [])

theorem fixed_mem {u v n : Nat} {x y : Bool} :
    n ∈ (fixed u v x y).toFinset ↔ (n = u ∧ x = true) ∨ (n = v ∧ y = true) := by
  cases x <;> cases y <;> simp [fixed]

structure Boundary (g : Edges) (u v : Nat) (xs : List Nat) : Prop where
  different : u ≠ v
  leftAlive : u ∈ vertices g
  rightAlive : v ∈ vertices g
  leftOutside : u ∉ xs
  rightOutside : v ∉ xs
  inside : xs ⊆ vertices g
  unique : xs.Nodup
  scope : ∀ e ∈ incident g xs,
    (e.1 ∈ xs ∨ e.1 = u ∨ e.1 = v) ∧ (e.2 ∈ xs ∨ e.2 = u ∨ e.2 = v)

def Certified (g : Edges) (u v : Nat) (xs : List Nat) (t : Costs) : Prop :=
  ∀ x y : Bool,Pendant.LocalMin (incident g xs) (fixed u v x y) xs (t.value x y)

private theorem local_le {g : Edges} {xs lhs rhs : List Nat} {a b : Nat}
    (l : Pendant.LocalMin g lhs xs a) (r : Pendant.LocalMin g rhs xs b)
    (sub : rhs.toFinset ⊆ lhs.toFinset) : a ≤ b := by
  obtain ⟨s,within,hit,size⟩ := r.witness
  exact size ▸ l.lower s within (Pendant.cover_mono
    (Finset.union_subset_union sub (fun _ h => h)) hit)

theorem certified_monotone {g : Edges} {u v : Nat} {xs : List Nat} {t : Costs}
    (h : Certified g u v xs t) : t.Monotone :=
  ⟨local_le (h true true) (h true false) (by simp [fixed]),
   local_le (h true true) (h false true) (by simp [fixed]),
   local_le (h true false) (h false false) (by simp [fixed]),
   local_le (h false true) (h false false) (by simp [fixed])⟩

def replace (g : Edges) (u v w : Nat) (xs : List Nat) (t : Costs) : Edges :=
  drop g xs ++ links (mode t) u v w

private theorem partition_hit {g : Edges} {xs : List Nat} {s : Finset Nat}
    (hit : edgeCover g s) : edgeCover (drop g xs) (s \ xs.toFinset) := by
  intro e he
  obtain ⟨old,a,b⟩ := drop_iff.mp he
  exact (hit e old).imp (fun hx => Finset.mem_sdiff.mpr ⟨hx,fun h => a (List.mem_toFinset.mp h)⟩)
    (fun hx => Finset.mem_sdiff.mpr ⟨hx,fun h => b (List.mem_toFinset.mp h)⟩)

private theorem exterior_hit {g : Edges} {xs : List Nat} {s : Finset Nat}
    (hit : edgeCover (drop g xs) s) : edgeCover (drop g xs) (s \ xs.toFinset) := by
  intro e he
  obtain ⟨_,a,b⟩ := drop_iff.mp he
  exact (hit e he).imp (fun hx => Finset.mem_sdiff.mpr ⟨hx,fun h => a (List.mem_toFinset.mp h)⟩)
    (fun hx => Finset.mem_sdiff.mpr ⟨hx,fun h => b (List.mem_toFinset.mp h)⟩)

private theorem paid_profile {g : Edges} {u v : Nat} {xs : List Nat} (sep : Boundary g u v xs)
    {s : Finset Nat} (covered : edgeCover g s) :
    edgeCover (incident g xs) ((fixed u v
      (decide (u ∈ s \ xs.toFinset)) (decide (v ∈ s \ xs.toFinset))).toFinset ∪ (s ∩ xs.toFinset)) := by
  intro e he
  have move (x : Nat) (hx : x ∈ s) (scope : x ∈ xs ∨ x = u ∨ x = v) :
      x ∈ (fixed u v (decide (u ∈ s \ xs.toFinset)) (decide (v ∈ s \ xs.toFinset))).toFinset ∪
        (s ∩ xs.toFinset) := by
    rcases scope with internal | rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr internal⟩)
    · exact Finset.mem_union_left _ (fixed_mem.mpr (.inl ⟨rfl,decide_eq_true
        (Finset.mem_sdiff.mpr ⟨hx,fun h => sep.leftOutside (List.mem_toFinset.mp h)⟩)⟩))
    · exact Finset.mem_union_left _ (fixed_mem.mpr (.inr ⟨rfl,decide_eq_true
        (Finset.mem_sdiff.mpr ⟨hx,fun h => sep.rightOutside (List.mem_toFinset.mp h)⟩)⟩))
  exact (covered e (incident_iff.mp he).1).imp (move _ · (sep.scope e he).1) (move _ · (sep.scope e he).2)

private def mark (u : Nat) (b : Bool) : Finset Nat := if b then {u} else ∅

private theorem mark_mem {u x : Nat} {b : Bool} : x ∈ mark u b ↔ x = u ∧ b = true := by
  cases b <;> simp [mark]

private theorem mark_card (u : Nat) (b : Bool) : (mark u b).card = bit b := by
  cases b <;> simp [mark,bit]

private def addPlan (u v w : Nat) (p : Plan) : Finset Nat :=
  (mark u p.addLeft ∪ mark v p.addRight) ∪ mark w p.addPrivate

private theorem add_card (u v w : Nat) (p : Plan) : (addPlan u v w p).card ≤ p.charge := by
  have a := Finset.card_union_le (mark u p.addLeft) (mark v p.addRight)
  have b := Finset.card_union_le (mark u p.addLeft ∪ mark v p.addRight) (mark w p.addPrivate)
  rw [mark_card,mark_card] at a
  rw [mark_card] at b
  change (addPlan u v w p).card ≤ bit p.addLeft+bit p.addRight+bit p.addPrivate
  exact b.trans (Nat.add_le_add_right a _)

private theorem plan_hits {g : Edges} {u v w : Nat} {xs : List Nat} (sep : Boundary g u v xs)
    (hw : w ∈ xs) (m : Mode) (s : Finset Nat) :
    let t := s \ xs.toFinset
    let p := plan m (decide (u ∈ t)) (decide (v ∈ t))
    edgeCover (links m u v w) (t ∪ addPlan u v w p) := by
  dsimp only
  let t := s \ xs.toFinset
  let x := decide (u ∈ t)
  let y := decide (v ∈ t)
  let p := plan m x y
  have uw : u ≠ w := fun eq => sep.leftOutside (eq.symm ▸ hw)
  have vw : v ≠ w := fun eq => sep.rightOutside (eq.symm ▸ hw)
  have absent : w ∉ t := fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hw)
  have first : decide (u ∈ t ∪ addPlan u v w p) = (x || p.addLeft) := by
    rw [Bool.eq_iff_iff]
    simp [x,addPlan,mark_mem,sep.different,uw]
  have second : decide (v ∈ t ∪ addPlan u v w p) = (y || p.addRight) := by
    rw [Bool.eq_iff_iff]
    simp [y,addPlan,mark_mem,sep.different.symm,vw]
  have third : decide (w ∈ t ∪ addPlan u v w p) = p.addPrivate := by
    rw [Bool.eq_iff_iff]
    simp [addPlan,mark_mem,uw.symm,vw.symm,absent]
  change edgeCover (links m u v w) (t ∪ addPlan u v w p)
  rw [links_exact,first,second,third]
  exact plan_permitted m x y

theorem forward_cover {g : Edges} {u v w : Nat} {xs : List Nat} {t : Costs}
    (sep : Boundary g u v xs) (hw : w ∈ xs) (ok : Certified g u v xs t)
    {s : Finset Nat} (cover : edgeCover g s) :
    ∃ z : Finset Nat,edgeCover (replace g u v w xs t) z ∧ t.both+z.card ≤ s.card := by
  let outside := s \ xs.toFinset
  let p := plan (mode t) (decide (u ∈ outside)) (decide (v ∈ outside))
  let z := outside ∪ addPlan u v w p
  have branch := ok (decide (u ∈ outside)) (decide (v ∈ outside))
  have paid := branch.lower (s ∩ xs.toFinset) Finset.inter_subset_right (paid_profile sep cover)
  have promote := plan_bound t (certified_monotone ok) (decide (u ∈ outside)) (decide (v ∈ outside))
  have lower := promote.trans paid
  have card := (Finset.card_union_le outside (addPlan u v w p)).trans
    (Nat.add_le_add_left (add_card u v w p) _)
  have part := Finset.card_sdiff_add_card_inter s xs.toFinset
  change t.both+p.charge ≤ (s ∩ xs.toFinset).card at lower
  change z.card ≤ outside.card+p.charge at card
  change outside.card+(s ∩ xs.toFinset).card = s.card at part
  refine ⟨z,?_,by omega⟩
  intro e he
  rcases List.mem_append.mp he with old | new
  · exact ((partition_hit cover) e old).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  · exact plan_hits sep hw (mode t) s e new

theorem reverse_cover {g : Edges} {u v w : Nat} {xs : List Nat} {t : Costs}
    (sep : Boundary g u v xs) (hw : w ∈ xs) (ok : Certified g u v xs t)
    {s : Finset Nat} (cover : edgeCover (replace g u v w xs t) s) :
    ∃ z : Finset Nat,edgeCover g z ∧ z.card ≤ t.both+s.card := by
  let outside := s \ xs.toFinset
  let x := decide (u ∈ s)
  let y := decide (v ∈ s)
  let z := decide (w ∈ s)
  have valid : permitted (mode t) x y z := (links_exact ..).mp
    (fun e he => cover e (List.mem_append_right _ he))
  obtain ⟨privateCover,_,hits,count⟩ := (ok x y).witness
  have includes : (fixed u v x y).toFinset ⊆ outside := by
    intro a ha
    rcases fixed_mem.mp ha with ⟨rfl,yes⟩ | ⟨rfl,yes⟩
    · exact Finset.mem_sdiff.mpr ⟨of_decide_eq_true yes,fun h => sep.leftOutside (List.mem_toFinset.mp h)⟩
    · exact Finset.mem_sdiff.mpr ⟨of_decide_eq_true yes,fun h => sep.rightOutside (List.mem_toFinset.mp h)⟩
  have size := Finset.card_union_le outside privateCover
  have price := permitted_bound t (certified_monotone ok) x y z valid
  have paid : bit z ≤ (s ∩ xs.toFinset).card := by
    by_cases h : w ∈ s
    · have pos := Finset.card_pos.mpr ⟨w,Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr hw⟩⟩
      simpa [bit,z,h] using pos
    · simp [bit,z,h]
  have partition := Finset.card_sdiff_add_card_inter s xs.toFinset
  change outside.card + (s ∩ xs.toFinset).card = s.card at partition
  refine ⟨outside ∪ privateCover,?_,by omega⟩
  intro e he
  by_cases enters : e.1 ∈ xs ∨ e.2 ∈ xs
  · exact Pendant.cover_mono (Finset.union_subset_union includes (fun _ h => h)) hits e
      (incident_iff.mpr ⟨he,enters⟩)
  · have old : e ∈ drop g xs := drop_iff.mpr ⟨he,fun h => enters (.inl h),fun h => enters (.inr h)⟩
    have keep : edgeCover (drop g xs) outside := exterior_hit (fun e he => cover e (List.mem_append_left _ he))
    exact (keep e old).imp (Finset.mem_union_left _) (Finset.mem_union_left _)

theorem budget_exact {g : Edges} {u v w : Nat} {xs : List Nat} {t : Costs}
    (sep : Boundary g u v xs) (hw : w ∈ xs) (ok : Certified g u v xs t) (k : Nat) :
    DoubleCover.Tie.FixedPoint.within (g,k) ↔
      t.both ≤ k ∧ DoubleCover.Tie.FixedPoint.within (replace g u v w xs t,k-t.both) := by
  constructor
  · rintro ⟨s,hit,cap⟩
    obtain ⟨z,works,price⟩ := forward_cover sep hw ok hit
    exact ⟨by omega,z,works,by omega⟩
  · rintro ⟨condition,s,hit,cap⟩
    obtain ⟨z,works,price⟩ := reverse_cover sep hw ok hit
    exact ⟨z,works,by omega⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary
