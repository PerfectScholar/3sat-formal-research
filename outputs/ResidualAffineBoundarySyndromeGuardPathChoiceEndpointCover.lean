import ResidualAffineBoundarySyndromeGuardPathChoiceCoherent

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceEndpointCover

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Endpoint allowed liveRows)
open ChoicePairProjection (Task Joint joints joints_spec supports)
open ChoiceCoherent (Mask blocked coherent coexist blockers retained compatiblePool hunt mask masks Obstruction)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4700

theorem hunt_complete_of_short {s : Board} {cap : Nat} {patterns : List Mask} {pool picked : List Endpoint}
    (few : picked.length ≤ cap) (inside : picked ⊆ pool) (together : coherent s picked)
    (misses : blocked patterns picked) : hunt s cap patterns pool = true := by
  induction cap generalizing patterns pool picked with
  | zero =>
    have nil : picked = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp few)
    cases patterns with
    | nil => rfl
    | cons m ms =>
      obtain ⟨e,he,_⟩ := misses m List.mem_cons_self
      simp [nil] at he
  | succ n ih =>
    cases patterns with
    | nil => rfl
    | cons first rest =>
      obtain ⟨e,he,miss⟩ := misses first List.mem_cons_self
      have available : e ∈ blockers s first pool :=
        List.mem_filter.mpr ⟨inside he,by simp [miss,together e he e he]⟩
      apply List.any_eq_true.mpr
      refine ⟨e,available,?_⟩
      let smaller := picked.filter (· != e)
      have drop : smaller.length < picked.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨e,he,by simp⟩
      have sub : smaller ⊆ picked := List.filter_sublist.subset
      apply ih (picked := smaller) (by omega)
      · intro f hf
        exact List.mem_filter.mpr ⟨inside (sub hf),together e he f (sub hf)⟩
      · exact fun u hu v hv => together u (sub hu) v (sub hv)
      · intro m hm
        obtain ⟨f,hf,bad⟩ := misses m (List.mem_filter.mp hm).1
        have accepted : e ∈ m := List.contains_iff_mem.mp (List.mem_filter.mp hm).2
        have different : f ≠ e := fun eq => bad (eq.symm ▸ accepted)
        exact ⟨f,List.mem_filter.mpr ⟨hf,by simp [different]⟩,bad⟩

theorem hunt_iff_short {s : Board} {cap : Nat} {patterns : List Mask} {pool : List Endpoint} :
    hunt s cap patterns pool = true ↔
      ∃ picked : List Endpoint, picked ⊆ pool ∧ coherent s picked ∧ blocked patterns picked ∧
        picked.length ≤ cap :=
  ⟨ChoiceCoherent.hunt_sound_bounded cap,fun ⟨_,sub,legal,cuts,count⟩ =>
    hunt_complete_of_short count sub legal cuts⟩

def capacity (a b : Nat) : Nat := max (max a b) ((a - 1) + (b - 1))

def rejected (test : α → Endpoint → Bool) (picked : List Endpoint) (xs : List α) : List α :=
  xs.filter fun a => picked.any fun e => !(test a e)

theorem rejected_exact {test : α → Endpoint → Bool} {picked : List Endpoint} {xs : List α} {a : α} :
    a ∈ rejected test picked xs ↔ a ∈ xs ∧ ∃ e ∈ picked, test a e = false := by
  simp [rejected,List.any_eq_true]

private theorem rejected_fewer {test : α → Endpoint → Bool} {picked : List Endpoint} {xs : List α}
    (proper : rejected test picked xs ≠ xs) :
    (rejected test picked xs).length < xs.length := by
  have sub : (rejected test picked xs).Sublist xs := List.filter_sublist
  exact lt_of_le_of_ne sub.length_le (fun eq => proper (sub.eq_of_length eq))

private theorem sample_blockers {test : α → Endpoint → Bool} {picked : List Endpoint} {xs : List α}
    (reasons : ∀ a ∈ xs, ∃ e ∈ picked, test a e = false) :
    ∃ small : List Endpoint, small ⊆ picked ∧ small.length ≤ xs.length ∧
      ∀ a ∈ xs, ∃ e ∈ small, test a e = false := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons a tail ih =>
    obtain ⟨e,he,fail⟩ := reasons a List.mem_cons_self
    obtain ⟨more,sub,short,works⟩ := ih (fun x hx => reasons x (List.mem_cons_of_mem _ hx))
    refine ⟨e :: more,?_,Nat.succ_le_succ short,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with equal | later
      · exact equal.symm ▸ he
      · exact sub later
    · intro x hx
      rcases List.mem_cons.mp hx with equal | later
      · exact ⟨e,List.mem_cons_self,equal.symm ▸ fail⟩
      · obtain ⟨f,hf,cut⟩ := works x later
        exact ⟨f,List.mem_cons_of_mem _ hf,cut⟩

def lhs (t : Task) (p : Clause Nat) (e : Endpoint) : Bool := allowed t.1 (t.2.1.1,p) e

def rhs (t : Task) (q : Clause Nat) (e : Endpoint) : Bool := allowed t.1 (t.2.2.1,q) e

theorem one_side_blocks {t : Task} {pool picked : List Endpoint} (inside : picked ⊆ pool)
    (bad : blocked (masks t pool (joints t.1 t.2)) picked) {j : Joint} (hj : j ∈ joints t.1 t.2) :
    j.1 ∈ rejected (lhs t) picked (liveRows t.1 t.2.1) ∨
    j.2 ∈ rejected (rhs t) picked (liveRows t.1 t.2.2) := by
  have listed : mask t pool j ∈ masks t pool (joints t.1 t.2) :=
    List.mem_dedup.mpr (List.mem_map_of_mem hj)
  obtain ⟨e,he,miss⟩ := bad _ listed
  have fail : supports t j e = false := Bool.eq_false_iff.mpr fun h => miss (List.mem_filter.mpr ⟨inside he,h⟩)
  have one : lhs t j.1 e = false ∨ rhs t j.2 e = false := Bool.and_eq_false_iff.mp fail
  obtain ⟨a,b,_⟩ := joints_spec.mp hj
  exact one.elim (fun h => Or.inl (rejected_exact.mpr ⟨a,e,he,h⟩))
    (fun h => Or.inr (rejected_exact.mpr ⟨b,e,he,h⟩))

theorem cover_by_endpoints {t : Task} {pool picked : List Endpoint} (inside : picked ⊆ pool)
    (bad : blocked (masks t pool (joints t.1 t.2)) picked) :
    ∃ small : List Endpoint, small ⊆ picked ∧
      small.length ≤ capacity (liveRows t.1 t.2.1).length (liveRows t.1 t.2.2).length ∧
      blocked (masks t pool (joints t.1 t.2)) small := by
  let left := liveRows t.1 t.2.1
  let right := liveRows t.1 t.2.2
  let a := rejected (lhs t) picked left
  let b := rejected (rhs t) picked right
  let limit := capacity left.length right.length
  have done (small : List Endpoint) (sub : small ⊆ picked) (few : small.length ≤ limit)
      (hits : ∀ j ∈ joints t.1 t.2, ∃ e ∈ small,supports t j e = false) :
      ∃ out : List Endpoint, out ⊆ picked ∧ out.length ≤ limit ∧ blocked (masks t pool (joints t.1 t.2)) out := by
    refine ⟨small,sub,few,fun m hm => ?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
    obtain ⟨e,he,deny⟩ := hits j hj
    exact ⟨e,he,fun h => Bool.false_ne_true (deny.symm.trans (List.mem_filter.mp h).2)⟩
  obtain ⟨as,asSub,asLen,asHits⟩ := sample_blockers (xs := a) (fun _ h => (rejected_exact.mp h).2)
  obtain ⟨bs,bsSub,bsLen,bsHits⟩ := sample_blockers (xs := b) (fun _ h => (rejected_exact.mp h).2)
  by_cases allLeft : a = left
  · have len : as.length ≤ limit := by
      rw [allLeft] at asLen
      exact asLen.trans ((Nat.le_max_left ..).trans (Nat.le_max_left ..))
    refine done as asSub len (fun j hj => ?_)
    have leftGood : j.1 ∈ a := allLeft.symm ▸ (joints_spec.mp hj).1
    obtain ⟨e,he,cut⟩ := asHits j.1 leftGood
    exact ⟨e,he,Bool.and_eq_false_iff.mpr (Or.inl cut)⟩
  by_cases allRight : b = right
  · have len : bs.length ≤ limit := by
      rw [allRight] at bsLen
      exact bsLen.trans ((Nat.le_max_right ..).trans (Nat.le_max_left ..))
    refine done bs bsSub len (fun j hj => ?_)
    have rightGood : j.2 ∈ b := allRight.symm ▸ (joints_spec.mp hj).2.1
    obtain ⟨e,he,cut⟩ := bsHits j.2 rightGood
    exact ⟨e,he,Bool.and_eq_false_iff.mpr (Or.inr cut)⟩
  have smallerA : a.length < left.length := rejected_fewer allLeft
  have smallerB : b.length < right.length := rejected_fewer allRight
  have len : (as ++ bs).length ≤ limit := by
    have sum : as.length + bs.length ≤ (left.length - 1) + (right.length - 1) := by omega
    exact (List.length_append ..).le.trans (sum.trans (Nat.le_max_right ..))
  refine done (as ++ bs) (fun _ h => (List.mem_append.mp h).elim (asSub ·) (bsSub ·)) len (fun j hj => ?_)
  rcases one_side_blocks inside bad hj with mark | mark
  · obtain ⟨e,he,cut⟩ := asHits j.1 mark
    exact ⟨e,List.mem_append_left _ he,Bool.and_eq_false_iff.mpr (Or.inl cut)⟩
  · obtain ⟨e,he,cut⟩ := bsHits j.2 mark
    exact ⟨e,List.mem_append_right _ he,Bool.and_eq_false_iff.mpr (Or.inr cut)⟩

theorem capacity_monotone {a a' b b' : Nat} (left : a ≤ a') (right : b ≤ b') :
    capacity a b ≤ capacity a' b' := by
  apply max_le_max (max_le_max left right)
  exact Nat.add_le_add (Nat.sub_le_sub_right left _) (Nat.sub_le_sub_right right _)

theorem ternary_capacity {t : Task} (left : t.2.1.2.length ≤ 3) (right : t.2.2.2.length ≤ 3) :
    capacity (liveRows t.1 t.2.1).length (liveRows t.1 t.2.2).length ≤ 4 :=
  capacity_monotone ((List.length_filter_le ..).trans left) ((List.length_filter_le ..).trans right)

theorem hunt_exact_of_capacity {s : Board} {t : Task} {pool : List Endpoint} {cap : Nat}
    (bound : capacity (liveRows t.1 t.2.1).length (liveRows t.1 t.2.2).length ≤ cap) :
    hunt s cap (masks t pool (joints t.1 t.2)) pool = true ↔
      Obstruction s (masks t pool (joints t.1 t.2)) pool := by
  refine ⟨ChoiceCoherent.hunt_sound cap,?_⟩
  rintro ⟨picked,inside,ok,bad⟩
  obtain ⟨few,sub,short,still⟩ := cover_by_endpoints inside bad
  exact hunt_complete_of_short (short.trans bound) (fun _ h => inside (sub h))
    (fun x hx y hy => ok x (sub hx) y (sub hy)) still

theorem hunt_four_exact {s : Board} {t : Task} {pool : List Endpoint}
    (left : t.2.1.2.length ≤ 3) (right : t.2.2.2.length ≤ 3) :
    hunt s 4 (masks t pool (joints t.1 t.2)) pool = true ↔
      Obstruction s (masks t pool (joints t.1 t.2)) pool :=
  hunt_exact_of_capacity (ternary_capacity left right)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceEndpointCover
