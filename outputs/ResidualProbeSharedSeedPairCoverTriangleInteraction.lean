import ResidualProbeSharedSeedPairDoubleCoverCutNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction

open Pivot (Exact drop drop_iff)

abbrev Wire := Bool × (Nat × Nat)

def home (x : Nat) : Nat := 4*x

def slot (i lane : Nat) : Nat := 4*i+lane

def triangle (i : Nat) : Edges :=
  [(slot i 1,slot i 2),(slot i 2,slot i 3),(slot i 3,slot i 1)]

def privateNames (i : Nat) : Finset Nat := {slot i 1,slot i 2,slot i 3}

def block (i : Nat) (w : Wire) : Edges :=
  triangle i ++ [(home w.2.1,slot i 1),(home w.2.1,slot i 2),
    (home w.2.2,slot i (if w.1 then 3 else 1))]

def graphFrom (i : Nat) (ws : List Wire) : Edges :=
  (ws.zipIdx i).flatMap fun p => block p.2 p.1

def core (ws : List Wire) : Edges := (ws.filter Prod.fst).map Prod.snd

theorem graph_cons (i : Nat) (w : Wire) (ws : List Wire) :
    graphFrom i (w::ws) = block i w++graphFrom (i+1) ws := by
  simp [graphFrom,List.zipIdx_cons]

theorem graph_length (i : Nat) (ws : List Wire) : (graphFrom i ws).length = 6*ws.length := by
  induction ws generalizing i with
  | nil => rfl
  | cons w tail ih =>
    simp [graph_cons,block,triangle,ih,Nat.mul_succ,Nat.add_comm]
    omega

theorem home_not_private (i x : Nat) : home x ∉ privateNames i := by
  simp only [privateNames,Finset.mem_insert,Finset.mem_singleton]
  unfold home slot
  omega

theorem slot_mem_private {i lane : Nat} (lo : 1 ≤ lane) (hi : lane ≤ 3) : slot i lane ∈ privateNames i := by
  interval_cases lane <;> simp [privateNames]

theorem private_names_card (i : Nat) : (privateNames i).card = 3 := by
  have a : slot i 1 ≠ slot i 2 := by unfold slot; omega
  have b : slot i 1 ≠ slot i 3 := by unfold slot; omega
  have c : slot i 2 ≠ slot i 3 := by unfold slot; omega
  simp [privateNames,Finset.card_insert_of_notMem,a,b,c]

theorem triangle_names (i : Nat) : (vertices (triangle i)).toFinset = privateNames i := by
  ext x
  simp only [List.mem_toFinset,vertices_iff,triangle,List.mem_cons,List.not_mem_nil,or_false,
    privateNames,Finset.mem_insert,Finset.mem_singleton]
  aesop

theorem triangle_pair_lower {i : Nat} {s : Finset Nat} (hit : edgeCover (triangle i) s) :
    2 ≤ (s ∩ privateNames i).card := by
  have pair {a b : Nat} (a1 : 1 ≤ a) (a3 : a ≤ 3) (b1 : 1 ≤ b) (b3 : b ≤ 3)
      (apart : a ≠ b) (ha : slot i a ∈ s) (hb : slot i b ∈ s) : 2 ≤ (s ∩ privateNames i).card := by
    have subset : ({slot i a,slot i b} : Finset Nat) ⊆ s ∩ privateNames i := by
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨ha,slot_mem_private a1 a3⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hb,slot_mem_private b1 b3⟩)⟩
    have ne : slot i a ≠ slot i b := by unfold slot; omega
    simpa [Finset.card_insert_of_notMem,ne] using Finset.card_le_card subset
  have first := hit (slot i 1,slot i 2) (by simp [triangle])
  have middle := hit (slot i 2,slot i 3) (by simp [triangle])
  have last := hit (slot i 3,slot i 1) (by simp [triangle])
  rcases first with a | b
  · exact middle.elim (fun b => pair (by decide) (by decide) (by decide) (by decide) (by decide) a b)
      (fun c => pair (by decide) (by decide) (by decide) (by decide) (by decide) a c)
  · exact last.elim (fun c => pair (by decide) (by decide) (by decide) (by decide) (by decide) b c)
      (fun a => pair (by decide) (by decide) (by decide) (by decide) (by decide) b a)

theorem triangle_exact (i : Nat) : Exact (triangle i) 2 := by
  have apart : slot i 1 ≠ slot i 2 := by unfold slot; omega
  refine ⟨⟨{slot i 1,slot i 2},?_,?_,by simp [Finset.card_insert_of_notMem,apart]⟩,?_⟩
  · rw [triangle_names]
    simp [Finset.insert_subset_iff,privateNames]
  · intro e he
    simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> simp
  · intro s hs
    exact (triangle_pair_lower hs).trans (Finset.card_le_card Finset.inter_subset_left)

theorem full_block_required {i : Nat} {w : Wire} {s : Finset Nat} (hot : w.1 = true)
    (hit : edgeCover (block i w) s) (left : home w.2.1 ∉ s) (right : home w.2.2 ∉ s) :
    3 ≤ (s ∩ privateNames i).card := by
  have a := (hit (home w.2.1,slot i 1) (by simp [block])).resolve_left left
  have b := (hit (home w.2.1,slot i 2) (by simp [block])).resolve_left left
  have c := (hit (home w.2.2,slot i 3) (by simp [block,hot])).resolve_left right
  have paid : privateNames i ⊆ s ∩ privateNames i := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨?_,hx⟩
    simp only [privateNames,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  exact (private_names_card i).symm.trans_le (Finset.card_le_card paid)

def blockPrice (w : Wire) (left right : Bool) : Nat :=
  if w.1 && !left && !right then 3 else 2

def chosenFill (i : Nat) (w : Wire) (left right : Bool) : Finset Nat :=
  if w.1 then
    if left then {slot i 1,slot i 3}
    else if right then {slot i 1,slot i 2} else privateNames i
  else {slot i 1,slot i 2}

theorem fill_price (i : Nat) (w : Wire) (left right : Bool) :
    (chosenFill i w left right).card = blockPrice w left right := by
  have a : slot i 1 ≠ slot i 2 := by unfold slot; omega
  have b : slot i 1 ≠ slot i 3 := by unfold slot; omega
  cases hot : w.1 <;> cases left <;> cases right <;>
    simp [chosenFill,blockPrice,hot,private_names_card,Finset.card_insert_of_notMem,a,b]

theorem fill_scoped (i : Nat) (w : Wire) (left right : Bool) :
    chosenFill i w left right ⊆ privateNames i := by
  cases hot : w.1 <;> cases left <;> cases right <;>
    simp [chosenFill,hot,Finset.insert_subset_iff,privateNames]

theorem fill_block (i : Nat) (w : Wire) (left right : Bool) (outer : Finset Nat)
    (takeLeft : left = true → home w.2.1 ∈ outer)
    (takeRight : right = true → home w.2.2 ∈ outer) :
    edgeCover (block i w) (outer ∪ chosenFill i w left right) := by
  intro row hr
  cases hot : w.1 <;> cases left <;> cases right <;>
    simp only [block,triangle,hot,ite_true,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  all_goals
    rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl)
    all_goals
      simp [chosenFill,hot,privateNames,takeLeft,takeRight]

theorem block_price_lower {i : Nat} {w : Wire} {s : Finset Nat} (hit : edgeCover (block i w) s) :
    blockPrice w (decide (home w.2.1 ∈ s)) (decide (home w.2.2 ∈ s)) ≤ (s ∩ privateNames i).card := by
  have base := triangle_pair_lower (fun e he => hit e (List.mem_append_left _ he))
  by_cases hot : w.1 = true
  · by_cases first : home w.2.1 ∈ s <;> by_cases second : home w.2.2 ∈ s
    all_goals simp only [blockPrice,hot,first,second,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.true_and,Bool.false_and,Bool.and_false,ite_true,Bool.false_eq_true,ite_false]
    all_goals first | exact base | exact full_block_required hot hit first second
  · have cold : w.1 = false := Bool.eq_false_iff.mpr hot
    simpa [blockPrice,cold] using base

private theorem later_slot_away {i j lane : Nat} (later : i < j) (lo : 1 ≤ lane) (hi : lane ≤ 3) :
    slot j lane ∉ privateNames i := by
  simp only [privateNames,Finset.mem_insert,Finset.mem_singleton]
  unfold slot
  omega

theorem later_edges_away {i : Nat} {ws : List Wire} {e : Nat × Nat} (seen : e ∈ graphFrom (i+1) ws) :
    e.1 ∉ privateNames i ∧ e.2 ∉ privateNames i := by
  obtain ⟨p,hp,uses⟩ := List.mem_flatMap.mp seen
  have later : i < p.2 := List.le_snd_of_mem_zipIdx hp
  simp only [block,triangle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at uses
  rcases uses with ((rfl | rfl | rfl) | rfl | rfl | rfl)
  all_goals
    constructor
    all_goals first
      | exact home_not_private _ _
      | exact later_slot_away later (by decide) (by decide)
      | cases p.1.1 <;> exact later_slot_away later (by decide) (by decide)

theorem core_cons (w : Wire) (ws : List Wire) :
    core (w::ws) = if w.1 then w.2::core ws else core ws := by
  cases hot : w.1 <;> simp [core,hot]

theorem extend_cover {ws : List Wire} {s : Finset Nat} (hit : edgeCover (core ws) s) (i : Nat) :
    ∃ t : Finset Nat, edgeCover (graphFrom i ws) t ∧ (∀ x ∈ s, home x ∈ t) ∧ t.card ≤ s.card+2*ws.length := by
  induction ws generalizing i with
  | nil => exact ⟨s.image home,by simp [graphFrom,edgeCover],fun x hx => Finset.mem_image_of_mem _ hx,
      by simpa using (Finset.card_image_le (s := s) (f := home))⟩
  | cons w tail ih =>
    have keep : core tail ⊆ core (w::tail) := by
      intro e he
      rw [core_cons]
      split
      · exact List.mem_cons_of_mem _ he
      · exact he
    obtain ⟨t,covers,known,cap⟩ := ih (fun e he => hit e (keep he)) (i+1)
    let left := decide (w.2.1 ∈ s)
    let right := decide (w.2.2 ∈ s)
    let fill := chosenFill i w left right
    have budget : blockPrice w left right = 2 := by
      by_cases hot : w.1 = true
      · have edge := hit w.2 (by simp [core_cons,hot])
        rcases edge with l | r
        · simp [blockPrice,left,l]
        · simp [blockPrice,right,r]
      · have cold : w.1 = false := Bool.eq_false_iff.mpr hot
        simp [blockPrice,cold]
    have filled := fill_block i w left right t (fun h => known _ (of_decide_eq_true h))
      (fun h => known _ (of_decide_eq_true h))
    have fees : fill.card = 2 := (fill_price i w left right).trans budget
    refine ⟨t∪fill,?_,fun x hx => Finset.mem_union_left _ (known x hx),?_⟩
    · rw [graph_cons]
      intro e he
      rcases List.mem_append.mp he with first | later
      · exact filled e first
      · exact (covers e later).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · have sum := Finset.card_union_le t fill
      simp only [List.length_cons]
      omega

theorem repair_cover {ws : List Wire} {s : Finset Nat} {i : Nat} (hit : edgeCover (graphFrom i ws) s) :
    ∃ t : Finset Nat, edgeCover (core ws) t ∧
      (∀ x, home x ∈ s → x ∈ t) ∧ t.card+2*ws.length ≤ s.card := by
  induction ws generalizing s i with
  | nil =>
    refine ⟨s.image (fun n => n/4),by simp [core,edgeCover],?_,?_⟩
    · intro x hx
      exact Finset.mem_image.mpr ⟨home x,hx,by unfold home; omega⟩
    · simpa using (Finset.card_image_le (s := s) (f := fun n => n/4))
  | cons w tail ih =>
    rw [graph_cons] at hit
    have firstHit : edgeCover (block i w) s := fun e he => hit e (List.mem_append_left _ he)
    let rest := s \ privateNames i
    have tailHit : edgeCover (graphFrom (i+1) tail) rest := by
      intro e he
      obtain ⟨left,right⟩ := later_edges_away he
      exact (hit e (List.mem_append_right _ he)).imp (fun p => Finset.mem_sdiff.mpr ⟨p,left⟩)
        (fun p => Finset.mem_sdiff.mpr ⟨p,right⟩)
    obtain ⟨t,kept,known,cap⟩ := ih tailHit
    have homes (x : Nat) (hx : home x ∈ s) : x ∈ t :=
      known x (Finset.mem_sdiff.mpr ⟨hx,home_not_private _ _⟩)
    have card : rest.card+(s∩privateNames i).card = s.card := Finset.card_sdiff_add_card_inter ..
    have base := triangle_pair_lower (fun e he => firstHit e (List.mem_append_left _ he))
    rw [core_cons]
    by_cases hot : w.1 = true
    · rw [ite_eq_left hot]
      by_cases fits : w.2.1 ∈ t ∨ w.2.2 ∈ t
      · refine ⟨t,?_,homes,?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | tailUse
          · exact fits
          · exact kept e tailUse
        · simp only [List.length_cons]
          omega
      · have extra := full_block_required hot firstHit (fun hx => fits (.inl (homes _ hx)))
          (fun hx => fits (.inr (homes _ hx)))
        refine ⟨insert w.2.1 t,?_,fun x hx => Finset.mem_insert_of_mem (homes x hx),?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | tailUse
          · exact .inl (Finset.mem_insert_self ..)
          · exact (kept e tailUse).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
        · have step := Finset.card_insert_le w.2.1 t
          simp only [List.length_cons]
          omega
    · rw [ite_eq_right hot]
      refine ⟨t,kept,homes,?_⟩
      simp only [List.length_cons]
      omega

theorem graph_budget_exact (i : Nat) (ws : List Wire) (k : Nat) :
    Tie.FixedPoint.within (graphFrom i ws,k+2*ws.length) ↔ Tie.FixedPoint.within (core ws,k) := by
  constructor
  · rintro ⟨s,cover,budget⟩
    obtain ⟨t,hit,_,cost⟩ := repair_cover cover
    exact ⟨t,hit,by dsimp only at budget; omega⟩
  · rintro ⟨s,cover,budget⟩
    obtain ⟨t,hit,_,cost⟩ := extend_cover cover i
    exact ⟨t,hit,by dsimp only at budget ⊢; omega⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction
