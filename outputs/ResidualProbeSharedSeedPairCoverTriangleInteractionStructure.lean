import ResidualProbeSharedSeedPairCoverTriangleInteraction

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction

open Pivot (Exact drop)

theorem triangle_integer_price (i : Nat) : minimumCost (triangle i) = 2 := by
  have card : (vertices (triangle i)).toFinset.card = 3 := (congrArg Finset.card (triangle_names i)).trans (private_names_card i)
  have active : (vertices (triangle i)).length = 3 := (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm.trans card
  simp [minimumCost,capped_price_value (triangle_exact i),active]

private theorem three_members {s : Finset Nat} {a b c : Nat}
    (aS : a ∈ s) (bS : b ∈ s) (cS : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ s.card := by
  have sub : ({a,b,c} : Finset Nat) ⊆ s := by simp [Finset.insert_subset_iff,aS,bS,cS]
  simpa [Finset.card_insert_of_notMem,ab,ac,bc] using Finset.card_le_card sub

theorem triangle_doubled_price (i : Nat) : relaxation (triangle i) = 3 := by
  have upperCover : edgeCover (lifted (triangle i)) (packed (privateNames i) ∅) := by
    apply packed_cover.mpr
    intro e he
    have both {x : Nat} (atEnd : x = e.1 ∨ x = e.2) : x ∈ privateNames i := by
      rw [← triangle_names]
      exact List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,atEnd⟩)
    exact ⟨.inl (both (.inl rfl)),.inl (both (.inr rfl))⟩
  have upper := (relaxation_exact (triangle i)).2 _ upperCover
  rw [packed_card,private_names_card,Finset.card_empty,Nat.add_zero] at upper
  obtain ⟨s,_,hit,card⟩ := (relaxation_exact (triangle i)).1
  have copy (a b : Nat) (used : (slot i a,slot i b) ∈ triangle i) :
      leftCopy (slot i a) ∈ s ∨ rightCopy (slot i b) ∈ s := by
    apply hit (leftCopy (slot i a),rightCopy (slot i b))
    exact List.mem_flatMap.mpr ⟨_,used,by simp⟩
  have ab := copy 1 2 (by simp [triangle])
  have bc := copy 2 3 (by simp [triangle])
  have ca := copy 3 1 (by simp [triangle])
  have lower : 3 ≤ s.card := by
    rcases ab with a | a <;> rcases bc with b | b <;> rcases ca with c | c <;>
      apply three_members a b c <;> simp only [leftCopy,rightCopy,slot] <;> omega
  omega

theorem triangle_gap_one (i : Nat) : gap (triangle i) = 1 := by
  simp [gap,triangle_integer_price,triangle_doubled_price]

def boundary (ws : List Wire) : List Nat := (vertices (ws.map Prod.snd)).map home

def triangleParts (i : Nat) (ws : List Wire) : List Edges :=
  (ws.zipIdx i).map fun p => triangle p.2

theorem triangle_parts_cons (i : Nat) (w : Wire) (ws : List Wire) :
    triangleParts i (w::ws) = triangle i::triangleParts (i+1) ws := by
  simp [triangleParts,List.zipIdx_cons]

theorem triangle_parts_count (i : Nat) (ws : List Wire) :
    (triangleParts i ws).length = ws.length := by simp [triangleParts]

theorem parts_all_triangles (i : Nat) (ws : List Wire) :
    ∀ p ∈ triangleParts i ws, ∃ j, p = triangle j := by
  intro p hp
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨w.2,rfl⟩

theorem triangle_parts_disjoint (i : Nat) (ws : List Wire) :
    (triangleParts i ws).Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset := by
  induction ws generalizing i with
  | nil => simp [triangleParts]
  | cons w tail ih =>
    rw [triangle_parts_cons,List.pairwise_cons]
    refine ⟨?_,ih (i+1)⟩
    intro p hp
    obtain ⟨entry,he,rfl⟩ := List.mem_map.mp hp
    have later : i < entry.2 := List.le_snd_of_mem_zipIdx he
    rw [triangle_names,triangle_names]
    refine Finset.disjoint_left.mpr fun x first last => ?_
    simp only [privateNames,Finset.mem_insert,Finset.mem_singleton] at first last
    rcases first with a | a | a <;> rcases last with b | b | b <;>
      unfold slot at a b <;> omega

private theorem drop_given_homes (i : Nat) (ws : List Wire) (names : List Nat)
    (onlyHomes : ∀ x ∈ names, ∃ y, x = home y)
    (hasHomes : ∀ w ∈ ws, home w.2.1 ∈ names ∧ home w.2.2 ∈ names) :
    drop (graphFrom i ws) names = (triangleParts i ws).flatten := by
  have away {j lane : Nat} (lo : 1 ≤ lane) (hi : lane ≤ 3) : slot j lane ∉ names := by
    intro marked
    obtain ⟨y,eq⟩ := onlyHomes _ marked
    unfold home slot at eq
    omega
  induction ws generalizing i with
  | nil => rfl
  | cons w tail ih =>
    have ends := hasHomes w (by simp)
    rw [graph_cons,triangle_parts_cons,List.flatten_cons]
    have tailDrop := ih (i+1) (fun w hw => hasHomes w (List.mem_cons_of_mem _ hw))
    have appendDrop (a b : Edges) : drop (a++b) names = drop a names++drop b names := List.filter_append a b
    rw [appendDrop,tailDrop]
    have stays (lane : Nat) (span : lane = 1 ∨ lane = 2 ∨ lane = 3) : names.contains (slot i lane) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact away (by omega) (by omega) (List.contains_iff_mem.mp yes)
    simp only [block,triangle,drop,List.filter_append,List.filter_cons,List.filter_nil,stays 1 (.inl rfl),
      stays 2 (.inr (.inl rfl)),stays 3 (.inr (.inr rfl)),List.contains_iff_mem.mpr ends.1,
      List.contains_iff_mem.mpr ends.2,Bool.false_or,Bool.true_or,Bool.not_true,Bool.not_false,
      ite_true,Bool.false_eq_true,ite_false,List.append_nil]

theorem delete_boundary (i : Nat) (ws : List Wire) :
    drop (graphFrom i ws) (boundary ws) = (triangleParts i ws).flatten := by
  apply drop_given_homes
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,rfl⟩
  · intro w hw
    have edge := List.mem_map_of_mem (f := Prod.snd) hw
    exact ⟨List.mem_map_of_mem (vertices_iff.mpr ⟨w.2,edge,.inl rfl⟩),
      List.mem_map_of_mem (vertices_iff.mpr ⟨w.2,edge,.inr rfl⟩)⟩

theorem boundary_independent (i : Nat) (ws : List Wire) :
    ∀ e ∈ graphFrom i ws, e.1 ∉ boundary ws ∨ e.2 ∉ boundary ws := by
  have away {j lane : Nat} (lo : 1 ≤ lane) (hi : lane ≤ 3) : slot j lane ∉ boundary ws := by
    intro listed
    obtain ⟨y,_,eq⟩ := List.mem_map.mp listed
    unfold home slot at eq
    omega
  intro e he
  obtain ⟨p,_,used⟩ := List.mem_flatMap.mp he
  simp only [block,triangle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with ((rfl | rfl | rfl) | rfl | rfl | rfl)
  all_goals
    apply Or.inr
    first | exact away (by decide) (by decide) | cases p.1.1 <;> exact away (by decide) (by decide)

theorem boundary_floor_exact (i : Nat) (ws : List Wire) :
    Exact (drop (graphFrom i ws) (boundary ws)) (2*ws.length) := by
  rw [delete_boundary]
  have indexed := exact_sum_parts (triangleParts i ws) (fun _ => 2) (triangle_parts_disjoint i ws)
    (fun p hp => by obtain ⟨j,rfl⟩ := parts_all_triangles i ws p hp; exact triangle_exact j)
  simpa [List.map_const',List.sum_replicate,triangle_parts_count,Nat.mul_comm] using indexed

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.TriangleInteraction
