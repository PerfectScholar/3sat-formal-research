import ResidualPhaseNeighbourhoodNative
import Mathlib.Data.List.Perm.Subperm

namespace CanonicalResidual.PhaseJoin.Neighbourhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Rectangle (Cut Pair)

private def cost {α : Type} (w : α → Nat) (xs : List α) : Nat := (xs.map w).sum

private theorem cost_le_sublist {α : Type} (w : α → Nat) {xs ys : List α}
    (h : xs.Sublist ys) : cost w xs ≤ cost w ys := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [cost,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons _ _ ih => simp only [cost,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem cost_le_subperm {α : Type} (w : α → Nat) {xs ys : List α}
    (h : xs.Subperm ys) : cost w xs ≤ cost w ys := by
  obtain ⟨zs,perm,sub⟩ := List.subperm_iff.mp h
  have le := cost_le_sublist w sub
  change (xs.map w).sum ≤ (zs.map w).sum at le
  exact le.trans_eq (perm.map w).sum_eq

private theorem filter_cost_split {α : Type} (test : α → Bool) (w : α → Nat) (xs : List α) :
    cost w (xs.filter test) + cost w (xs.filter fun x => !test x) = cost w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [h,cost] at ih ⊢ <;> omega

private theorem partition_cost {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (w : α → Nat)
    (keys : List β) (uniq : keys.Nodup) (xs : List α) :
    cost (fun k => cost w (xs.filter fun x => key x == k)) keys ≤ cost w xs := by
  induction keys generalizing xs with
  | nil => simp [cost]
  | cons k ks ih =>
    have kNot := (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    let rest := xs.filter fun x => !(key x == k)
    have filterSame (j : β) (hj : j ∈ ks) : (xs.filter fun x => key x == j) =
        rest.filter fun x => key x == j := by
      simp only [rest,List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : key x = j
      · have ne : j ≠ k := fun eq => kNot (eq ▸ hj)
        simp [h,ne]
      · simp [h]
    have tailCost : cost (fun j => cost w (xs.filter fun x => key x == j)) ks =
        cost (fun j => cost w (rest.filter fun x => key x == j)) ks := by
      unfold cost
      exact congrArg List.sum (List.map_congr_left fun j hj => congrArg (cost w) (filterSame j hj))
    have split := filter_cost_split (fun x => key x == k) w xs
    change cost w (xs.filter fun x => key x == k) + cost w rest = cost w xs at split
    have h := ih tail rest
    change cost w (xs.filter fun x => key x == k) +
      cost (fun j => cost w (xs.filter fun x => key x == j)) ks ≤ cost w xs
    rw [tailCost]
    omega

theorem payload_charge (ps : List Pair) (w : CNF Nat → Nat) :
    cost (fun s => cost w (members ps s) + cost w s) (states ps) ≤
      cost (fun p => w p.1 + w p.2) ps := by
  let key (p : Pair) := neighbours ps p.1
  let keep (s : List (CNF Nat)) := ps.filter fun p => key p == s
  have within (s : List (CNF Nat)) (hs : s ∈ states ps) :
      cost w (members ps s) + cost w s ≤ cost (fun p : Pair => w p.1 + w p.2) (keep s) := by
    have left : (members ps s).Subperm ((keep s).map Prod.fst) := by
      apply List.Nodup.subperm ((List.nodup_dedup _).filter _)
      intro l hl
      obtain ⟨inLefts,label⟩ := mem_members.mp hl
      obtain ⟨p,hp,rfl⟩ := Rectangle.mem_lefts.mp inLefts
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr label⟩,rfl⟩
    obtain ⟨l,_,label⟩ := mem_states.mp hs
    have right : s.Subperm ((keep s).map Prod.snd) := by
      apply List.Nodup.subperm (label ▸ (List.nodup_dedup _).filter _)
      intro r hr
      have hp : (l,r) ∈ ps := mem_neighbours.mp (label.symm ▸ hr)
      exact List.mem_map.mpr ⟨(l,r),List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr label⟩,rfl⟩
    have add (xs : List Pair) : cost w (xs.map Prod.fst) + cost w (xs.map Prod.snd) =
        cost (fun p : Pair => w p.1 + w p.2) xs := by
      induction xs with
      | nil => rfl
      | cons p xs ih => simp only [cost,List.map_cons,List.sum_cons] at ih ⊢; omega
    rw [← add (keep s)]
    exact Nat.add_le_add (cost_le_subperm w left) (cost_le_subperm w right)
  have sum_le {ks : List (List (CNF Nat))} (sub : ks ⊆ states ps) :
      cost (fun s => cost w (members ps s) + cost w s) ks ≤
        cost (fun s => cost (fun p : Pair => w p.1 + w p.2) (keep s)) ks := by
    induction ks with
    | nil => exact le_rfl
    | cons s ks ih =>
      have first := within s (sub List.mem_cons_self)
      have next := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [cost,List.map_cons,List.sum_cons] at first next ⊢
      omega
  exact (sum_le (fun _ h => h)).trans (partition_cost key _ _ (List.nodup_dedup _) ps)

private theorem frame_cost {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    (encList enc xs).length = cost (fun x => 2 * (enc x).length + 1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cost,ih,length_frame]

theorem compile_size (p : Cut) :
    (encSplit (compile p)).length ≤ 4 * (encFactor p.1).length + 7 * p.1.2.length := by
  let ps := Rectangle.pairs p
  let weight (f : CNF Nat) := 2 * (encCNF f).length + 1
  have charge := payload_charge ps weight
  have groups (keys : List (List (CNF Nat))) :
      (encGroups (keys.map fun s => (members ps s,s))).length ≤
        4 * cost (fun s => cost weight (members ps s) + cost weight s) keys + 3 * keys.length := by
    induction keys with
    | nil => exact le_rfl
    | cons s tail ih =>
      have a : (encPhases (members ps s)).length = cost weight (members ps s) := frame_cost encCNF _
      have b : (encPhases s).length = cost weight s := frame_cost encCNF _
      simp only [encGroups,List.map_cons,encList_cons,List.length_append,length_frame,length_encPair] at ih ⊢
      rw [a,b]
      simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  have groupSize := groups (states ps)
  have keyBound : (states ps).length ≤ p.1.2.length :=
    (states_le_pairs ps).trans (by simp [ps,Rectangle.pairs])
  have count (fs : List (CNF Nat)) :
      cost (fun q : Pair => weight q.1 + weight q.2) (fs.map (Rectangle.slice p.2)) =
        (encPhases fs).length + fs.length := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      have bits := Rectangle.slice_bits p.2 f
      simp only [weight,cost,List.map_cons,List.sum_cons,encPhases,encList_cons,List.length_append,
        length_frame,List.length_cons] at ih ⊢
      omega
  have source := count p.1.2
  have header := Rectangle.slice_bits p.2 p.1.1
  change (encPair encPairCNF encGroups
      (Rectangle.slice p.2 p.1.1,(states ps).map fun s => (members ps s,s))).length ≤ _
  simp only [encPairCNF,encFactor,length_encPair]
  change cost (fun q : Pair => weight q.1 + weight q.2) ps =
    (encList encCNF (p.1.2)).length + p.1.2.length at source
  omega

end CanonicalResidual.PhaseJoin.Neighbourhood

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.compile_size
