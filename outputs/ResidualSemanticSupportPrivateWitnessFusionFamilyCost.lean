import ResidualSemanticSupportPrivateWitnessFusionHistoryCache
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (Factor Board encNames encFactor encBoard)
open PairProjectionSupport (masks masks_capture masks_count)

set_option maxHeartbeats 2300000
set_option maxRecDepth 18500

def positive (s : Names) : Clause Nat := s.map (·,true)

def uniform (k : Nat) (s : Names) : Prop := ∀ v ∈ s,(encNat v).length = k

theorem positive_scope {s : Names} (unique : s.Nodup) : (Join.rowFactor (positive s)).1 = s := by
  change (((s.map (·,true)).map Prod.fst).dedup) = s
  rw [List.map_map]
  change (s.map id).dedup = s
  rw [List.map_id,unique.dedup]

theorem positive3_data {a b c : Nat} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    Join.rowFactor (positive [a,b,c]) =
      ([a,b,c],[[c],[b],[b,c],[a],[a,c],[a,b],[a,b,c]]) := by
  have unique : ([a,b,c] : Names).Nodup := by simp [h₁,h₂,h₃]
  have scope : Join.rowScope (positive [a,b,c]) = [a,b,c] := positive_scope unique
  simp only [Join.rowFactor,scope]
  simp [masks,positive,Clause.eval,Literal.eval]

theorem names_length (s : Names) {k : Nat} (same : uniform k s) :
    (encNames s).length = (2*k+1)*s.length := by
  induction s with
  | nil => rfl
  | cons v tail ih =>
    have on := same v List.mem_cons_self
    have next := ih (fun w hw => same w (List.mem_cons_of_mem _ hw))
    change (encList encNat (v :: tail)).length = _
    simp only [encList_cons,List.length_append,length_frame,on,List.length_cons,Nat.mul_succ]
    change 2*k+1 + (encNames tail).length = _
    rw [next,Nat.add_comm]

theorem positive3_length {s : Names} {k : Nat} (sz : s.length = 3) (unique : s.Nodup)
    (width : uniform k s) : (encFactor (Join.rowFactor (positive s))).length = 30*(2*k+1)+8 := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, s = [a,b,c] := by
    rcases s with _ | ⟨a,s⟩
    · simp at sz
    rcases s with _ | ⟨b,s⟩
    · simp at sz
    rcases s with _ | ⟨c,s⟩
    · simp at sz
    have empty : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at sz; omega)
    subst s
    exact ⟨a,b,c,rfl⟩
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
  have ac : a ≠ c := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
  have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (by simp [eq])
  have wa := width a (by simp)
  have wb := width b (by simp)
  have wc := width c (by simp)
  rw [positive3_data ab ac bc]
  change (encPair encNames (encList encNames) _).length = _
  rw [length_encPair]
  simp only [Join.encNames,length_encList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wa,wb,wc]
  omega

theorem masks_subset {n : Nat} {s row : Names} (h : row ∈ masks n s) :
    row.Sublist s := by
  induction n generalizing s row with
  | zero =>
    have eq : row = [] := by simpa [masks] using h
    subst row
    exact List.nil_sublist _
  | succ n ih =>
    cases s with
    | nil =>
      have eq : row = [] := by simpa [masks] using h
      subst row
      exact List.Sublist.slnil
    | cons a tail =>
      simp only [masks,List.mem_append,List.mem_map] at h
      rcases h with low | ⟨w,hw,rfl⟩
      · exact (ih low).cons a
      · exact (ih hw).cons_cons a

theorem masks_unique (n : Nat) (s : Names) (h : s.Nodup) : (masks n s).Nodup := by
  induction n generalizing s with
  | zero => simp [masks]
  | succ n ih =>
    cases s with
    | nil => simp [masks]
    | cons a tail =>
      obtain ⟨off,nt⟩ := List.nodup_cons.mp h
      have before := ih tail nt
      change ((masks n tail) ++ (masks n tail).map (a :: ·)).Nodup
      refine before.append (before.map List.cons_injective) ?_
      intro w hw other
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp other
      exact off ((masks_subset hw).subset List.mem_cons_self)

private theorem enc_cons {α : Type} (enc : α ↪ List Bool) (a : α) (as : List α) :
    (encList enc (a :: as)).length = 2*(enc a).length+1+(encList enc as).length := by
  simp only [encList_cons,List.length_append,length_frame]

private theorem enc_append {α : Type} (enc : α ↪ List Bool) (a b : List α) :
    (encList enc (a ++ b)).length = (encList enc a).length+(encList enc b).length := by
  rw [length_encList enc (a ++ b),length_encList enc a,length_encList enc b,List.map_append,List.sum_append]

private theorem prepend_rows_cost (a : Nat) (ws : List Names) :
    (encList encNames (ws.map (a :: ·))).length =
      (encList encNames ws).length + (2*(2*(encNat a).length+1))*ws.length := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    rw [List.map_cons,enc_cons encNames (a :: w),enc_cons encNames w,ih,List.length_cons,Nat.mul_succ]
    have row : (encNames (a :: w)).length = 2*(encNat a).length+1+(encNames w).length := enc_cons encNat a w
    rw [row]
    ring

theorem masks_size_uniform (s : Names) {k : Nat} (width : uniform k s) :
    (encList encNames (masks s.length s)).length = (s.length*(2*k+1)+1)*2^s.length := by
  induction s with
  | nil => simp [masks,Join.encNames,encList_nil]
  | cons a tail ih =>
    have same := ih (fun v hv => width v (List.mem_cons_of_mem _ hv))
    have wa := width a List.mem_cons_self
    change (encList encNames (masks tail.length tail ++ (masks tail.length tail).map (a :: ·))).length = _
    rw [enc_append,prepend_rows_cost,same,wa,masks_count,min_self,
      List.length_cons,pow_succ]
    ring

theorem list_cost_inclusion {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    {xs ys : List α} (unique : xs.Nodup) (contained : xs ⊆ ys) :
    (encList enc xs).length ≤ (encList enc ys).length := by
  obtain ⟨middle,eq,sub⟩ := List.subperm_of_subset unique contained
  have len : (encList enc xs).length = (encList enc middle).length := by
    rw [length_encList enc xs,length_encList enc middle]
    exact (eq.map (fun a : α => 2*(enc a).length+1)).sum_eq.symm
  rw [len]
  exact length_encList_sublist enc sub

private theorem projection_size {scope row : Names} (unique : scope.Nodup) :
    (encNames (scope.filter row.contains)).length ≤ (encNames row).length := by
  apply list_cost_inclusion encNat (unique.filter _)
  intro v hv
  exact List.contains_iff_mem.mp (List.mem_filter.mp hv).2

theorem project_rows_size (scope : Names) (unique : scope.Nodup) (rows : List Names) :
    (encList encNames (rows.map fun w => scope.filter w.contains)).length ≤ (encList encNames rows).length := by
  rw [length_encList encNames (rows.map _),length_encList encNames rows,List.map_map]
  apply List.sum_le_sum
  intro w _
  simpa only [Function.comp_apply] using
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (projection_size (row := w) unique)) 1

theorem full_projection_lower {scope privateNames : Names} {f : Factor} {k : Nat}
    (hScope : f.1 = scope) (privateIncl : privateNames ⊆ scope) (unique : privateNames.Nodup)
    (width : uniform k privateNames)
    (complete : ∀ row ∈ masks privateNames.length privateNames,
      Holds (fun v => row.contains v || !privateNames.contains v) f) :
    (privateNames.length*(2*k+1)+1)*2^privateNames.length ≤ (encList encNames f.2).length := by
  rw [← masks_size_uniform privateNames width]
  have sub : masks privateNames.length privateNames ⊆ f.2.map (fun row => privateNames.filter row.contains) := by
    intro row hr
    obtain ⟨w,hw,agrees⟩ := complete row hr
    have equivalent : privateNames.filter w.contains = privateNames.filter row.contains := by
      apply List.filter_congr
      intro v hv
      have h := agrees v (hScope.symm ▸ privateIncl hv)
      simpa only [List.contains_iff_mem.mpr hv,Bool.not_true,Bool.or_false] using h.symm
    have exactRow := reconstruct (masks_subset hr) unique
    exact List.mem_map.mpr ⟨w,hw,equivalent.trans exactRow⟩
  exact (list_cost_inclusion encNames (masks_unique _ _ unique) sub).trans
    (project_rows_size privateNames unique f.2)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family
