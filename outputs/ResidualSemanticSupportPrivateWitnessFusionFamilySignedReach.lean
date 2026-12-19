import ResidualSemanticSupportPrivateWitnessFusionFamilyDefault
import ResidualSemanticSupportPrivateWitnessFusionFamilySignedInput

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed

open Turing.MultiTapeTM
open Join (encFactor)
open TwoTerminal (Names)

set_option maxHeartbeats 2600000
set_option maxRecDepth 18500

def root (n : Nat) : State := initial (Sparse.run (Join.fromCNF (input n)))
def cell (n r : Nat) : Cell := (Join.rowFactor (clause n r),r)
def job (n i : Nat) : Job := (cell n (4*i+2),cell n (4*i+3))
def selected {n : Nat} (flags : Fin n → Bool) : List Job :=
  ((List.finRange n).filter flags).map (fun i => job n i.val)

theorem root_indexed (n : Nat) : root n = (List.range (4*n)).map (cell n) := by
  rw [root,source_fixed]
  simp only [initial,Join.fromCNF,input,List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro k _ _
  simp [List.getElem_zipIdx,cell,Function.comp_def]

theorem cell_scope (n r : Nat) : (cell n r).1.1 = scope n r := by
  have nd : (names (clause n r)).Nodup := by rw [clause_names]; exact scope_nodup n r
  exact (row_scope nd).trans (clause_names n r)

private theorem root_has {n r : Nat} (h : r < 4*n) : cell n r ∈ root n := by
  rw [root_indexed]
  exact List.mem_map_of_mem (List.mem_range.mpr h)

private theorem root_find {n : Nat} {c : Cell} (h : c ∈ root n) :
    c.2 < 4*n ∧ c = cell n c.2 := by
  rw [root_indexed] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_range.mp hi,rfl⟩

private theorem job_live {n i : Nat} (h : i < n) : Live (root n) (job n i) := by
  exact ⟨root_has (by omega),root_has (by omega),(by change 4*i+2 ≠ 4*i+3; omega)⟩

theorem job_candidate (n i : Nat) : candidate (job n i) = true := by
  have hit : privateWire n i ∈ Sparse.shared (job n i).1.1 (job n i).2.1 := by
    apply Sparse.mem_shared.mpr
    have h₂ : (4*i+2)/4=i ∧ (4*i+2)%4=2 := by omega
    have h₃ : (4*i+3)/4=i ∧ (4*i+3)%4=3 := by omega
    change privateWire n i ∈ (cell n (4*i+2)).1.1 ∧ privateWire n i ∈ (cell n (4*i+3)).1.1
    simp only [cell_scope,privateWire,mem_scope_label,h₂.1,h₂.2,h₃.1,h₃.2]
    simp [codes]
  have part : (Sparse.shared (job n i).1.1 (job n i).2.1).isEmpty = false := by
    cases he : Sparse.shared (job n i).1.1 (job n i).2.1
    · simp [he] at hit
    · rfl
  have ordered : (job n i).1.2 < (job n i).2.2 := by change 4*i+2 < 4*i+3; omega
  simp [candidate,ordered,part]

private theorem selected_named {n : Nat} {flags : Fin n → Bool} {p : Job} (h : p ∈ selected flags) :
    ∃ i : Fin n, flags i = true ∧ p = job n i.val := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
  exact ⟨i,(List.mem_filter.mp hi).2,eq.symm⟩

private theorem named_selected {n : Nat} {flags : Fin n → Bool} {i : Fin n} (h : flags i = true) :
    job n i.val ∈ selected flags :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,h⟩,rfl⟩

theorem selected_ready {n : Nat} (flags : Fin n → Bool) : Ready (root n) (root n) (selected flags) := by
  refine ⟨initial_keyed _,List.pairwise_map.mpr ((List.nodup_finRange n).filter flags |>.imp ?_),?_⟩
  · intro i j different
    have distinct : i.val ≠ j.val := fun h => different (Fin.ext h)
    change (4*j.val+2 ≠ 4*i.val+2) ∧ (4*j.val+2 ≠ 4*i.val+3) ∧
      (4*j.val+3 ≠ 4*i.val+2) ∧ (4*j.val+3 ≠ 4*i.val+3)
    omega
  · intro p live
    obtain ⟨i,_,rfl⟩ := selected_named live
    exact ⟨job_live i.isLt,rfl⟩

theorem same_frontier_members {n i v : Nat} :
    v ∈ frontier (root n) (job n i) ↔ v ∈ frontier (Family.root n) (Family.job n i) := by
  have onL : (job n i).1.1.1 = (Family.job n i).1.1.1 :=
    (cell_scope n (4*i+2)).trans (Family.cell_scope n (4*i+2)).symm
  have onR : (job n i).2.1.1 = (Family.job n i).2.1.1 :=
    (cell_scope n (4*i+3)).trans (Family.cell_scope n (4*i+3)).symm
  have restIff : (∃ t ∈ rest (root n) (job n i),v ∈ t.1.1) ↔
      (∃ t ∈ rest (Family.root n) (Family.job n i),v ∈ t.1.1) := by
    constructor
    · rintro ⟨t,ht,hv⟩
      obtain ⟨present,left,right⟩ := mem_rest.mp ht
      obtain ⟨bound,eq⟩ := root_find present
      have live : Family.cell n t.2 ∈ Family.root n := by
        rw [Family.root_state,initial]
        apply List.mem_zipIdx_iff_getElem?.mpr
        rw [Family.board_eq,scopes,List.map_map,List.getElem?_map,List.getElem?_range]
        · simp [Function.comp_def,Family.cell]
        · exact bound
      rw [eq,cell_scope] at hv
      exact ⟨Family.cell n t.2,mem_rest.mpr ⟨live,left,right⟩,(Family.cell_scope n t.2).symm ▸ hv⟩
    · rintro ⟨t,ht,hv⟩
      obtain ⟨present,left,right⟩ := mem_rest.mp ht
      obtain ⟨bound,eq⟩ := Family.root_find present
      rw [eq,Family.cell_scope] at hv
      exact ⟨cell n t.2,mem_rest.mpr ⟨root_has bound,left,right⟩,(cell_scope n t.2).symm ▸ hv⟩
  simp only [mem_frontier,onL,onR,restIff]

private theorem four (n i : Nat) : (frontier (root n) (job n i)).length ≤ 4 := by
  have unique : (frontier (root n) (job n i)).Nodup := (summary_clean (root n) (job n i)).1
  have included : frontier (root n) (job n i) ⊆ frontier (Family.root n) (Family.job n i) :=
    fun _ h => same_frontier_members.mp h
  exact (unique.length_le_of_subset included).trans (frontier_four n i)

private theorem weight_bound {n i : Nat} (live : i < n) :
    weight (summary (root n) (job n i)) ≤ 4*(96*(2*width n+1)+35) := by
  have names : uniform (width n) (frontier (root n) (job n i)) := by
    intro v h
    rcases (mem_frontier.mp h).1 with l | r
    · change v ∈ (cell n (4*i+2)).1.1 at l
      rw [cell_scope] at l
      exact scope_uniform (by omega) v l
    · change v ∈ (cell n (4*i+3)).1.1 at r
      rw [cell_scope] at r
      exact scope_uniform (by omega) v r
  have bound := four_port_cost (four n i) names
  have index : (summary (root n) (job n i)).2 = 4*i+2 := rfl
  rw [weight,length_encPair,index,encUnary_apply,List.length_replicate]
  unfold width exponent at *
  omega

private theorem root_min_bits (n : Nat) : 4*n*(96*(2*width n+1)+35) ≤ bits (root n) := by
  rw [bits,length_encList]
  calc
    _ = ((root n).map fun _ => 96*(2*width n+1)+35).sum := by
      simp [List.map_const',List.sum_replicate,root_indexed,Function.comp_def]
    _ ≤ _ := by
      apply List.sum_le_sum
      intro c hc
      change _ ≤ weight c
      obtain ⟨limit,eq⟩ := root_find hc
      calc
        _ ≤ weight (cell n c.2) := by
          have nd : (names (clause n c.2)).Nodup := by
            rw [clause_names]; exact scope_nodup n c.2
          have unif : uniform (width n) (names (clause n c.2)) := by
            rw [clause_names]; exact scope_uniform limit
          have bound := (row_cost (clause_width n c.2) nd unif).1
          change _ ≤ (encFactor (cell n c.2).1).length at bound
          rw [weight,length_encPair]
          omega
        _ = weight c := (congrArg weight eq).symm

theorem all_prefixes_default {n : Nat} (flags : Fin n → Bool) {t : State}
    (h : t ∈ prefixes (root n) (selected flags)) : bits t ≤ 2*bits (root n) := by
  have jobs : (selected flags).length ≤ n := by
    simp only [selected,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have funded : n*(4*(96*(2*width n+1)+35)) ≤ bits (root n) := by
    calc
      _ = 4*n*(96*(2*width n+1)+35) := by ac_rfl
      _ ≤ _ := root_min_bits n
  exact batch_fits_double (selected_ready flags) jobs
    (fun p h => by obtain ⟨i,_,rfl⟩ := selected_named h; exact weight_bound i.isLt) funded h

theorem each_subset_default {n : Nat} (flags : Fin n → Bool) :
    ∃ es, ReachedWithin (root n) (2*bits (root n)) es ∧ state es = run (root n) (selected flags) := by
  have ready := selected_ready flags
  have start : From (root n) (seed (root n)) := .initial ready.1
  have on (p : Job) (hp : p ∈ selected flags) : candidate p = true := by
    obtain ⟨i,_,rfl⟩ := selected_named hp
    exact job_candidate n i
  obtain ⟨out,history,form⟩ := lifted_run start ((seed_state (root n)).symm ▸ ready) on
  rw [seed_state] at form
  exact ⟨out,⟨selected flags,ready,on,fun _ => all_prefixes_default flags,history,form⟩,form⟩

theorem right_survives {n : Nat} (flags : Fin n → Bool) (i : Fin n) :
    (4*i.val+3) ∈ (run (root n) (selected flags)).map Prod.snd ↔ flags i = false := by
  rw [run_decompose (selected_ready flags),List.map_append,List.mem_append]
  have noAdded : ¬ (4*i.val+3) ∈ ((selected flags).map (summary (root n))).reverse.map Prod.snd := by
    rintro hp
    obtain ⟨c,hc,key⟩ := List.mem_map.mp hp
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    obtain ⟨j,_,rfl⟩ := selected_named hp
    subst c
    change 4*j.val+2 = 4*i.val+3 at key
    omega
  rw [or_iff_right noAdded]
  constructor
  · intro found
    obtain ⟨c,chosen,eq⟩ := List.mem_map.mp found
    cases h : flags i with
    | false => rfl
    | true =>
      have stays := List.all_eq_true.mp (List.mem_filter.mp chosen).2 (job n i.val) (named_selected h)
      change ((c.2 != 4*i.val+2) && (c.2 != 4*i.val+3)) = true at stays
      simp [eq] at stays
  · intro off
    refine List.mem_map.mpr ⟨cell n (4*i.val+3),List.mem_filter.mpr ⟨root_has (by
      have lt := i.isLt; omega),?_⟩,rfl⟩
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨j,positive,rfl⟩ := selected_named hp
    have apart : j.val ≠ i.val := by
      intro eq
      have same := Fin.ext eq
      subst j
      simp [off] at positive
    change ((4*i.val+3 != 4*j.val+2) && (4*i.val+3 != 4*j.val+3)) = true
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (by omega),bne_iff_ne.mpr (by omega)⟩

theorem default_at_least_two_pow {n : Nat} (pool : List Layout)
    (represents : ∀ es, ReachedWithin (root n) (2*bits (root n)) es →
      ∃ fs ∈ pool, SamePartition es fs) : 2^n ≤ pool.length := by
  let witness (f : Fin n → Bool) := Classical.choose (each_subset_default f)
  have trace (f : Fin n → Bool) : ReachedWithin (root n) (2*bits (root n)) (witness f) ∧
      state (witness f) = run (root n) (selected f) := Classical.choose_spec (each_subset_default f)
  refine partition_pool_lower pool witness (fun f => represents _ (trace f).1) ?_
  intro f g same
  funext i
  have survives := keys_preserved same (4*i.val+3)
  rw [(trace f).2,(trace g).2,right_survives,right_survives] at survives
  simpa using survives

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed
