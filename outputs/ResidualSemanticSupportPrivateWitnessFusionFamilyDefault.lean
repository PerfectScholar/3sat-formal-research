import ResidualSemanticSupportPrivateWitnessFusionFamilyReach
import ResidualPureSweepNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Join (encNames encFactor Holds Models)
open PairProjectionSupport (masks masks_capture)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18500

def privateWire (n i : Nat) : Nat := label n (wire i 4)

private theorem scope_at (n i j : Nat) (h : j < 4) :
    scope n (4*i+j) = (codes i j).map (label n) := by
  have div : (4*i+j)/4 = i := by omega
  have mod : (4*i+j)%4 = j := by omega
  simp [scope,div,mod]

theorem private_wire_rows {n i r : Nat} (on : privateWire n i ∈ scope n r) :
    r = 4*i+2 ∨ r = 4*i+3 := by
  have inCodes := mem_scope_label.mp on
  have modulo : r%4 < 4 := by omega
  have same : r/4 = i := by
    generalize h : r%4 = j at modulo inCodes
    interval_cases j <;> simp [codes,wire] at inCodes <;> omega
  rw [same] at inCodes
  generalize h : r%4 = j at modulo inCodes
  interval_cases j <;> simp [codes,wire] at inCodes <;> omega

theorem private_wire_absent (n i : Nat) :
    privateWire n i ∉ frontier (root n) (job n i) := by
  intro seen
  obtain ⟨t,ht,seenOutside⟩ := (mem_frontier.mp seen).2
  obtain ⟨original,notL,notR⟩ := mem_rest.mp ht
  have eq := (root_find original).2
  rw [eq,cell_scope] at seenOutside
  rcases private_wire_rows seenOutside with left | right
  · exact notL left
  · exact notR right

private def fourPorts (n i : Nat) : Names :=
  [wire i 0,wire i 1,wire i 2,wire i 3].map (label n)

theorem frontier_four (n i : Nat) : (frontier (root n) (job n i)).length ≤ 4 := by
  have l : (job n i).1.1.1 = (codes i 2).map (label n) := by
    change (cell n (4*i+2)).1.1 = _
    rw [cell_scope,scope_at n i 2 (by decide)]
  have r : (job n i).2.1.1 = (codes i 3).map (label n) := by
    change (cell n (4*i+3)).1.1 = _
    rw [cell_scope,scope_at n i 3 (by decide)]
  have short : frontier (root n) (job n i) ⊆ fourPorts n i := by
    intro v hv
    have seen := (mem_frontier.mp hv).1
    rw [l,r] at seen
    have h : v ∈ fourPorts n i ∨ v = privateWire n i := by
      simp [codes,fourPorts,privateWire] at seen ⊢
      tauto
    exact h.resolve_right (fun eq => private_wire_absent n i (eq ▸ hv))
  have nodup : (frontier (root n) (job n i)).Nodup :=
    (summary_clean (root n) (job n i)).1
  obtain ⟨xs,eq,sub⟩ := List.subperm_of_subset nodup short
  have len := eq.length_eq
  have bound := sub.length_le
  have size : (fourPorts n i).length = 4 := by simp [fourPorts]
  omega

theorem summary_free (n i : Nat) (a : Nat → Bool) : Holds a (summary (root n) (job n i)).1 := by
  let priv := privateWire n i
  let b (v : Nat) := if v = priv then true else a v
  have outside : ∀ v ∈ frontier (root n) (job n i),b v = a v := by
    intro v hv
    have away : v ≠ priv := by
      intro h
      rw [h] at hv
      exact private_wire_absent n i hv
    simp [b,away]
  have satisfied (r : Nat) (seen : priv ∈ scope n r) : Holds b (cell n r).1 := by
    have narrow : (positive (scope n r)).length ≤ 3 := by simp [positive,scope_len]
    apply (Join.row_factor_exact narrow b).mpr
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨(priv,true),List.mem_map.mpr ⟨priv,seen,rfl⟩,?_⟩
    simp [b]
  have l : priv ∈ scope n (4*i+2) := by
    rw [scope_at n i 2 (by decide)]
    exact List.mem_map.mpr ⟨wire i 4,by simp [codes],rfl⟩
  have r : priv ∈ scope n (4*i+3) := by
    rw [scope_at n i 3 (by decide)]
    exact List.mem_map.mpr ⟨wire i 4,by simp [codes],rfl⟩
  apply (Sparse.fuse_exact (fun _ h => (mem_frontier.mp h).1) a).mpr
  exact ⟨b,outside,satisfied _ l,satisfied _ r⟩

theorem bounded_frontier_cost {ts : State} {p : Job} {k m : Nat}
    (ports : (frontier ts p).length ≤ m) (names : uniform k (frontier ts p)) :
    (encFactor (summary ts p).1).length ≤
      2*((2*k+1)*m)+1 + (m*(2*k+1)+1)*2^m := by
  let s := frontier ts p
  let f := (summary ts p).1
  have clean := summary_clean ts p
  have contained : f.2 ⊆ masks s.length s := by
    intro row present
    have sub : row.Sublist s := clean.2.2 row present
    have eq := reconstruct sub clean.1
    rw [← eq]
    exact masks_capture _ _ row.contains le_rfl
  have allRows : (encList encNames f.2).length ≤ (encList encNames (masks s.length s)).length :=
    list_cost_inclusion encNames clean.2.1 contained
  rw [masks_size_uniform s names] at allRows
  have namesLength : (encNames s).length = (2*k+1)*s.length := names_length s names
  have factorCost : (encFactor f).length = 2*(encNames s).length+1+(encList encNames f.2).length :=
    length_encPair f
  change (encFactor f).length ≤ _
  rw [factorCost,namesLength]
  have sBound : s.length ≤ m := ports
  have first := Nat.mul_le_mul_left (2*k+1) sBound
  have scale := Nat.add_le_add_right (Nat.mul_le_mul_right (2*k+1) sBound) 1
  have second := Nat.mul_le_mul scale (Nat.pow_le_pow_right (by decide : 0 < 2) sBound)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 first) 1)
    (allRows.trans second)

theorem four_port_cost {ts : State} {p : Job} {k : Nat}
    (four : (frontier ts p).length ≤ 4) (names : uniform k (frontier ts p)) :
    (encFactor (summary ts p).1).length ≤ 72*(2*k+1)+17 := by
  have size := bounded_frontier_cost four names
  change (encFactor (summary ts p).1).length ≤ 2*((2*k+1)*4)+1+(4*(2*k+1)+1)*16 at size
  omega

private theorem summary_weight {n i : Nat} (inside : i < n) :
    weight (summary (root n) (job n i)) ≤ 4*(120*(2*width n+1)+35) := by
  let p := job n i
  have names : uniform (width n) (frontier (root n) p) := by
    intro v hv
    rcases (mem_frontier.mp hv).1 with a | b
    · change v ∈ (cell n (4*i+2)).1.1 at a
      rw [cell_scope] at a
      exact scope_uniform (by omega) v a
    · change v ∈ (cell n (4*i+3)).1.1 at b
      rw [cell_scope] at b
      exact scope_uniform (by omega) v b
  have size := four_port_cost (frontier_four n i) names
  change (encFactor (summary (root n) p).1).length ≤ _ at size
  have tag : (summary (root n) p).2 = 4*i+2 := rfl
  change weight (summary (root n) p) ≤ _
  rw [weight,length_encPair,tag,encUnary_apply,List.length_replicate]
  unfold width exponent at *
  omega

private theorem root_min_cell {n : Nat} {c : Cell} (hc : c ∈ root n) :
    120*(2*width n+1)+35 ≤ weight c := by
  obtain ⟨bounded,eq⟩ := root_find hc
  calc
    _ ≤ weight (cell n c.2) := by
      have cost := positive3_length (scope_len n c.2) (scope_nodup n c.2) (scope_uniform bounded)
      change (encFactor (cell n c.2).1).length = _ at cost
      rw [weight,length_encPair,cost]
      omega
    _ = weight c := (congrArg weight eq).symm

theorem root_min_bits (n : Nat) : 4*n*(120*(2*width n+1)+35) ≤ bits (root n) := by
  rw [bits,length_encList]
  calc
    _ = ((root n).map fun _ => 120*(2*width n+1)+35).sum := by
      simp [List.map_const',List.sum_replicate,root_length]
    _ ≤ _ := by
      apply List.sum_le_sum
      exact fun c hc => root_min_cell hc

private theorem bits_append (a b : State) : bits (a ++ b) = bits a + bits b := by
  simp [bits,length_encList]

theorem batch_fits_double {ts : State} {ps : List Job} {n bound : Nat}
    (ready : Ready ts ts ps) (jobs : ps.length ≤ n)
    (sizes : ∀ p ∈ ps, weight (summary ts p) ≤ bound)
    (funded : n*bound ≤ bits ts) {t : State}
    (h : t ∈ prefixes ts ps) : bits t ≤ 2*bits ts := by
  obtain ⟨small,sub,rfl⟩ := prefix_as_run h
  have live : Ready ts ts small :=
    ⟨ready.1,ready.2.1.sublist sub,fun p hp => ready.2.2 p (sub.subset hp)⟩
  have summaries : bits ((small.map (summary ts)).reverse) ≤ bits ts := by
    rw [bits,length_encList,List.map_reverse,List.sum_reverse,List.map_map]
    calc
      _ ≤ (small.map fun _ => bound).sum :=
        List.sum_le_sum (fun p alive => sizes p (sub.subset alive))
      _ = small.length*bound := by simp [List.map_const',List.sum_replicate]
      _ ≤ n*bound := Nat.mul_le_mul_right _ (sub.length_le.trans jobs)
      _ ≤ _ := funded
  have kept : bits (ts.filter (untouched small)) ≤ bits ts :=
    length_encList_sublist encCell List.filter_sublist
  rw [run_decompose live,bits_append]
  omega

theorem all_prefixes_default {n : Nat} (flags : Fin n → Bool) {t : State}
    (h : t ∈ prefixes (root n) (selected flags)) : bits t ≤ 2*bits (root n) := by
  have jobs : (selected flags).length ≤ n := by
    simp only [selected,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have funded : n*(4*(120*(2*width n+1)+35)) ≤ bits (root n) := by
    calc
      _ = 4*n*(120*(2*width n+1)+35) := by ac_rfl
      _ ≤ _ := root_min_bits n
  refine batch_fits_double (selected_ready flags) jobs (fun p hp => ?_) funded h
  obtain ⟨i,_,rfl⟩ := selected_named hp
  exact summary_weight i.isLt

theorem default_at_least_two_pow {n : Nat} (pool : List Layout)
    (represents : ∀ es, ReachedWithin (root n) (2*bits (root n)) es →
      ∃ fs ∈ pool, SamePartition es fs) : 2^n ≤ pool.length :=
  at_least_two_pow_of_reach pool
    (fun flags => each_subset_reached_of_fits flags (fun _ => all_prefixes_default flags))
    represents

theorem attempt_default_peak {n : Nat} (flags : Fin n → Bool) :
    ∀ t ∈ prefixes (root n) (ordered (root n) (selected flags)), bits t ≤ 2*bits (root n) :=
  attempt_peak (attempt_complete (selected_ready flags)) (List.Perm.refl _)
    (fun _ => all_prefixes_default flags)

def erasePlanned (ts : State) (ps : List Job) : State :=
  ts.filter (fun c => !(jobKeys ps).contains c.2)

theorem erase_planned_eq (ts : State) (ps : List Job) :
    erasePlanned ts ps = ts.filter (untouched ps) := by
  apply List.filter_congr
  intro c _
  apply Bool.eq_iff_iff.mpr
  simp [untouched,List.all_eq_true,mem_job_keys,not_or]

theorem erase_planned_models {n : Nat} (flags : Fin n → Bool) (a : Nat → Bool) :
    Models (eraseKeys (erasePlanned (root n) (selected flags))) a ↔
      Models (eraseKeys (run (root n) (selected flags))) a := by
  rw [run_decompose (selected_ready flags),erase_planned_eq]
  constructor
  · intro preserved f present
    rw [eraseKeys,List.map_append,List.mem_append] at present
    rcases present with added | kept
    · obtain ⟨c,summaryCell,rfl⟩ := List.mem_map.mp added
      obtain ⟨p,present,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp summaryCell)
      obtain ⟨i,_,rfl⟩ := selected_named present
      exact summary_free n i.val a
    · exact preserved f kept
  · intro all f present
    apply all f
    rw [eraseKeys,List.map_append]
    exact List.mem_append_right _ present

theorem erase_planned_exact {n : Nat} (flags : Fin n → Bool) :
    Join.Satisfiable (eraseKeys (erasePlanned (root n) (selected flags))) ↔
      Join.Satisfiable (eraseKeys (root n)) :=
  (exists_congr (erase_planned_models flags)).trans (run_exact (selected_ready flags))

theorem erase_planned_poly :
    ComputableInPolyTime (fun p : State × List Job => erasePlanned p.1 p.2)
      (encPair encState (encList encJob)) encState := by
  let context := fst (encPair encState (encList encJob)) encCell
  let row := snd (encPair encState (encList encJob)) encCell
  let keys := job_keys_poly.comp context.snd'
  exact filterWithInput (fst encState (encList encJob))
    (bool_not.comp (contains keys row.snd'))

theorem pure_sweep_input (n : Nat) : PureSweep.sweep (input n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row hr
  obtain ⟨original,kept⟩ := List.mem_filter.mp hr
  have width := input_width n row original
  obtain ⟨l,hls⟩ : ∃ l, l ∈ row := by
    cases row with
    | nil => simp at width
    | cons l tail => exact ⟨l,List.mem_cons_self⟩
  have sign {r : Clause Nat} (on : r ∈ input n) {x : Literal Nat} (h : x ∈ r) :
      x.2 = true := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp on
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rfl
  obtain ⟨other,ho,hl⟩ := (PureSweep.occurs_iff ..).mp (List.all_eq_true.mp kept l hls)
  have s := sign original hls
  have t := sign ho hl
  simp [s] at t

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family
