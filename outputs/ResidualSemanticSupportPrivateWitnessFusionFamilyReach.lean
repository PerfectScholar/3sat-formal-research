import ResidualSemanticSupportPrivateWitnessFusionFamilyInput

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (encNames encFactor)
open PairProjectionSupport (masks masks_count)

set_option maxHeartbeats 2300000
set_option maxRecDepth 18500

def root (n : Nat) : State := initial (Sparse.run (Join.fromCNF (input n)))

theorem root_state (n : Nat) : root n = initial (board (scopes n)) := by
  rw [root,source_fixed]
  rfl

theorem root_keyed (n : Nat) : Keyed (root n) := initial_keyed _

def cell (n r : Nat) : Cell := (Join.rowFactor (positive (scope n r)),r)
def job (n i : Nat) : Job := (cell n (4*i+2),cell n (4*i+3))

private theorem root_has {n r : Nat} (bound : r < 4*n) : cell n r ∈ root n := by
  rw [root_state,initial]
  apply List.mem_zipIdx_iff_getElem?.mpr
  rw [board_eq,scopes,List.map_map,List.getElem?_map,List.getElem?_range]
  · simp [Function.comp_def,cell]
  · exact bound

theorem root_find {n : Nat} {c : Cell} (listed : c ∈ root n) :
    c.2 < 4*n ∧ c = cell n c.2 := by
  rw [root_state,initial] at listed
  have sized : c.2 < 4*n := by
    simpa [board_eq,scopes] using (List.snd_lt_add_of_mem_zipIdx listed)
  have entry := List.mem_zipIdx_iff_getElem?.mp listed
  rw [board_eq,scopes,List.map_map,List.getElem?_map,List.getElem?_range] at entry
  · refine ⟨sized,Prod.ext ?_ rfl⟩
    simpa [Function.comp_def,cell] using entry.symm
  · exact sized

theorem cell_scope (n r : Nat) : (cell n r).1.1 = scope n r :=
  positive_scope (scope_nodup n r)

theorem job_offered {n i : Nat} (live : i < n) : job n i ∈ Forecast.offers (root n) := by
  refine List.mem_filter.mpr ⟨mem_proposals.mpr ⟨root_has (by omega),root_has (by omega)⟩,?_⟩
  let common := label n (wire i 4)
  have left : common ∈ (job n i).1.1.1 := by
    change label n (wire i 4) ∈ (cell n (4*i+2)).1.1
    rw [cell_scope]
    apply mem_scope_label.mpr
    have h : (4*i+2)/4 = i := by omega
    have m : (4*i+2)%4 = 2 := by omega
    simp [h,m,codes]
  have right : common ∈ (job n i).2.1.1 := by
    change label n (wire i 4) ∈ (cell n (4*i+3)).1.1
    rw [cell_scope]
    apply mem_scope_label.mpr
    have h : (4*i+3)/4 = i := by omega
    have m : (4*i+3)%4 = 3 := by omega
    simp [h,m,codes]
  have share : common ∈ Sparse.shared (job n i).1.1 (job n i).2.1 := Sparse.mem_shared.mpr ⟨left,right⟩
  have yes : (Sparse.shared (job n i).1.1 (job n i).2.1).isEmpty = false := by
    cases h : Sparse.shared (job n i).1.1 (job n i).2.1 with
    | nil => simp [h] at share
    | cons x xs => rfl
  have increasing : (job n i).1.2 < (job n i).2.2 := by change 4*i+2<4*i+3; omega
  simp only [candidate,increasing,decide_true,yes,Bool.not_false,Bool.and_true]

def selected {n : Nat} (flags : Fin n → Bool) : List Job :=
  ((List.finRange n).filter flags).map (fun i => job n i.val)

theorem selected_named {n : Nat} {flags : Fin n → Bool} {p : Job} (h : p ∈ selected flags) :
    ∃ i : Fin n, flags i = true ∧ p = job n i.val := by
  obtain ⟨i,hi,same⟩ := List.mem_map.mp h
  exact ⟨i,(List.mem_filter.mp hi).2,same.symm⟩

private theorem named_selected {n : Nat} {flags : Fin n → Bool} {i : Fin n} (picked : flags i = true) :
    job n i.val ∈ selected flags :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,picked⟩,rfl⟩

theorem selected_ready {n : Nat} (flags : Fin n → Bool) :
    Ready (root n) (root n) (selected flags) := by
  refine ⟨root_keyed n,?_,?_⟩
  · apply List.pairwise_map.mpr
    have noRep := (List.nodup_finRange n).filter flags
    apply noRep.imp
    intro i j different
    have distinct : i.val ≠ j.val := fun eq => different (Fin.ext eq)
    change (4*j.val+2 ≠ 4*i.val+2) ∧ (4*j.val+2 ≠ 4*i.val+3) ∧
      (4*j.val+3 ≠ 4*i.val+2) ∧ (4*j.val+3 ≠ 4*i.val+3)
    omega
  · intro p live
    obtain ⟨i,_,rfl⟩ := selected_named live
    exact ⟨Forecast.offered_live (job_offered i.isLt),rfl⟩

theorem selected_offer {n : Nat} {flags : Fin n → Bool} {p : Job} (h : p ∈ selected flags) :
    p ∈ Forecast.offers (root n) := by
  obtain ⟨i,_,rfl⟩ := selected_named h
  exact job_offered i.isLt

theorem right_survives {n : Nat} (flags : Fin n → Bool) (i : Fin n) :
    (4*i.val+3) ∈ (run (root n) (selected flags)).map Prod.snd ↔ flags i = false := by
  have decomposition := run_decompose (selected_ready flags)
  rw [decomposition,List.map_append,List.mem_append]
  have notSummary : ¬ (4*i.val+3) ∈ ((selected flags).map (summary (root n))).reverse.map Prod.snd := by
    intro h
    obtain ⟨summ,alive,eq⟩ := List.mem_map.mp h
    obtain ⟨p,scheduled,pr⟩ := List.mem_map.mp (List.mem_reverse.mp alive)
    obtain ⟨j,_,rfl⟩ := selected_named scheduled
    subst summ
    change 4*j.val+2 = 4*i.val+3 at eq
    omega
  rw [or_iff_right notSummary]
  constructor
  · intro found
    obtain ⟨c,listed,eq⟩ := List.mem_map.mp found
    have off := (List.mem_filter.mp listed).2
    cases h : flags i with
    | false => rfl
    | true =>
      have appeared := List.all_eq_true.mp off (job n i.val) (named_selected h)
      change ((c.2 != 4*i.val+2) && (c.2 != 4*i.val+3)) = true at appeared
      simp [eq] at appeared
  · intro off
    have iLt := i.isLt
    refine List.mem_map.mpr ⟨cell n (4*i.val+3),List.mem_filter.mpr ⟨root_has (by omega),?_⟩,rfl⟩
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨j,picked,rfl⟩ := selected_named hp
    have notSame : j.val ≠ i.val := fun h => by
      have eq : j = i := Fin.ext h
      subst j
      rw [off] at picked
      contradiction
    have left : 4*i.val+3 ≠ 4*j.val+2 := by omega
    have right : 4*i.val+3 ≠ 4*j.val+3 := by omega
    change ((4*i.val+3 != 4*j.val+2) && (4*i.val+3 != 4*j.val+3)) = true
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr left,bne_iff_ne.mpr right⟩

private theorem enc_limit {α : Type} (enc : α ↪ List Bool) {xs : List α} {l m : Nat}
    (sized : xs.length ≤ l) (width : ∀ a ∈ xs,(enc a).length ≤ m) :
    (encList enc xs).length ≤ l*(2*m+1) := by
  rw [length_encList]
  calc
    _ ≤ (xs.map fun _ => 2*m+1).sum := by
      apply List.sum_le_sum
      intro a ha
      have bound := width a ha
      omega
    _ = xs.length*(2*m+1) := by simp [List.map_const',List.sum_replicate]
    _ ≤ _ := Nat.mul_le_mul_right _ sized

private theorem cell_names_size (n r : Nat) (live : r < 4*n) :
    uniform (width n) (cell n r).1.1 := by
  rw [cell_scope]
  exact scope_uniform live

private theorem root_weight {n : Nat} {c : Cell} (hc : c ∈ root n) :
    weight c ≤ 40000*(n+1) := by
  obtain ⟨sized,eq⟩ := root_find hc
  calc
    weight c = weight (cell n c.2) := congrArg weight eq
    _ ≤ 40000*(n+1) := by
      have cost := positive3_length (scope_len n c.2) (scope_nodup n c.2) (scope_uniform sized)
      change (encFactor (cell n c.2).1).length = _ at cost
      rw [weight,length_encPair,cost,encUnary_apply,List.length_replicate]
      simp only [cell]
      unfold width exponent
      omega

private theorem cell_rows_le (n r : Nat) : (cell n r).1.2.length ≤ 8 := by
  have sc : Join.rowScope (positive (scope n r)) = scope n r := positive_scope (scope_nodup n r)
  change ((PairProjectionSupport.masks 3 (Join.rowScope (positive (scope n r)))).filter _).length ≤ _
  rw [sc]
  exact (List.length_filter_le _ _).trans (by rw [masks_count,scope_len]; decide)

private theorem fused_weight {n i : Nat} (inside : i < n) :
    weight (summary (root n) (job n i)) ≤ 40000*(n+1) := by
  let p := job n i
  let border := frontier (root n) p
  have hl : (cell n (4*i+2)).1.1.length = 3 := by rw [cell_scope,scope_len]
  have hr : (cell n (4*i+3)).1.1.length = 3 := by rw [cell_scope,scope_len]
  have lenBorder : border.length ≤ 6 := by
    have cut := List.length_filter_le
      (fun v => (eraseKeys (rest (root n) p)).any fun t => t.1.contains v)
      (p.1.1.1 ++ p.2.1.1).dedup
    have dedup := (List.dedup_sublist (p.1.1.1 ++ p.2.1.1)).length_le
    change border.length ≤ (p.1.1.1 ++ p.2.1.1).dedup.length at cut
    have total := cut.trans dedup
    change border.length ≤ ((cell n (4*i+2)).1.1 ++ (cell n (4*i+3)).1.1).length at total
    simpa [hl,hr] using total
  have widths : uniform (width n) border := by
    intro v live
    rcases (mem_frontier.mp live).1 with onA | onB
    · exact cell_names_size n (4*i+2) (by omega) v onA
    · exact cell_names_size n (4*i+3) (by omega) v onB
  have costScope : (encNames border).length ≤ 6*(2*width n+1) :=
    enc_limit encNat lenBorder (fun v hv => (widths v hv).le)
  let out := (summary (root n) p).1
  have limited : out.2.length ≤ 64 := by
    let common := Sparse.shared p.1.1 p.2.1
    let left := Sparse.fragments common border p.1.1
    let right := Sparse.fragments common border p.2.1
    have l : left.length ≤ 8 := (Sparse.fragments_count _ _ _).trans (cell_rows_le n (4*i+2))
    have r : right.length ≤ 8 := (Sparse.fragments_count _ _ _).trans (cell_rows_le n (4*i+3))
    change (Sparse.combine border p.1.1.1 left right).length ≤ 64
    exact (Sparse.combine_count ..).trans ((Sparse.matched_count_le_product ..).trans (Nat.mul_le_mul l r))
  have rowsCost : (encList encNames out.2).length ≤ 64*(2*(6*(2*width n+1))+1) := by
    apply enc_limit encNames limited
    intro row present
    have hSub := (summary_clean (root n) p).2.2 row present
    have rowScope : row.Sublist border := hSub
    exact enc_limit encNat (rowScope.length_le.trans lenBorder) (fun v hv => (widths v (rowScope.subset hv)).le)
  have factorCost : (encFactor out).length = 2*(encNames border).length+1+(encList encNames out.2).length :=
    length_encPair out
  have tag : (summary (root n) p).2 = 4*i+2 := rfl
  change weight (summary (root n) p) ≤ _
  rw [weight,length_encPair,factorCost,tag,encUnary_apply,List.length_replicate]
  unfold width exponent at *
  omega

def cap (n : Nat) : Nat := (4*n)*(40000*(n+1))

theorem cap_input_size (n : Nat) : cap n ≤ 600*(encCNF (input n)).length := by
  rw [cap,source_size]
  calc
    _ ≤ (4*n)*(600*(24*width n+31)) := by
      apply Nat.mul_le_mul_left
      unfold width exponent
      omega
    _ = _ := by ac_rfl

theorem root_length (n : Nat) : (root n).length = 4*n := by
  simp [root_state,initial,board_eq,scopes]

theorem subplan_ready {n : Nat} {flags : Fin n → Bool} {ps : List Job}
    (smaller : ps.Sublist (selected flags)) : Ready (root n) (root n) ps := by
  have ready := selected_ready flags
  exact ⟨ready.1,ready.2.1.sublist smaller,fun p hp => ready.2.2 p (smaller.subset hp)⟩

private theorem small_run {n : Nat} {flags : Fin n → Bool} {ps : List Job}
    (sub : ps.Sublist (selected flags)) : bits (run (root n) ps) ≤ cap n := by
  have ready := subplan_ready sub
  have count : (run (root n) ps).length ≤ 4*n := by
    have size := run_length ready
    rw [root_length] at size
    omega
  rw [bits,length_encList]
  calc
    _ ≤ ((run (root n) ps).map (fun _ => 40000*(n+1))).sum := by
      apply List.sum_le_sum
      intro c hc
      change weight c ≤ 40000*(n+1)
      rw [run_decompose ready] at hc
      rcases List.mem_append.mp hc with built | untouched
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp built)
        obtain ⟨i,_,rfl⟩ := selected_named (sub.subset hp)
        exact fused_weight i.isLt
      · exact root_weight (List.mem_filter.mp untouched).1
    _ = (run (root n) ps).length*(40000*(n+1)) := by simp [List.map_const',List.sum_replicate]
    _ ≤ cap n := Nat.mul_le_mul_right _ count

theorem prefix_as_run {ps : List Job} {ts z : State} (h : z ∈ prefixes ts ps) :
    ∃ small : List Job, small.Sublist ps ∧ z = run ts small := by
  induction ps generalizing ts with
  | nil =>
    have same : z = ts := by simpa [prefixes] using h
    exact ⟨[],List.Sublist.slnil,same⟩
  | cons p ps ih =>
    rcases List.mem_cons.mp h with first | later
    · exact ⟨[],List.nil_sublist _,first⟩
    · obtain ⟨small,sub,same⟩ := ih later
      exact ⟨p :: small, sub.cons_cons p,same⟩

theorem selected_fits {n : Nat} (flags : Fin n → Bool) {t : State}
    (h : t ∈ prefixes (root n) (selected flags)) : bits t ≤ cap n := by
  obtain ⟨small,sub,rfl⟩ := prefix_as_run h
  exact small_run sub

theorem lifted_run {ts base : State} {es : Layout} {ps : List Job}
    (history : From ts es) (ready : Ready base (state es) ps) (eligible : ∀ p ∈ ps, candidate p = true) :
    ∃ nxt, From ts nxt ∧ state nxt = run (state es) ps := by
  induction ps generalizing es with
  | nil => exact ⟨es,history,rfl⟩
  | cons p ps ih =>
    have live := (ready.2.2 p List.mem_cons_self).1
    have now : p ∈ Forecast.offers (state es) :=
      List.mem_filter.mpr ⟨mem_proposals.mpr ⟨live.1,live.2.1⟩,eligible p List.mem_cons_self⟩
    obtain ⟨after,hNext,eq⟩ := lift_offer history now
    have next : Ready base (state after) ps := eq.symm ▸ ready_tail ready
    obtain ⟨out,complete,computed⟩ := ih hNext next (fun q hq => eligible q (List.mem_cons_of_mem _ hq))
    exact ⟨out,complete,computed.trans (congrArg (fun st => run st ps) eq)⟩

def ReachedWithin (ts : State) (cap : Nat) (es : Layout) : Prop :=
  ∃ ps : List Job, Ready ts ts ps ∧ (∀ p ∈ ps,candidate p = true) ∧
    (∀ t ∈ prefixes ts ps,bits t ≤ cap) ∧ From ts es ∧ state es = run ts ps

theorem each_subset_reached_of_fits {n limit : Nat} (flags : Fin n → Bool)
    (fits : ∀ t ∈ prefixes (root n) (selected flags), bits t ≤ limit) :
    ∃ es, ReachedWithin (root n) limit es ∧ state es = run (root n) (selected flags) := by
  have tr := seed_state (root n)
  have start : From (root n) (seed (root n)) := .initial (root_keyed n)
  have ready := selected_ready flags
  have on : ∀ p ∈ selected flags,candidate p = true := fun _ hp => (List.mem_filter.mp (selected_offer hp)).2
  obtain ⟨out,history,configuration⟩ := lifted_run start (tr.symm ▸ ready) on
  rw [tr] at configuration
  exact ⟨out,⟨selected flags,ready,on,fits,history,configuration⟩,configuration⟩

theorem each_subset_reached {n : Nat} (flags : Fin n → Bool) :
    ∃ es, ReachedWithin (root n) (cap n) es ∧ state es = run (root n) (selected flags) :=
  each_subset_reached_of_fits flags (fun _ => selected_fits flags)

theorem keys_preserved {a b : Layout} (same : SamePartition a b) (k : Nat) :
    k ∈ (state a).map Prod.snd ↔ k ∈ (state b).map Prod.snd := by
  have one {x y : Layout} (h : SamePartition x y) (found : k ∈ (state x).map Prod.snd) :
      k ∈ (state y).map Prod.snd := by
    obtain ⟨c,live,kEq⟩ := List.mem_map.mp found
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp live
    obtain ⟨f,hf,matched⟩ := h.1 e he
    exact List.mem_map.mpr ⟨f.2,List.mem_map.mpr ⟨f,hf,rfl⟩,matched.leader.symm.trans kEq⟩
  exact ⟨one same,one (partition_symm same)⟩

theorem partition_injective {n : Nat} {a b : Layout} {f g : Fin n → Bool}
    (left : state a = run (root n) (selected f)) (right : state b = run (root n) (selected g))
    (same : SamePartition a b) : f = g := by
  funext i
  have test := keys_preserved same (4*i.val+3)
  rw [left,right,right_survives,right_survives] at test
  simpa using test

theorem partition_pool_lower {n : Nat} (pool : List Layout) (witness : (Fin n → Bool) → Layout)
    (represented : ∀ f, ∃ fs ∈ pool, SamePartition (witness f) fs)
    (injective : ∀ f g, SamePartition (witness f) (witness g) → f = g) :
    2^n ≤ pool.length := by
  classical
  have existsIndex (f : Fin n → Bool) : ∃ j : Fin pool.length, SamePartition (witness f) pool[j] := by
    obtain ⟨found,hf,eq⟩ := represented f
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hf
    exact ⟨⟨i,hi⟩,e.symm ▸ eq⟩
  let index (f : Fin n → Bool) : Fin pool.length := Classical.choose (existsIndex f)
  have aligns (f : Fin n → Bool) : SamePartition (witness f) pool[index f] :=
    Classical.choose_spec (existsIndex f)
  have comp {a b c : Layout} (l : SamePartition a b) (r : SamePartition b c) :
      SamePartition a c := by
    have forward {u v w : Layout} (p : SamePartition u v) (q : SamePartition v w) :
        ∀ x ∈ u, ∃ y ∈ w, Matches x y := by
      intro x hx
      obtain ⟨mid,hm,left⟩ := p.1 x hx
      obtain ⟨y,hy,right⟩ := q.1 mid hm
      exact ⟨y,hy,left.leader.trans right.leader,fun c => (left.source c).trans (right.source c)⟩
    exact ⟨forward l r,forward (partition_symm r) (partition_symm l)⟩
  have distinct : Function.Injective index := by
    intro f g eq
    have l := aligns f
    have r := aligns g
    have sameLayout : pool[index f] = pool[index g] :=
      congrArg (fun i : Fin pool.length => pool.get i) eq
    exact injective f g (comp (sameLayout ▸ l) (partition_symm r))
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_le_of_injective index distinct

theorem at_least_two_pow_of_reach {n limit : Nat} (pool : List Layout)
    (realize : ∀ flags : Fin n → Bool,
      ∃ es, ReachedWithin (root n) limit es ∧ state es = run (root n) (selected flags))
    (represents : ∀ es, ReachedWithin (root n) limit es → ∃ fs ∈ pool, SamePartition es fs) :
    2^n ≤ pool.length := by
  let witness (flags : Fin n → Bool) := Classical.choose (realize flags)
  have status (f : Fin n → Bool) :
      ReachedWithin (root n) limit (witness f) ∧ state (witness f) = run (root n) (selected f) :=
    Classical.choose_spec (realize f)
  exact partition_pool_lower pool witness (fun f => represents _ (status f).1)
    (fun f g => partition_injective (status f).2 (status g).2)

theorem at_least_two_pow {n : Nat} (pool : List Layout)
    (represents : ∀ es, ReachedWithin (root n) (cap n) es → ∃ fs ∈ pool, SamePartition es fs) :
    2^n ≤ pool.length :=
  at_least_two_pow_of_reach pool each_subset_reached represents

theorem batch_without_enumeration {n : Nat} (flags : Fin n → Bool) :
    attempt (root n) (selected flags) = some (run (root n) (ordered (root n) (selected flags))) ∧
      (Join.Satisfiable (eraseKeys (run (root n) (ordered (root n) (selected flags)))) ↔
        Join.Satisfiable (eraseKeys (root n))) :=
  ⟨attempt_complete (selected_ready flags),
    run_exact (ready_perm (selected_ready flags) (ordered_perm _ _).symm)⟩

theorem batch_input_size {n : Nat} (flags : Fin n → Bool) :
    (encPair encState (encList encJob) (root n,selected flags)).length ≤
      2*cap n + 1 + n*(2*(120000*(n+1)+1)+1) := by
  have rootSize : bits (root n) ≤ cap n :=
    selected_fits flags (initial_mem_prefixes _ _)
  have count : (selected flags).length ≤ n := by
    rw [selected,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have plans : (encList encJob (selected flags)).length ≤ n*(2*(120000*(n+1)+1)+1) := by
    apply enc_limit encJob count
    intro p hp
    obtain ⟨l,r⟩ := mem_proposals.mp (List.mem_filter.mp (selected_offer hp)).1
    have cost (c : Cell) (live : c ∈ root n) : (encCell c).length ≤ 40000*(n+1) :=
      (by simp only [weight]; omega : (encCell c).length ≤ weight c).trans (root_weight live)
    have left := cost p.1 l
    have right := cost p.2 r
    change (encPair encCell encCell p).length ≤ _
    rw [length_encPair]
    omega
  rw [length_encPair]
  change 2*bits (root n)+1+(encList encJob (selected flags)).length ≤ _
  omega

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family
