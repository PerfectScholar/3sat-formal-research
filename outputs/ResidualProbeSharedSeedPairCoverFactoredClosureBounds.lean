import ResidualProbeSharedSeedPairCoverFactoredClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure

open Function
open TwinQuotient (WeightedQuery readWeight)
open DemandUnions (Names)
open FactoredRewrite (RawFactor Bundle allRows annotate stride)

structure Words (q : WeightedQuery) (limit : Nat) : Prop where
  graph : ∀ e ∈ q.1.1, e.1 < limit ∧ e.2 < limit
  weights : ∀ e ∈ q.1.2, e.1 < limit ∧ e.2 < limit
  budget : q.2 < limit

theorem Words.mono {q : WeightedQuery} {lo hi : Nat} (h : Words q lo) (le : lo ≤ hi) :
    Words q hi :=
  ⟨fun e he => ⟨(h.graph e he).1.trans_le le,(h.graph e he).2.trans_le le⟩,
    fun e he => ⟨(h.weights e he).1.trans_le le,(h.weights e he).2.trans_le le⟩,h.budget.trans_le le⟩

private theorem Words.vertex {q : WeightedQuery} {limit x : Nat} (h : Words q limit)
    (inside : x ∈ vertices q.1.1) : x < limit := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp inside
  exact side.elim (· ▸ (h.graph e he).1) (· ▸ (h.graph e he).2)

theorem Words.read {q : WeightedQuery} {limit : Nat} (h : Words q limit)
    (positive : 0 < limit) (x : Nat) : readWeight q.1.2 x < limit := by
  unfold readWeight
  cases found : q.1.2.find? (fun e => e.1 == x) with
  | none => exact positive
  | some e => exact (h.weights e (List.mem_of_find?_eq_some found)).2

private theorem Words.tidy {q : WeightedQuery} {limit : Nat} (h : Words q limit) : Words (tidy q) limit :=
  ⟨fun e he => h.graph e (List.mem_dedup.mp he),h.weights,h.budget⟩

theorem prepare_charge {q : WeightedQuery} {xs : Names} {p : CoverFrontier.PricedChoices}
    (h : ProfitDemand.prepare q xs = some p) :
    p.1 ≤ CoverPlateau.score q.1.2 xs.toFinset ∧ ∀ r ∈ p.2, r.2 ≤ p.1 := by
  cases plan : RookNestedCut.compile (CoverPlateau.inner q.1.1 xs) with
  | none => simp [ProfitDemand.prepare,plan] at h
  | some ps =>
    let pins := CoverPlateau.allNeed q.1.1 xs
    let cost := ProfitDemand.value q ps pins
    have run : ProfitDemand.withPlan q xs ps cost = some p := by
      simpa [ProfitDemand.prepare,plan,cost,pins] using h
    cases found : ProfitDemand.collect xs (DemandUnions.neighborhood q.1.1 xs) (ProfitDemand.value q ps) cost with
    | none => simp [ProfitDemand.withPlan,found] at run
    | some rows =>
      have result : ProfitDemand.savings q xs cost rows = p := by simpa [ProfitDemand.withPlan,found] using run
      subst p
      have included : pins ⊆ xs := fun _ hx => (CoverPlateau.mem_allNeed.mp hx).1
      have lower := PendantCredit.local_price (weights := q.1.2) plan included
      refine ⟨lower.lower xs.toFinset ⟨Finset.Subset.rfl,?_,?_⟩,?_⟩
      · intro x hx
        exact List.mem_toFinset.mpr (included (List.mem_toFinset.mp hx))
      · intro e he
        exact .inl (List.mem_toFinset.mpr (CoverPlateau.mem_inner.mp he).2.1)
      · intro r hr
        obtain ⟨entry,_,rfl⟩ := List.mem_map.mp (CoverFrontier.mem_frontier.mp hr).1
        exact Nat.sub_le _ _

private theorem sum_bound {α : Type} {xs : List α} {f : α → Nat} {b : Nat}
    (h : ∀ p ∈ xs, f p ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons p tail ih =>
    have a := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have b := h p (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem parts_length {ps : List RawFactor} (h : ∀ p ∈ ps, 1 ≤ p.1.length) :
    ps.length ≤ (ps.map Prod.fst).flatten.length := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    have a := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have b := h p (List.mem_cons_self ..)
    simp only [List.length_cons,List.map_cons,List.flatten_cons,List.length_append]
    omega

private theorem savings_eq (fs : Bundle) :
    FactoredRewrite.savingsMass fs = CoverFrontier.sumGains (allRows fs) := by
  induction fs with
  | nil => rfl
  | cons f tail ih =>
    change CoverFrontier.sumGains f.2.2 + FactoredRewrite.savingsMass tail =
      CoverFrontier.sumGains (f.2.2 ++ allRows tail)
    rw [ih]
    simp only [CoverFrontier.sumGains,List.map_append,List.sum_append]

private theorem nextName_bound {q : WeightedQuery} {b : Nat} (positive : 0 < b) (h : Words q b) :
    CoverFrontier.nextName q.1.1 ≤ b := by
  have maximum (xs : Names) (seed : Nat) (seedOk : seed < b) (keys : ∀ x ∈ xs, x < b) :
      xs.foldl max seed < b := by
    induction xs generalizing seed with
    | nil => exact seedOk
    | cons x tail ih =>
      exact ih (max seed x) (max_lt seedOk (keys x (List.mem_cons_self ..)))
        (fun z hz => keys z (List.mem_cons_of_mem _ hz))
  exact maximum _ 0 positive (fun _ hx => h.vertex hx)

private theorem annotated_row {q : WeightedQuery} {ps : List RawFactor} {r : Nat × CoverFrontier.Choice}
    (hr : r ∈ allRows (annotate q ps)) :
    ∃ p ∈ ps, r.2 ∈ p.2.2 ∧ r.1 < CoverFrontier.nextName q.1.1 + stride ps * ps.length := by
  obtain ⟨f,hf,inside⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inside
  have owner := List.fst_mem_of_mem_zipIdx hp
  have groupIndex := (List.mem_zipIdx hp).2.1
  have rowIndex := (List.mem_zipIdx hx).2.1
  have room := FactoredRewrite.length_lt_stride owner
  have last := Nat.mul_le_mul_left (stride ps) (show p.2+1 ≤ ps.length by omega)
  rw [Nat.mul_add,Nat.mul_one] at last
  refine ⟨p.1,owner,List.fst_mem_of_mem_zipIdx hx,?_⟩
  change CoverFrontier.nextName q.1.1 + stride ps*p.2 + x.2 < _
  omega

private theorem partial_words {q : WeightedQuery} {region : Names} {b n : Nat}
    (h : Words q b) (positive : 0 < b) (active : (vertices q.1.1).length ≤ n)
    (simple : region.Nodup) (inside : region ⊆ vertices q.1.1)
    (nonempty : (Partial.compile q region).1 ≠ []) :
    let result := Partial.compile q region
    Words (FactoredRewrite.rewrite q result.1 result.2) (b*((n+1)*(n+1)+1)) ∧
      (allRows result.2).length ≤ n := by
  let ps := Partial.select q region
  let removed := (Partial.compile q region).1
  let fs := annotate q ps
  let c := (n+1)*(n+1)
  have contained : removed.toFinset ⊆ (vertices q.1.1).toFinset := fun _ hx =>
    List.mem_toFinset.mpr (inside (Partial.removed_inside q region (List.mem_toFinset.mp hx)))
  have card := Finset.card_le_card contained
  have vertexCount : (vertices q.1.1).toFinset.card = (vertices q.1.1).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [List.toFinset_card_of_nodup (Partial.removed_nodup q simple),vertexCount] at card
  have removed_count : removed.length ≤ n := card.trans active
  have rows : (allRows fs).length ≤ n :=
    (Nat.le_of_lt (Partial.compile_smaller q region nonempty)).trans removed_count
  have groups : ps.length ≤ n := (parts_length (fun p hp => by
    have := (Partial.mem_select.mp hp).2.2
    omega)).trans removed_count
  have slots : stride ps ≤ n+1 := by
    unfold stride
    rw [← FactoredRewrite.annotate_row_count q]
    exact Nat.add_le_add_right rows 1
  have cLarge : n ≤ c := by dsimp [c]; nlinarith
  have bCarry : b ≤ b*(c+1) := by rw [Nat.mul_succ]; omega
  have names (r : Nat × CoverFrontier.Choice) (hr : r ∈ allRows fs) : r.1 < b*(c+1) := by
    obtain ⟨_,_,_,last⟩ := annotated_row hr
    have frame : CoverFrontier.nextName q.1.1 + stride ps * ps.length ≤ b+c :=
      Nat.add_le_add (nextName_bound positive h) (Nat.mul_le_mul slots (groups.trans (Nat.le_succ n)))
    have slack : c ≤ b*c := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right c (show 1 ≤ b from positive)
    rw [Nat.mul_succ]
    omega
  have gains (r : Nat × CoverFrontier.Choice) (hr : r ∈ allRows fs) : r.2.2 ≤ n*b := by
    obtain ⟨p,hp,row,_⟩ := annotated_row hr
    have localSize := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Prod.fst) hp)).length_le
    have count : p.1.toFinset.card ≤ n :=
      (List.toFinset_card_le _).trans (localSize.trans removed_count)
    have bill := (prepare_charge (Partial.mem_select.mp hp).2.1)
    have scoreBound : CoverPlateau.score q.1.2 p.1.toFinset ≤ p.1.toFinset.card*b := by
      unfold CoverPlateau.score
      calc
        _ ≤ ∑ _ ∈ p.1.toFinset, b := Finset.sum_le_sum fun x _ => Nat.le_of_lt (h.read positive x)
        _ = _ := by simp [Nat.mul_comm]
    exact (bill.2 _ row).trans (bill.1.trans (scoreBound.trans (Nat.mul_le_mul_right b count)))
  have budgetMass : FactoredRewrite.savingsMass fs ≤ c*b := by
    rw [savings_eq]
    exact (sum_bound gains).trans (by
      calc
        _ ≤ n*(n*b) := Nat.mul_le_mul_right _ rows
        _ = (n*n)*b := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right b (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)))
  have key {x : Nat} (live : x ∈ vertices (FactoredRewrite.rewrite q removed fs).1.1) :
      x < b*(c+1) := by
    have valid := Partial.compile_sound q simple
    rcases Finset.mem_union.mp (FactoredRewrite.rewrite_vertices valid (List.mem_toFinset.mpr live)) with old | new
    · exact (h.vertex (List.mem_toFinset.mp (Finset.mem_sdiff.mp old).1)).trans_le bCarry
    · obtain ⟨r,hr,rfl⟩ := CoverFrontier.mem_ids.mp new
      exact names r hr
  refine ⟨⟨?_,?_,?_⟩,rows⟩
  · intro e he
    exact ⟨key (vertices_iff.mpr ⟨e,he,.inl rfl⟩),key (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩
  · intro e he
    rcases List.mem_append.mp he with namedRow | old
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp namedRow
      refine ⟨names r hr,(gains r hr).trans_lt ?_⟩
      have covered := Nat.mul_le_mul_right b cLarge
      rw [Nat.mul_succ,Nat.mul_comm b c]
      omega
    · exact ⟨(h.weights e old).1.trans_le bCarry,(h.weights e old).2.trans_le bCarry⟩
  · change q.2 + FactoredRewrite.savingsMass fs - FactoredRewrite.baseline fs < b*(c+1)
    rw [Nat.mul_succ,Nat.mul_comm b c]
    have oldBudget := h.budget
    omega

private theorem offer_words {q out : WeightedQuery} {region : Names} {b n : Nat}
    (old : Words q b) (positive : 0 < b) (atLeastOne : 1 ≤ n) (width : (vertices q.1.1).length ≤ n)
    (found : Partial.offer q region = some out) :
    Words out (b*((n+1)*(n+1)+1)) ∧ out.1.2.length ≤ q.1.2.length+n := by
  unfold Partial.offer at found
  dsimp only at found
  split at found
  next active =>
    split at found
    next => contradiction
    next nonempty =>
      rw [← Option.some.inj found]
      unfold FactoredRewrite.emit
      split
      next =>
        have scope := (CoverFrontier.contained_iff (xs := region.dedup) (ys := vertices q.1.1)).mp active
        have inside : region.dedup ⊆ vertices q.1.1 := fun _ hx =>
          List.mem_toFinset.mp (scope (List.mem_toFinset.mpr hx))
        obtain ⟨safe,rows⟩ := partial_words old positive width (List.nodup_dedup _) inside
          (fun empty => nonempty (by rw [empty]; rfl))
        refine ⟨safe,?_⟩
        change ((allRows _).map _ ++ q.1.2).length ≤ q.1.2.length+n
        simp only [List.length_append,List.length_map]
        omega
      next =>
        have large : 1 < b*((n+1)*(n+1)+1) := by
          have atLeastTwo : 2 ≤ (n+1)*(n+1)+1 :=
            Nat.succ_le_succ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
          have covers : (n+1)*(n+1)+1 ≤ b*((n+1)*(n+1)+1) := by
            simpa only [Nat.one_mul] using
              Nat.mul_le_mul_right ((n+1)*(n+1)+1) (show 1 ≤ b from positive)
          exact atLeastTwo.trans covers
        exact ⟨⟨by simp [WeightedTwins.rejected,Nat.zero_lt_of_lt large],
          by simp [WeightedTwins.rejected,Nat.zero_lt_of_lt large,large],
          Nat.zero_lt_of_lt large⟩,by
          change 1 ≤ q.1.2.length+n
          exact atLeastOne.trans (Nat.le_add_left ..)⟩
  next => contradiction

def wordGrowth (n : Nat) : Nat := (n+2)*2

theorem growth_covers (n : Nat) : (n+1)*(n+1)+1 ≤ 2^(wordGrowth n) := by
  have lower : n+2 < 2^(n+2) := Nat.lt_two_pow_self
  have a : n+1 < 2^(n+2) := by omega
  have prod := (Nat.mul_lt_mul_of_pos_right a (Nat.succ_pos n)).trans_le
    (Nat.mul_le_mul_left (2^(n+2)) a.le)
  rw [wordGrowth,pow_mul,pow_two]
  exact Nat.succ_le_of_lt prod

structure Caps (q : WeightedQuery) (n graphRows weightRows bits : Nat) : Prop where
  vertices : (vertices q.1.1).length ≤ n
  graph : q.1.1.length ≤ graphRows
  table : q.1.2.length ≤ weightRows
  words : Words q (2^bits)

theorem tick_caps {q : WeightedQuery} {width n graphRows weightRows bits : Nat}
    (positive : 1 ≤ n) (graphLimit : n*n ≤ graphRows) (h : Caps q n graphRows weightRows bits) :
    Caps (tick width q) n graphRows (weightRows+n) (bits+wordGrowth n) := by
  cases done : step width q with
  | none =>
    rw [show tick width q = q by simp [tick,done]]
    exact ⟨h.vertices,h.graph,h.table.trans (Nat.le_add_right ..),
      h.words.mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))⟩
  | some next =>
    rw [show tick width q = next by simp [tick,done]]
    have verticesCap := step_vertex_bound positive h.vertices done
    unfold step at done
    split at done
    next => contradiction
    next =>
      obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp done
      obtain ⟨border,_,success⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨words,rows⟩ := offer_words h.words (Nat.two_pow_pos bits) positive h.vertices success
      have rawSize : (vertices raw.1.1).length ≤ n := by
        rw [← tidy_count raw]
        exact verticesCap
      refine ⟨verticesCap,(tidy_edge_count raw).trans ((Nat.mul_le_mul rawSize rawSize).trans graphLimit),
        rows.trans (Nat.add_le_add_right h.table n),words.tidy.mono ?_⟩
      rw [pow_add]
      exact Nat.mul_le_mul_left (2^bits) (growth_covers n)

theorem iterate_caps_of {advance : WeightedQuery → WeightedQuery}
    (preserved : ∀ {s : WeightedQuery} {n graphRows weightRows bits : Nat},
      1 ≤ n → n*n ≤ graphRows → Caps s n graphRows weightRows bits →
      Caps (advance s) n graphRows (weightRows+n) (bits+wordGrowth n))
    {q : WeightedQuery} {n graphRows weightRows bits : Nat}
    (positive : 1 ≤ n) (graphLimit : n*n ≤ graphRows) (h : Caps q n graphRows weightRows bits)
    (i : Nat) :
    Caps (advance^[i] q) n graphRows (weightRows+i*n) (bits+i*wordGrowth n) := by
  induction i with
  | zero => simpa only [iterate_zero_apply,Nat.zero_mul,Nat.add_zero] using h
  | succ i ih =>
    rw [iterate_succ_apply']
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using preserved positive graphLimit ih

theorem iterate_caps {q : WeightedQuery} {width n graphRows weightRows bits : Nat}
    (positive : 1 ≤ n) (graphLimit : n*n ≤ graphRows) (h : Caps q n graphRows weightRows bits)
    (i : Nat) :
    Caps ((tick width)^[i] q) n graphRows (weightRows+i*n) (bits+i*wordGrowth n) :=
  iterate_caps_of tick_caps positive graphLimit h i

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
