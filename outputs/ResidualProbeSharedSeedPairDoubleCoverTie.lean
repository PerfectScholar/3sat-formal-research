import ResidualProbeSharedSeedPairDoubleCoverNative

/-! Search the set of optimum double covers by conditioning an optimum-size query. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint

def copies (v : Nat) : List Nat := [leftCopy v,rightCopy v]

theorem copies_nodup (v : Nat) : (copies v).Nodup := by
  have different : leftCopy v ≠ rightCopy v := by unfold leftCopy rightCopy; omega
  simp [copies,different]

theorem copies_inside {es : Edges} {v : Nat} (hv : v ∈ vertices es) :
    copies v ⊆ vertices (lifted es) := by
  obtain ⟨e,he,side⟩ := vertices_iff.mp hv
  have f : (leftCopy e.1,rightCopy e.2) ∈ lifted es := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  have r : (leftCopy e.2,rightCopy e.1) ∈ lifted es := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  have a (e₁ e₂ : Nat × Nat) (hf : e₁ ∈ lifted es) (hr : e₂ ∈ lifted es)
      (x : Nat) (h₁ : leftCopy v = e₁.1) (h₂ : rightCopy v = e₂.2) (hx : x ∈ copies v) :
      x ∈ vertices (lifted es) := by
    simp only [copies,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · exact vertices_iff.mpr ⟨e₁,hf,.inl h₁⟩
    · exact vertices_iff.mpr ⟨e₂,hr,.inr h₂⟩
  intro x hx
  rcases side with eq | eq
  · exact a _ _ f r x (congrArg leftCopy eq) (congrArg rightCopy eq) hx
  · exact a _ _ r f x (congrArg leftCopy eq) (congrArg rightCopy eq) hx

theorem both_mem {es : Edges} {s : Finset Nat} {v : Nat} :
    v ∈ both es s ↔ v ∈ vertices es ∧ (copies v).toFinset ⊆ s := by
  simp only [both,leftSet,rightSet,Finset.mem_inter,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨⟨inside,l⟩,_,r⟩
    refine ⟨inside,fun x hx => ?_⟩
    simpa [copies] using (show x = leftCopy v ∨ x = rightCopy v from by
      simpa [copies] using (List.mem_toFinset.mp hx)).elim (fun eq => eq.symm ▸ l) (fun eq => eq.symm ▸ r)
  · rintro ⟨inside,subset⟩
    exact ⟨⟨inside,subset (by simp [copies])⟩,⟨inside,subset (by simp [copies])⟩⟩

private theorem either_in {es : Edges} {s : Finset Nat} :
    either es s ⊆ (vertices es).toFinset :=
  Finset.union_subset (fun _ h => (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).1)

private theorem both_in {es : Edges} {s : Finset Nat} :
    both es s ⊆ either es s :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_inter.mp h).1

private theorem forced_neighbor {es : Edges} {s : Finset Nat} (best : Optimal es s)
    {x y : Nat} (outside : x ∉ either es s)
    (edge : (x,y) ∈ es ∨ (y,x) ∈ es) : y ∈ both es s := by
  have directions {a b : Nat} (he : (a,b) ∈ es) :
      (a ∈ leftSet es s ∨ b ∈ rightSet es s) ∧ (b ∈ leftSet es s ∨ a ∈ rightSet es s) :=
    packed_cover.mp ((cover_pack best.inside).symm ▸ best.hits) (a,b) he
  have left : x ∉ leftSet es s := fun h => outside (Finset.mem_union_left _ h)
  have right : x ∉ rightSet es s := fun h => outside (Finset.mem_union_right _ h)
  rcases edge with forward | reverse
  · obtain ⟨f,r⟩ := directions forward
    exact Finset.mem_inter.mpr ⟨r.resolve_right right,f.resolve_left left⟩
  · obtain ⟨r,f⟩ := directions reverse
    exact Finset.mem_inter.mpr ⟨r.resolve_right right,f.resolve_left left⟩

theorem repair_cover {es : Edges} {s t : Finset Nat} (best : Optimal es s) (hit : edgeCover es t) :
    ∃ u : Finset Nat,edgeCover es u ∧ both es s ⊆ u ∧ u.card ≤ t.card := by
  let d := either es s
  let a := both es s
  let u := (t ∩ d) ∪ a
  have pick {x y : Nat} (edge : (x,y) ∈ es ∨ (y,x) ∈ es) (paid : x ∈ t) :
      x ∈ u ∨ y ∈ u := by
    by_cases kept : x ∈ d
    · exact .inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨paid,kept⟩))
    · exact .inr (Finset.mem_union_right _ (forced_neighbor best kept edge))
  refine ⟨u,fun e he => ?_,Finset.subset_union_right,?_⟩
  · rcases hit e he with h | h
    · exact pick (.inl he) h
    · exact (pick (.inr he) h).symm
  · have inter : (t ∩ d) ∩ a = t ∩ a := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨ht,_⟩,ha⟩ => ⟨ht,ha⟩,fun ⟨ht,ha⟩ => ⟨⟨ht,both_in ha⟩,ha⟩⟩
    have count := Finset.card_union_add_card_inter (t ∩ d) a
    rw [inter] at count
    have partition := Finset.card_sdiff_add_card_inter t d
    have charge := persistence_count best hit
    change a.card ≤ (t ∩ a).card+(t \ d).card at charge
    change u.card+(t ∩ a).card = (t ∩ d).card+a.card at count
    change u.card ≤ t.card
    omega

theorem single_exact {es : Edges} {s : Finset Nat} {v n : Nat}
    (best : Optimal es s) (pin : v ∈ both es s) (rest : Exact (drop es [v]) n) : Exact es (1+n) := by
  have inside : [v] ⊆ vertices es := by
    intro x hx
    exact (List.mem_singleton.mp hx).symm ▸ (both_mem.mp pin).1
  obtain ⟨⟨t,legal,_,hit,count⟩,lower⟩ := Pivot.force_exact (force := [v]) (by simp) inside rest
  refine ⟨⟨t,legal,hit,count⟩,fun u covers => ?_⟩
  obtain ⟨fixed,works,required,bound⟩ := repair_cover best covers
  have has : [v].toFinset ⊆ fixed := by simpa using required pin
  exact (lower fixed works has).trans bound

def eligible (g : Edges) (base v : Nat) : Bool :=
  ((pairMinimum (drop g (copies v))).map (2+·)) == some base

theorem eligible_exact {es : Edges} {base v : Nat} (minimum : pairMinimum (lifted es) = some base)
    (inside : v ∈ vertices es) :
    eligible (lifted es) base v = true ↔ ∃ s,Optimal es s ∧ v ∈ both es s := by
  have bip : Bipartite (drop (lifted es) (copies v)) :=
    Pivot.bipartite_mono (fun _ h => (drop_iff.mp h).1) (lifted_bipartite es)
  cases sub : pairMinimum (drop (lifted es) (copies v)) with
  | none => exact (((pair_minimum_none _).mp sub) bip).elim
  | some count =>
    obtain ⟨⟨w,_,hitW,sizeW⟩,lowerW⟩ := pair_minimum_exact minimum
    obtain ⟨⟨t,legal,pinsT,hitT,sizeT⟩,lowerT⟩ :=
      Pivot.force_exact (copies_nodup v) (copies_inside inside) (pair_minimum_exact sub)
    constructor
    · intro passed
      have eq : 2+count = base := by
        have matched := beq_iff_eq.mp passed
        simpa [eligible,sub] using matched
      have n : t.card = base := sizeT.trans eq
      exact ⟨t,⟨legal,hitT,fun r cover => n.symm ▸ lowerW r cover⟩,both_mem.mpr ⟨inside,pinsT⟩⟩
    · rintro ⟨s,best,hs⟩
      have a := lowerW t hitT
      have b := lowerT s best.hits (both_mem.mp hs).2
      have c := best.optimal w hitW
      have eq : 2+count = base := by simp only [copies,List.length_cons,List.length_nil] at sizeT b; omega
      simp [eligible,sub,eq]

def pick (es : Edges) : Option Nat :=
  let g := lifted es
  (pairMinimum g).elim none (fun base => (vertices es).find? (eligible g base))

theorem pick_some {es : Edges} {v : Nat} (answer : pick es = some v) :
    ∃ s,Optimal es s ∧ v ∈ both es s := by
  cases h : pairMinimum (lifted es) with
  | none => simp [pick,h] at answer
  | some base =>
    have found : (vertices es).find? (eligible (lifted es) base) = some v := by simpa [pick,h] using answer
    exact (eligible_exact h (List.mem_of_find?_eq_some found)).mp (List.find?_some found)

theorem pick_none (es : Edges) : pick es = none ↔ ∀ s,Optimal es s → both es s = ∅ := by
  cases h : pairMinimum (lifted es) with
  | none => exact (((pair_minimum_none _).mp h) (lifted_bipartite es)).elim
  | some base =>
    have body : pick es = (vertices es).find? (eligible (lifted es) base) := by simp [pick,h]
    rw [body,List.find?_eq_none]
    constructor
    · intro missed s optimal
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have inside := (both_mem.mp hv).1
      exact missed v inside ((eligible_exact h inside).mpr ⟨s,optimal,hv⟩)
    · intro all v inside passed
      obtain ⟨s,optimal,hv⟩ := (eligible_exact h inside).mp passed
      simp [all s optimal] at hv

def extra (es : Edges) : Option Packet := (pick es).map (fun v => (drop es [v],1))

theorem extra_rule {es : Edges} {q : Packet} (answer : extra es = some q) :
    Leaves.Closure.Joint.Rule es q := by
  cases h : pick es with
  | none => simp [extra,h] at answer
  | some v =>
    have eq : (drop es [v],1) = q := by simpa [extra,h] using answer
    subst q
    obtain ⟨s,best,pin⟩ := pick_some h
    have inside := (both_mem.mp pin).1
    have sub := Pivot.vertices_mono (a := drop es [v]) (b := es) (fun _ h => (drop_iff.mp h).1)
    have missing : v ∉ vertices (drop es [v]) := by
      intro used
      obtain ⟨e,he,side⟩ := vertices_iff.mp used
      obtain ⟨_,a,b⟩ := drop_iff.mp he
      exact side.elim (fun eq => a (by simpa using eq.symm)) (fun eq => b (by simpa using eq.symm))
    have length (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    refine ⟨List.length_filter_le _ _,sub,?_,Nat.zero_lt_succ _,single_exact best pin⟩
    have plus : insert v (vertices (drop es [v])).toFinset ⊆ (vertices es).toFinset := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | other
      · exact List.mem_toFinset.mpr inside
      · exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp other))
    have count := Finset.card_le_card plus
    rwa [Finset.card_insert_of_notMem (by simpa using missing),length,length] at count

def Tight (es : Edges) (i h : Finset Nat) : Prop :=
  i.Nonempty ∧ i ⊆ (vertices es).toFinset ∧ h ⊆ (vertices es).toFinset ∧ Disjoint i h ∧
    (∀ e ∈ es,(e.1 ∈ i → e.2 ∈ h) ∧ (e.2 ∈ i → e.1 ∈ h)) ∧ h.card ≤ i.card

theorem tight_copies {es : Edges} {a b : Finset Nat}
    (left : a ⊆ (vertices es).toFinset) (right : b ⊆ (vertices es).toFinset) :
    packed a b ⊆ (vertices (lifted es)).toFinset := by
  intro x hx
  simp only [packed,Finset.mem_union,Finset.mem_image] at hx
  rcases hx with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact List.mem_toFinset.mpr (copies_inside (List.mem_toFinset.mp (left hv)) (by simp [copies]))
  · exact List.mem_toFinset.mpr (copies_inside (List.mem_toFinset.mp (right hv)) (by simp [copies]))

private theorem full_left_cover (es : Edges) :
    edgeCover (lifted es) (packed (vertices es).toFinset ∅) :=
  packed_cover.mpr fun e he =>
    ⟨.inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)),
     .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩))⟩

private theorem no_pins_full {es : Edges} {s : Finset Nat} (best : Optimal es s)
    (empty : both es s = ∅) : either es s = (vertices es).toFinset := by
  apply Finset.Subset.antisymm either_in
  intro x hx
  by_contra outside
  obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
  have pay : ∃ y,y ∈ both es s := by
    rcases side with rfl | rfl
    · exact ⟨e.2,forced_neighbor best outside (.inl he)⟩
    · exact ⟨e.1,forced_neighbor best outside (.inr he)⟩
  simp [empty] at pay

theorem stalled_lifted_exact {es : Edges} (stopped : pick es = none) :
    Exact (lifted es) (vertices es).toFinset.card := by
  let s := (MatchingCover.recover (lifted es)).toFinset
  have best : Optimal es s := recovered_optimal es
  have empty := (pick_none es).mp stopped s best
  have count := profile_card best.inside
  rw [no_pins_full best empty,empty,Finset.card_empty,Nat.add_zero] at count
  exact ⟨⟨s,best.inside,best.hits,count⟩,fun u hu => count ▸ best.optimal u hu⟩

theorem stalled_strict_bound {es : Edges} {t : Finset Nat} (stop : pick es = none)
    (active : es ≠ []) (hit : edgeCover es t) : (vertices es).toFinset.card < 2*t.card := by
  let vset := (vertices es).toFinset
  let selected := t ∩ vset
  let s := packed selected selected
  have useLeft {e : Nat × Nat} (he : e ∈ es) (hx : e.1 ∈ t) : e.1 ∈ selected :=
    Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩
  have useRight {e : Nat × Nat} (he : e ∈ es) (hy : e.2 ∈ t) : e.2 ∈ selected :=
    Finset.mem_inter.mpr ⟨hy,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩
  have covers (e : Nat × Nat) (he : e ∈ es) : e.1 ∈ selected ∨ e.2 ∈ selected :=
    (hit e he).imp (useLeft he) (useRight he)
  have hits : edgeCover (lifted es) s := packed_cover.mpr (fun e he => ⟨covers e he,(covers e he).symm⟩)
  have lower := (stalled_lifted_exact stop).2
  have exactSize (hs : 2*t.card ≤ vset.card) : s.card ≤ vset.card := by
    have bound : selected.card ≤ t.card := Finset.card_le_card Finset.inter_subset_left
    change (packed selected selected).card ≤ vset.card
    rw [packed_card]
    omega
  by_contra h
  have best : Optimal es s :=
    ⟨tight_copies Finset.inter_subset_right Finset.inter_subset_right,hits,
      fun u hu => (exactSize (Nat.le_of_not_gt h)).trans (lower u hu)⟩
  obtain ⟨e,he⟩ : ∃ e,e ∈ es := List.exists_mem_of_ne_nil _ active
  obtain ⟨v,paid⟩ : ∃ v,v ∈ selected := (covers e he).elim
    (fun left => ⟨e.1,left⟩) (fun right => ⟨e.2,right⟩)
  have l : leftCopy v ∈ s := left_mem.mpr paid
  have r : rightCopy v ∈ s := right_mem.mpr paid
  have bothPaid : v ∈ both es s := by
    refine both_mem.mpr ⟨List.mem_toFinset.mp (Finset.mem_inter.mp paid).2,?_⟩
    intro w hw
    have side : w = leftCopy v ∨ w = rightCopy v := by simpa [copies] using List.mem_toFinset.mp hw
    rcases side with rfl | rfl
    · exact l
    · exact r
  rw [(pick_none es).mp stop s best] at bothPaid
  exact Finset.notMem_empty _ bothPaid

theorem tight_of_pin {es : Edges} {s : Finset Nat} {v : Nat} (best : Optimal es s)
    (pin : v ∈ both es s) :
    Tight es ((vertices es).toFinset \ either es s) (both es s) := by
  let source := (vertices es).toFinset
  let chosen := either es s
  let head := both es s
  let omitted := source \ chosen
  have balance := Finset.card_sdiff_add_card_inter source chosen
  rw [Finset.inter_eq_right.mpr either_in] at balance
  have compare := best.optimal _ (full_left_cover es)
  rw [profile_card best.inside,packed_card,Finset.card_empty,Nat.add_zero] at compare
  have a : head.card ≤ omitted.card := by
    change omitted.card+chosen.card = source.card at balance
    change chosen.card+head.card ≤ source.card at compare
    omega
  have nonempty : omitted.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le
    (Finset.card_pos.mpr ⟨v,pin⟩) a)
  refine ⟨nonempty,Finset.sdiff_subset,both_in.trans either_in,?_,?_,a⟩
  · exact Finset.disjoint_left.mpr (fun _ hi hh => (Finset.mem_sdiff.mp hi).2 (both_in hh))
  · intro e he
    exact ⟨fun hi => forced_neighbor best (Finset.mem_sdiff.mp hi).2 (.inl he),
      fun hi => forced_neighbor best (Finset.mem_sdiff.mp hi).2 (.inr he)⟩

theorem pick_none_tight (es : Edges) : pick es = none ↔ ¬∃ i h,Tight es i h := by
  constructor
  · intro stop
    rintro ⟨i,h,nonempty,within_i,within_h,separate,normal,small⟩
    let source := (vertices es).toFinset
    let p := packed (source \ i) h
    let t := (MatchingCover.recover (lifted es)).toFinset
    have best : Optimal es t := recovered_optimal es
    have all := (pick_none es).mp stop
    have full := no_pins_full best (all t best)
    have size := profile_card best.inside
    rw [full,all t best,Finset.card_empty,Nat.add_zero] at size
    have hits : edgeCover (lifted es) p := packed_cover.mpr fun e he => by
      have side (v w : Nat) (active : v ∈ source) (neighbor : v ∈ i → w ∈ h) :
          v ∈ source \ i ∨ w ∈ h := by
        by_cases used : v ∈ i
        · exact .inr (neighbor used)
        · exact .inl (Finset.mem_sdiff.mpr ⟨active,used⟩)
      exact ⟨side _ _ (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)) (normal e he).1,
        side _ _ (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)) (normal e he).2⟩
    have partition := Finset.card_sdiff_add_card_inter source i
    rw [Finset.inter_eq_right.mpr within_i] at partition
    have notLarger : p.card ≤ t.card := by
      change (packed (source \ i) h).card ≤ t.card
      rw [packed_card,size]
      change (source \ i).card+h.card ≤ source.card
      omega
    have other : Optimal es p :=
      ⟨tight_copies Finset.sdiff_subset within_h,hits,fun u hu => notLarger.trans (best.optimal u hu)⟩
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨edge,he,endpoint⟩ := vertices_iff.mp (List.mem_toFinset.mp (within_i hx))
    have selected : h.Nonempty := by
      rcases endpoint with rfl | rfl
      · exact ⟨edge.2,(normal edge he).1 hx⟩
      · exact ⟨edge.1,(normal edge he).2 hx⟩
    obtain ⟨v,hv⟩ := selected
    have vl : v ∈ source \ i :=
      Finset.mem_sdiff.mpr ⟨within_h hv,fun bad => Finset.disjoint_left.mp separate bad hv⟩
    have l : leftCopy v ∈ p := left_mem.mpr vl
    have r : rightCopy v ∈ p := right_mem.mpr hv
    have pin : v ∈ both es p := by
      refine both_mem.mpr ⟨List.mem_toFinset.mp (within_h hv),?_⟩
      intro z hz
      have side : z = leftCopy v ∨ z = rightCopy v := by simpa [copies] using List.mem_toFinset.mp hz
      rcases side with rfl | rfl
      · exact l
      · exact r
    simp [all p other] at pin
  · intro noneTight
    apply (pick_none es).mpr
    intro s best
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v pin
    exact noneTight ⟨_,_,tight_of_pin best pin⟩

def simplify (es : Edges) : Option Packet :=
  (DoubleCover.simplify es).orElse (fun _ => extra es)

theorem simplify_valid : Neighborhood.ValidRule simplify := by
  intro es q answer
  cases h : DoubleCover.simplify es with
  | none => exact extra_rule (by simpa [simplify,h] using answer)
  | some found => exact DoubleCover.simplify_valid (by simpa [simplify,h] using answer)

def close (es : Edges) : Packet := Neighborhood.run simplify es

theorem close_exact {es : Edges} {n : Nat} (rest : Exact (close es).1 n) : Exact es ((close es).2+n) :=
  Neighborhood.run_exact simplify_valid rest

theorem close_stops (es : Edges) : pick (close es).1 = none := by
  have stopped := Neighborhood.run_stops simplify_valid es
  change (DoubleCover.simplify (close es).1).orElse (fun _ => extra (close es).1) = none at stopped
  have fresh : extra (close es).1 = none := by
    cases h : DoubleCover.simplify (close es).1 <;> simp [h] at stopped
    exact stopped
  cases h : pick (close es).1 <;> simp [extra,h] at fresh ⊢

theorem close_no_tight_pair (es : Edges) : ¬∃ i h,Tight (close es).1 i h :=
  (pick_none_tight _).mp (close_stops es)

theorem close_lifted_exact (es : Edges) :
    Exact (lifted (close es).1) (vertices (close es).1).toFinset.card :=
  stalled_lifted_exact (close_stops es)

theorem close_strict_bound {es : Edges} {n : Nat}
    (active : (close es).1 ≠ []) (best : Exact (close es).1 n) :
    (vertices (close es).1).toFinset.card < 2*n := by
  obtain ⟨t,_,hit,size⟩ := best.1
  exact size ▸ stalled_strict_bound (close_stops es) active hit

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie
