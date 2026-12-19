import ResidualProbeSharedSeedPairDoubleCoverArticulationNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices

open Pivot (Exact drop drop_iff)
open Articulation (localPins local_pins_exact)

def ForcedWithin (h : Edges) (pins : List Nat) (k : Nat) : Prop :=
  ∃ s : Finset Nat, edgeCover h s ∧ pins.toFinset ⊆ s ∧ s.card ≤ k

def forcedCost (h : Edges) (pins : List Nat) : Nat :=
  pins.length+minimumCost (drop h pins)

private def withLoops (h : Edges) (pins : List Nat) : Edges :=
  h++pins.map fun x => (x,x)

private theorem loops_cover {h : Edges} {pins : List Nat} {s : Finset Nat} :
    edgeCover (withLoops h pins) s ↔ edgeCover h s ∧ pins.toFinset ⊆ s := by
  constructor
  · intro cover
    refine ⟨fun e he => cover e (List.mem_append_left _ he),?_⟩
    intro x hx
    have loop := List.mem_append_right h (List.mem_map_of_mem (f := fun a => (a,a)) (List.mem_toFinset.mp hx))
    exact (cover (x,x) loop).elim id id
  · rintro ⟨cover,selected⟩ e he
    rcases List.mem_append.mp he with old | loop
    · exact cover e old
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp loop
      exact .inl (selected (List.mem_toFinset.mpr hx))

private theorem drop_loops (h : Edges) (pins : List Nat) :
    drop (withLoops h pins) pins = drop h pins := by
  unfold withLoops drop
  rw [List.filter_append]
  have empty : (pins.map fun x => (x,x)).filter
      (fun e => !(pins.contains e.1 || pins.contains e.2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨seen,ready⟩ := List.mem_filter.mp he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp seen
    simp [hx] at ready
  rw [empty,List.append_nil]

theorem forced_price_exact {pins : List Nat} (unique : pins.Nodup) (h : Edges) (k : Nat) :
    ForcedWithin h pins k ↔ forcedCost h pins ≤ k := by
  have active : pins ⊆ vertices (withLoops h pins) := by
    intro x hx
    exact vertices_iff.mpr ⟨(x,x),List.mem_append_right _ (List.mem_map_of_mem hx),.inl rfl⟩
  have use := Pivot.force_exact unique active (minimum_cost_exact (drop (withLoops h pins) pins))
  rw [drop_loops] at use
  obtain ⟨⟨s,_,required,hit,card⟩,lower⟩ := use
  constructor
  · rintro ⟨t,hitT,pinsT,bound⟩
    exact (lower t (loops_cover.mpr ⟨hitT,pinsT⟩) pinsT).trans bound
  · intro budget
    exact ⟨s,(loops_cover.mp hit).1,required,card.trans_le budget⟩

theorem base_le_forced_price (h : Edges) {pins : List Nat} (unique : pins.Nodup) :
    minimumCost h ≤ forcedCost h pins := by
  obtain ⟨s,hit,_,bound⟩ := (forced_price_exact unique h _).mpr le_rfl
  exact ((minimum_cost_exact h).2 s hit).trans bound

private theorem names_append (a b : Edges) :
    (vertices (a++b)).toFinset = (vertices a).toFinset ∪ (vertices b).toFinset := by
  ext x
  simp only [Finset.mem_union,List.mem_toFinset,vertices_iff,List.mem_append]
  aesop

private theorem pin_names (h : Edges) (pins : List Nat) :
    (localPins h pins).toFinset = pins.toFinset ∩ (vertices h).toFinset := by
  ext x
  simp [local_pins_exact]

private theorem sum_pin_counts (parts : List Edges) (pins : List Nat) (unique : pins.Nodup)
    (apart : parts.Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset) :
    (parts.map fun h => (localPins h pins).length).sum = (localPins parts.flatten pins).length := by
  have length_as_card (h : Edges) : (localPins h pins).toFinset.card = (localPins h pins).length :=
    List.toFinset_card_of_nodup (unique.filter _)
  induction parts with
  | nil => simp [Articulation.localPins,vertices]
  | cons a tail ih =>
    obtain ⟨left,rest⟩ := List.pairwise_cons.mp apart
    have disjoint : Disjoint (vertices a).toFinset (vertices tail.flatten).toFinset := by
      refine Finset.disjoint_left.mpr fun x xA xTail => ?_
      obtain ⟨e,he,used⟩ := vertices_iff.mp (List.mem_toFinset.mp xTail)
      obtain ⟨b,hb,edge⟩ := List.mem_flatten.mp he
      exact Finset.disjoint_left.mp (left b hb) xA
        (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,edge,used⟩))
    have split : (localPins (a++tail.flatten) pins).toFinset =
        (localPins a pins).toFinset ∪ (localPins tail.flatten pins).toFinset := by
      simp only [pin_names,names_append,Finset.inter_union_distrib_left]
    have pinsApart : Disjoint (localPins a pins).toFinset (localPins tail.flatten pins).toFinset := by
      rw [pin_names,pin_names]
      exact disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [List.map_cons,List.sum_cons,ih rest,List.flatten_cons,← length_as_card a,
      ← length_as_card tail.flatten,← length_as_card (a++tail.flatten),split,
      Finset.card_union_of_disjoint pinsApart]

def outsidePins (h : Edges) (pins : List Nat) : List Nat :=
  pins.filter fun x => !(vertices h).contains x

private theorem outside_add_inside (h : Edges) (pins : List Nat) :
    (outsidePins h pins).length+(localPins h pins).length = pins.length := by
  unfold outsidePins Articulation.localPins
  induction pins with
  | nil => rfl
  | cons x tail ih =>
    cases active : (vertices h).contains x <;>
      simp only [List.filter_cons,active,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons] <;>
      omega

private theorem drop_local (h : Edges) (pins : List Nat) :
    drop h (localPins h pins) = drop h pins := by
  unfold drop
  apply List.filter_congr
  intro e used
  have a : e.1 ∈ vertices h := vertices_iff.mpr ⟨e,used,.inl rfl⟩
  have b : e.2 ∈ vertices h := vertices_iff.mpr ⟨e,used,.inr rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp [local_pins_exact,a,b]

private theorem exact_unique {g h : Edges} {p q : Nat} (same : ∀ e, e ∈ g ↔ e ∈ h)
    (a : Exact g p) (b : Exact h q) : p = q := by
  obtain ⟨s,_,hitS,cardS⟩ := a.1
  obtain ⟨t,_,hitT,cardT⟩ := b.1
  have pLe := a.2 t (fun e he => hitT e ((same _).mp he))
  have qLe := b.2 s (fun e he => hitS e ((same _).mpr he))
  omega

theorem forced_price_sum (h : Edges) {pins : List Nat} (unique : pins.Nodup) :
    forcedCost h pins = (outsidePins h pins).length+
      ((Components.split h).map fun p => forcedCost p (localPins p pins)).sum := by
  let parts := Components.split h
  let rems := parts.map fun p => drop p (localPins p pins)
  have apart : rems.Pairwise (fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset) := by
    apply List.pairwise_map.mpr
    apply (Components.split_disjoint h).imp
    intro a b dis
    exact dis.mono (fun x hx => List.mem_toFinset.mpr (drop_vertex_names (List.mem_toFinset.mp hx)).1)
      (fun x hx => List.mem_toFinset.mpr (drop_vertex_names (List.mem_toFinset.mp hx)).1)
  have same (e : Nat × Nat) : e ∈ drop h pins ↔ e ∈ rems.flatten := by
    simp only [rems,List.mem_flatten,List.mem_map,exists_exists_and_eq_and]
    constructor
    · intro used
      obtain ⟨found,first,last⟩ := drop_iff.mp used
      obtain ⟨a,ha,edge⟩ := List.mem_flatten.mp ((Components.split_edges h e).mpr found)
      exact ⟨a,ha,by rw [drop_local]; exact drop_iff.mpr ⟨edge,first,last⟩⟩
    · rintro ⟨a,ha,used⟩
      rw [drop_local] at used
      obtain ⟨edge,first,last⟩ := drop_iff.mp used
      exact drop_iff.mpr ⟨(Components.split_edges h e).mp (List.mem_flatten.mpr ⟨a,ha,edge⟩),first,last⟩
  have remain := exact_unique same (minimum_cost_exact (drop h pins))
    (exact_sum_parts rems minimumCost apart (fun p _ => minimum_cost_exact p))
  have scans := sum_pin_counts parts pins unique (Components.split_disjoint h)
  have sameNames : (localPins parts.flatten pins).length = (localPins h pins).length := by
    have sameLists : localPins parts.flatten pins = localPins h pins := by
      unfold localPins
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,vertices_iff,parts,Components.split_edges]
    rw [sameLists]
  rw [sameNames] at scans
  have outside := outside_add_inside h pins
  have sum (as : List Edges) :
      (as.map fun p => forcedCost p (localPins p pins)).sum =
      (as.map fun p => (localPins p pins).length).sum+
        (as.map fun p => minimumCost (drop p (localPins p pins))).sum := by
    induction as with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,forcedCost]
      omega
  change forcedCost h pins = (outsidePins h pins).length+(parts.map fun p => forcedCost p (localPins p pins)).sum
  rw [sum,forcedCost,remain,scans]
  simp only [rems,List.map_map,Function.comp_def]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices
