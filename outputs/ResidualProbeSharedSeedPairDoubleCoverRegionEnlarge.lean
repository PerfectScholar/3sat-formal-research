import ResidualProbeSharedSeedPairDoubleCoverRegionAbsorb

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop)
open Function

def zeroChoice (g : Edges) (p : Price) : Option Block :=
  if p.2 == (vertices g).length then some (recoveredBlock g p.1) else none

def zeroBlock (g : Edges) : Option Block := (cheapest (prices g)).bind (zeroChoice g)

theorem zero_block_correct {g : Edges} {b : Block} (found : zeroBlock g = some b) : Region g b 0 := by
  cases selected : cheapest (prices g) with
  | none => simp [zeroBlock,selected] at found
  | some p =>
    have choice : zeroChoice g p = some b := by simpa [zeroBlock,selected] using found
    have ⟨live,noLoop,cost⟩ := prices_exact.mp (cheapest_correct selected).1
    by_cases exactPrice : p.2 = (vertices g).length
    · have eq : recoveredBlock g p.1 = b := by simpa [zeroChoice,exactPrice] using choice
      rw [← eq]
      exact recovered_region live noLoop (by simpa only [Nat.add_zero] using cost.symm.trans exactPrice)
    · simp [zeroChoice,exactPrice] at choice

theorem zero_block_exists {g : Edges} {b : Block} (full : relaxation g = (vertices g).length)
    (shape : Region g b 0) : (zeroBlock g).isSome := by
  have live := shape.sideLive shape.anchor
  have noLoop : (b.1,b.1) ∉ g := fun h => Finset.disjoint_left.mp shape.apart
    (List.mem_toFinset.mpr shape.anchor) (List.mem_toFinset.mpr ((shape.links _ h).1 shape.anchor))
  have listed : (b.1,paidRelaxation g (Pivot.neighbors g b.1)) ∈ prices g := prices_exact.mpr ⟨live,noLoop,rfl⟩
  have nonempty : prices g ≠ [] := fun h => List.not_mem_nil (h ▸ listed)
  obtain ⟨p,somePrice⟩ := Option.isSome_iff_exists.mp (cheapest_exists nonempty)
  have chosen := cheapest_correct somePrice
  obtain ⟨pLive,pLoop,priced⟩ := prices_exact.mp chosen.1
  have lower := omission_has_margin (full_relaxation_has_nonnegative_surplus full) pLive pLoop
  rw [← priced,Nat.add_zero] at lower
  have eq : p.2 = (vertices g).length := by
    by_contra different
    have stronger : SurplusAtLeast g 1 := by
      apply margin_from_omissions
      intro v live noLoop
      have here : (v,paidRelaxation g (Pivot.neighbors g v)) ∈ prices g := prices_exact.mpr ⟨live,noLoop,rfl⟩
      have less := chosen.2 _ here
      change p.2 ≤ paidRelaxation g (Pivot.neighbors g v) at less
      omega
    have fixed := (checked_one_iff_fixed g).mp ((margin_check_exact g 1).mpr stronger)
    exact (Tie.pick_none_tight g).mp fixed ⟨_,_,tight_of_zero_region shape⟩
  simp [zeroBlock,somePrice,zeroChoice,eq]

theorem zero_block_none_iff {g : Edges} (full : relaxation g = (vertices g).length) :
    zeroBlock g = none ↔ Tie.pick g = none := by
  rw [← no_zero_region_iff_pins_stop full]
  constructor
  · intro no
    rintro ⟨b,shape⟩
    have found := zero_block_exists full shape
    simp [no] at found
  · intro no
    cases found : zeroBlock g with
    | none => rfl
    | some b => exact (no ⟨b,zero_block_correct found⟩).elim

abbrev FillState := Option (RegionPlan × Bool)

def fillStep (g : Edges) (s : FillState) : FillState :=
  match s with
  | none => none
  | some (p,done) => if done then s else
    match zeroBlock (drop g p.2.2.2) with
    | none => some (p,true)
    | some extra => some ((p.1,absorb p.2 extra),false)

def fillFuel (g : Edges) : Nat := (vertices g).length+1

def fillStart (g : Edges) : FillState := (plan g).map fun p => (p,false)

def fillRun (g : Edges) : FillState := ((fillStep g)^[fillFuel g]) (fillStart g)

def enlargedPlan (g : Edges) : Option RegionPlan := (fillRun g).map Prod.fst

def headFits (g : Edges) (b : Block) (k : Nat) : Prop :=
  b.2.2.length ≤ k ∧ Tie.FixedPoint.within (drop g b.2.2,k-b.2.2.length)

private theorem forward_step {g : Edges} {p : RegionPlan} {done : Bool}
    (minimum : SurplusAtLeast g p.1) (ok : Region g p.2 p.1) :
    ∃ r done', fillStep g (some (p,done)) = some (r,done') ∧
      r.1 = p.1 ∧ Region g r.2 r.1 ∧ p.2.2.1 ⊆ r.2.2.1 ∧ p.2.2.2 ⊆ r.2.2.2 ∧
      (∀ k, headFits g p.2 k ↔ headFits g r.2 k) ∧
      (done' = false → done = false ∧ p.2.2.2.length < r.2.2.2.length) := by
  cases done
  · cases found : zeroBlock (drop g p.2.2.2) with
    | none =>
      exact ⟨p,true,by simp [fillStep,found],rfl,ok,fun _ h => h,fun _ h => h,fun _ => Iff.rfl,by simp⟩
    | some c =>
      have tail := zero_block_correct found
      have live : 0 < c.2.1.length := List.length_pos_iff.mpr (fun empty => by
        have h := tail.anchor
        simp [empty] at h)
      have large : 0 < c.2.2.length := by rw [tail.headLength]; exact live
      refine ⟨(p.1,absorb p.2 c),false,by simp [fillStep,found],rfl,absorb_region ok tail,
        fun _ h => List.mem_append_left _ h,fun _ h => List.mem_append_left _ h,
        fun _ => absorbed_head_equivalent ok minimum tail,fun _ => ⟨rfl,?_⟩⟩
      simp only [absorb,List.length_append]
      omega
  · exact ⟨p,true,rfl,rfl,ok,fun _ h => h,fun _ h => h,fun _ => Iff.rfl,by simp⟩

private theorem forward_run {g : Edges} {p : RegionPlan} (minimum : SurplusAtLeast g p.1)
    (ok : Region g p.2 p.1) (i : Nat) :
    ∃ r done, ((fillStep g)^[i]) (some (p,false)) = some (r,done) ∧
      r.1 = p.1 ∧ Region g r.2 r.1 ∧ p.2.2.1 ⊆ r.2.2.1 ∧ p.2.2.2 ⊆ r.2.2.2 ∧
      (∀ k, headFits g p.2 k ↔ headFits g r.2 k) ∧
      (done = false → p.2.2.2.length+i ≤ r.2.2.2.length) ∧
      (done = true → zeroBlock (drop g r.2.2.2) = none) := by
  induction i with
  | zero => exact ⟨p,false,rfl,rfl,ok,fun _ h => h,fun _ h => h,fun _ => Iff.rfl,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨r,done,state,marginEq,shape,side,head,budget,progress,stop⟩ := ih
    have same : SurplusAtLeast g r.1 := marginEq.symm ▸ minimum
    obtain ⟨next,done',step,nextEq,good,newSide,newHead,exactHead,grows⟩ := forward_step same shape
    refine ⟨next,done',?_,nextEq.trans marginEq,good,fun _ h => newSide (side h),fun _ h => newHead (head h),
      fun k => (budget k).trans (exactHead k),?_,?_⟩
    · rw [iterate_succ_apply',state,step]
    · intro active
      obtain ⟨before,larger⟩ := grows active
      have smaller := progress before
      omega
    · intro finished
      cases done
      · cases hop : zeroBlock (drop g r.2.2.2) with
        | none =>
          have eq : some (r,true) = some (next,done') := by simpa [fillStep,hop] using step
          have sameRegion : r = next := congrArg Prod.fst (Option.some.inj eq)
          simpa only [sameRegion] using hop
        | some b =>
          have eq : some ((r.1,absorb r.2 b),false) = some (next,done') := by simpa [fillStep,hop] using step
          have impossible : false = done' := congrArg Prod.snd (Option.some.inj eq)
          simp [finished] at impossible
      · have eq : some (r,true) = some (next,done') := step
        have sameRegion : r = next := congrArg Prod.fst (Option.some.inj eq)
        simpa only [sameRegion] using stop rfl

theorem fill_state_valid {g : Edges} {i : Nat} {p : RegionPlan} {done : Bool}
    (found : ((fillStep g)^[i]) (fillStart g) = some (p,done)) : Region g p.2 p.1 := by
  cases source : plan g with
  | none =>
    have stays : fillStep g none = none := rfl
    simp [fillStart,source,iterate_fixed stays] at found
  | some q =>
    obtain ⟨_,_,margin,shape⟩ := plan_correct source
    obtain ⟨r,flag,state,_,good,_,_,_,_,_⟩ := forward_run margin shape i
    have same : some (r,flag) = some (p,done) := state.symm.trans (by simpa [fillStart,source] using found)
    have eq : r = p := congrArg Prod.fst (Option.some.inj same)
    exact eq ▸ good

theorem enlarged_plan_correct {g : Edges} {p : RegionPlan} (source : plan g = some p) :
    ∃ r, enlargedPlan g = some r ∧ r.1 = p.1 ∧ Region g r.2 r.1 ∧
      p.2.2.1 ⊆ r.2.2.1 ∧ p.2.2.2 ⊆ r.2.2.2 ∧
      (∀ k, headFits g p.2 k ↔ headFits g r.2 k) ∧ Tie.pick (drop g r.2.2.2) = none := by
  obtain ⟨_,_,margin,shape⟩ := plan_correct source
  obtain ⟨r,done,state,cost,ok,side,head,budget,progress,stopped⟩ := forward_run margin shape (fillFuel g)
  have finished : done = true := by
    cases h : done
    · have lower := progress h
      have upper := ok.headUnique.length_le_of_subset ok.headLive
      unfold fillFuel at lower
      omega
    · rfl
  have data : fillRun g = some (r,done) := by simpa [fillRun,fillStart,source] using state
  have full := (head_child_names ok (cost.symm ▸ margin)).2
  exact ⟨r,by simp [enlargedPlan,data],cost,ok,side,head,budget,(zero_block_none_iff full).mp (stopped finished)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
