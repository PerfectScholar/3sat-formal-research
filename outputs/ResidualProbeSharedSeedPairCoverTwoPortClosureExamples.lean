import ResidualProbeSharedSeedPairCoverTwoPortClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Closure.Examples

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (inner need score LocalMin)

private def leftLeaves : List Nat := [3,4,5,6]
private def rightLeaves : List Nat := [8,9,10,11]
private def star (c : Nat) (leaves : List Nat) : Edges := leaves.map (c, ·)
private def graph : Edges :=
  [(0,1),(0,2),(1,2),(0,7),(1,7)] ++ star 2 leftLeaves ++ star 7 rightLeaves
private def leftPart : List Nat := [3,4,5,2,6]
private def rightPart : List Nat := [8,9,10,7,11]
private def original : WeightedQuery := ((graph,[(2,3),(7,5)]),0)
private def first : WeightedQuery := contract original leftPart 0 1 (slotNames leftPart) (0,3,3,3)
private def second : WeightedQuery := contract first rightPart 0 1 (slotNames rightPart) (0,5,5,5)
private def storedMass (q : WeightedQuery) : Nat := (q.1.2.map Prod.snd).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 700000

private theorem star_profile {q : WeightedQuery} {xs leaves : List Nat} {c w : Nat}
    (layout : inner q.1.1 xs = star c leaves)
    (left : need q.1.1 xs 0 = [c]) (right : need q.1.1 xs 1 = [c])
    (center : c ∈ xs) (leafScope : leaves ⊆ xs) (different : c ∉ leaves)
    (weight : readWeight q.1.2 c = w)
    (allZero : (xs.filter (· != c)).all (fun x => readWeight q.1.2 x == 0) = true) :
    Profile q.1.1 q.1.2 xs 0 1 (0,w,w,w) := by
  let rest := xs.toFinset.erase c
  have free : score q.1.2 rest = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have live : x ∈ xs.filter (· != c) := List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hx'.2,by simp [hx'.1]⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp allZero x live)
  have one : score q.1.2 ({c} : Finset Nat) = w := by simpa [score] using weight
  have leavesCover : edgeCover (inner q.1.1 xs) rest := by
    rw [layout]
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact .inr (Finset.mem_erase.mpr ⟨fun h => different (h ▸ hx),List.mem_toFinset.mpr (leafScope hx)⟩)
  have centerCover : edgeCover (inner q.1.1 xs) ({c} : Finset Nat) := by
    rw [layout]
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact .inl (Finset.mem_singleton_self _)
  have absent : LocalMin q.1.1 q.1.2 xs ∅ 0 :=
    ⟨⟨rest,⟨Finset.erase_subset _ _,Finset.empty_subset _,leavesCover⟩,free⟩,fun _ _ => Nat.zero_le _⟩
  have present : LocalMin q.1.1 q.1.2 xs {c} w :=
    ⟨⟨{c},⟨Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr center),Finset.Subset.rfl,centerCover⟩,one⟩,
      fun _ h => one ▸ Finset.sum_le_sum_of_subset h.2.1⟩
  intro x y
  cases x <;> cases y
  · simpa [pins,atMask] using absent
  · simpa [pins,atMask,right] using present
  · simpa [pins,atMask,left] using present
  · simpa [pins,atMask,left,right,List.toFinset_append] using present

attribute [local irreducible] RookRecovery.recover RookNestedCut.replay

private theorem star_compiles {c : Nat} {leaves : List Nat}
    (live : c ∈ vertices (star c leaves))
    (component : Components.split (star c leaves) = [star c leaves]) :
    ∃ ps, RookNestedCut.compile (star c leaves) = some ps := by
  have clears : Pivot.drop (star c leaves) [c] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨raw,out,_⟩ := Pivot.drop_iff.mp he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp raw
    exact out (by simp)
  have listed : [c] ∈ RookCliqueCut.cuts (star c leaves) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem live))
  have valid : RookCliqueCut.clique (star c leaves) [c] = true := by simp [RookCliqueCut.clique]
  have yes : RookNestedCut.offer (star c leaves) [c] = some (star c leaves,[c],[]) := by
    have empty : RookCliqueCut.prepare [] = some [] := by decide +kernel
    simp [RookNestedCut.offer,valid,clears,empty]
  have compiles : ∃ p, RookNestedCut.compileOne (star c leaves) = some p := by
    cases found : RookNestedCut.compileOne (star c leaves) with
    | some p => exact ⟨p,rfl⟩
    | none =>
      have absent := List.findSome?_eq_none_iff.mp found [c] listed
      rw [yes] at absent
      contradiction
  obtain ⟨p,eq⟩ := compiles
  exact ⟨[p],by simp [RookNestedCut.compile,component,eq,RookNestedCut.pack]⟩

private theorem quote_exact {q : WeightedQuery} {xs : List Nat} {t : Prices}
    (guard : ((CoverPlateau.ports q.1.1 xs == [0,1]) && decide (4 < xs.length) &&
      (xs == xs.dedup)) = true)
    (available : ∃ ps, RookNestedCut.compile (inner q.1.1 xs) = some ps)
    (profile : Profile q.1.1 q.1.2 xs 0 1 t) :
    summarize q (0,1) xs = some ((xs,(0,1)),slotNames xs,t) := by
  obtain ⟨ps,built⟩ := available
  have measured := from_plan_exact (weights := q.1.2) 0 1 built
  have agree (x y : Bool) : atMask (fromPlan q.1.1 q.1.2 xs 0 1 ps) x y = atMask t x y := by
    obtain ⟨s,hs,cs⟩ := (measured x y).exists_cover
    obtain ⟨r,hr,cr⟩ := (profile x y).exists_cover
    exact Nat.le_antisymm (cr ▸ (measured x y).lower r hr) (cs ▸ (profile x y).lower s hs)
  have equal : fromPlan q.1.1 q.1.2 xs 0 1 ps = t := Prod.ext (agree false false)
    (Prod.ext (agree true false) (Prod.ext (agree false true) (agree true true)))
  simp only [summarize,guard,ite_true,built,Option.map_some,Option.some.injEq]
  exact congrArg (fun p => ((xs,(0,1)),slotNames xs,p)) equal

private theorem first_quote :
    summarize original (0,1) leftPart = some ((leftPart,(0,1)),slotNames leftPart,(0,3,3,3)) := by
  have inside : inner original.1.1 leftPart = star 2 leftLeaves := by decide +kernel
  apply quote_exact (by decide +kernel)
  · rw [inside]
    exact star_compiles (by decide +kernel) (by decide +kernel)
  · exact star_profile inside (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem second_quote :
    summarize first (0,1) rightPart = some ((rightPart,(0,1)),slotNames rightPart,(0,5,5,5)) := by
  have inside : inner first.1.1 rightPart = star 7 rightLeaves := by decide +kernel
  apply quote_exact (by decide +kernel)
  · rw [inside]
    exact star_compiles (by decide +kernel) (by decide +kernel)
  · exact star_profile inside (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

attribute [local irreducible] summarize atPorts atLeft discover regions reduce

theorem first_step : step (some original) = some first := by
  have pieces : regions original.1.1 (0,1) = [leftPart,rightPart] := by
    unfold regions
    decide +kernel
  have firstPort : atPorts original (0,1) =
      some ((leftPart,(0,1)),slotNames leftPart,(0,3,3,3)) := by
    unfold atPorts
    rw [pieces]
    simp only [List.findSome?_cons,first_quote]
  have empty : atPorts original (0,0) = none := by
    unfold atPorts
    apply List.findSome?_eq_none_iff.mpr
    intro xs inParts
    cases eq : summarize original (0,0) xs with
    | none => rfl
    | some o =>
      obtain ⟨same,ports,_,_,_,_,_⟩ := summarize_exact eq
      rw [same] at ports
      have unique : (CoverPlateau.ports original.1.1 xs).Nodup :=
        (List.nodup_dedup _).filter _
      change CoverPlateau.ports original.1.1 xs = [0,0] at ports
      rw [ports] at unique
      simp at unique
  have order : vertices original.1.1 = [0,1,3,4,5,2,6,8,9,10,7,11] := by decide +kernel
  have starts : atLeft original 0 = some ((leftPart,(0,1)),slotNames leftPart,(0,3,3,3)) := by
    unfold atLeft
    rw [order]
    simp only [List.findSome?_cons,empty,firstPort]
  have found : discover original = some ((leftPart,(0,1)),slotNames leftPart,(0,3,3,3)) := by
    unfold discover
    rw [order]
    simp only [List.findSome?_cons,starts]
  simp only [step,Option.bind_some,reduce,found,Option.elim_some,commit,first]
  decide +kernel

private theorem still_available : (discover first).isSome = true := by
  have pieces : regions first.1.1 (0,1) = [rightPart,[3],[4],[5]] := by
    unfold regions
    decide +kernel
  have firstPort : atPorts first (0,1) =
      some ((rightPart,(0,1)),slotNames rightPart,(0,5,5,5)) := by
    unfold atPorts
    rw [pieces]
    simp only [List.findSome?_cons,second_quote]
  apply Option.isSome_iff_ne_none.mpr
  intro missing
  unfold discover at missing
  have empty : atLeft first 0 = none := List.findSome?_eq_none_iff.mp missing 0 (by decide +kernel)
  unfold atLeft at empty
  have noPort : atPorts first (0,1) = none := List.findSome?_eq_none_iff.mp empty 1 (by decide +kernel)
  exact Option.some_ne_none _ (firstPort.symm.trans noPort)

private theorem original_yes : weightedWithin original := by
  let pick : Finset Nat := {0,1,3,4,5,6,8,9,10,11}
  have covers : original.1.1.all (fun e => decide (e.1 ∈ pick ∨ e.2 ∈ pick)) = true := by decide +kernel
  exact ⟨pick,fun _ h => of_decide_eq_true (List.all_eq_true.mp covers _ h),by decide +kernel⟩

theorem actual_two_steps : ∃ rest : WeightedQuery,
    step (some original) = some first ∧ step (some first) = some rest ∧
    (vertices rest.1.1).toFinset.card < (vertices first.1.1).toFinset.card ∧ weightedWithin rest := by
  have firstYes : LeafCredit.Holds (some first) := first_step ▸ (step_exact (some original)).mpr original_yes
  have nextYes := (step_exact (some first)).mpr firstYes
  obtain ⟨o,offer⟩ := Option.isSome_iff_exists.mp still_available
  cases replaced : reduce first with
  | none =>
    change LeafCredit.Holds (reduce first) at nextYes
    rw [replaced] at nextYes
    exact False.elim nextYes
  | some rest =>
    refine ⟨rest,first_step,replaced,reduce_decreases offer replaced,?_⟩
    change LeafCredit.Holds (reduce first) at nextYes
    rw [replaced] at nextYes
    exact nextYes

theorem selected_replacements_keep_mass_while_rows_grow :
    mass original = 8 ∧ mass first = 8 ∧ mass second = 8 ∧
    storedMass original = 8 ∧ storedMass first = 14 ∧ storedMass second = 24 := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Closure.Examples
