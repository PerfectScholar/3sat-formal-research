import ResidualProbeSharedSeedPairDoubleCoverTie

/-! A size tie can conceal a valid pin, and its absence has a strict expansion certificate. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Function
open Pivot (Exact drop drop_iff)
open Leaves.Closure.Joint

private theorem minimum_after_drop {g : Edges} (valid : Bipartite g) (v : Nat) :
    ∃ n,pairMinimum (drop g [v]) = some n := by
  cases h : pairMinimum (drop g [v]) with
  | none => exact (((pair_minimum_none _).mp h) (Pivot.bipartite_mono (fun _ p => (drop_iff.mp p).1) valid)).elim
  | some n => exact ⟨n,rfl⟩

private theorem prefer_first {g : Edges} {l : Finset Nat} {e : Nat × Nat} (he : e ∈ g)
    (orientation : ∀ f ∈ g,f.1 ∈ l ∧ f.2 ∉ l) (bip : Bipartite g) (best : Exact g l.card) :
    MatchingCover.choose g e = e.1 ∧ Exact (drop g [e.1]) (l.erase e.1).card := by
  obtain ⟨a,ha⟩ := minimum_after_drop bip e.1
  obtain ⟨b,hb⟩ := minimum_after_drop bip e.2
  have left : [e.1] ⊆ vertices g := by simpa using vertices_iff.mpr ⟨e,he,Or.inl rfl⟩
  have right : [e.2] ⊆ vertices g := by simpa using vertices_iff.mpr ⟨e,he,Or.inr rfl⟩
  have becomes : edgeCover (drop g [e.1]) (l.erase e.1) := by
    intro f hf
    obtain ⟨old,apart,_⟩ := drop_iff.mp hf
    exact .inl (Finset.mem_erase.mpr ⟨fun eq => apart (List.mem_singleton.mpr eq),(orientation f old).1⟩)
  have aUpper := (pair_minimum_exact ha).2 _ becomes
  obtain ⟨⟨s,_,_,hitA,sizeA⟩,_⟩ := Pivot.force_exact (by simp) left (pair_minimum_exact ha)
  obtain ⟨⟨t,_,_,hitB,sizeB⟩,_⟩ := Pivot.force_exact (by simp) right (pair_minimum_exact hb)
  have aLower := best.2 s hitA
  have bLower := best.2 t hitB
  have partition := Finset.card_erase_add_one (orientation e he).1
  simp only [List.length_singleton] at sizeA sizeB
  have order : a ≤ b := by omega
  have eq : a = (l.erase e.1).card := by omega
  exact ⟨by simp [MatchingCover.choose,ha,hb,order],eq ▸ pair_minimum_exact ha⟩

private theorem iterate_first {g : Edges} {l : Finset Nat}
    (orientation : ∀ e ∈ g,e.1 ∈ l ∧ e.2 ∉ l) (bip : Bipartite g) (best : Exact g l.card)
    (fuel : Nat) (seen : List Nat) {v : Nat}
    (hv : v ∈ ((MatchingCover.tick^[fuel]) (g,seen)).2) : v ∈ l ∨ v ∈ seen := by
  induction fuel generalizing g l seen with
  | zero => exact .inr hv
  | succ fuel ih =>
    cases g with
    | nil =>
      rw [iterate_succ_apply] at hv
      exact ih orientation bip best seen hv
    | cons e tail =>
      let g := e :: tail
      obtain ⟨selected,remaining⟩ := prefer_first (g := g) List.mem_cons_self orientation bip best
      have step : MatchingCover.tick (g,seen) = (drop g [e.1],e.1 :: seen) := by
        change (drop g [MatchingCover.choose g e],MatchingCover.choose g e :: seen) = _
        rw [selected]
      change v ∈ ((MatchingCover.tick^[fuel+1]) (g,seen)).2 at hv
      rw [iterate_succ_apply,step] at hv
      have sides (f : Nat × Nat) (hf : f ∈ drop g [e.1]) :
          f.1 ∈ l.erase e.1 ∧ f.2 ∉ l.erase e.1 := by
        obtain ⟨old,left,_⟩ := drop_iff.mp hf
        obtain ⟨inLeft,outside⟩ := orientation f old
        exact ⟨Finset.mem_erase.mpr ⟨fun eq => left (List.mem_singleton.mpr eq),inLeft⟩,fun h =>
          outside (Finset.mem_erase.mp h).2⟩
      have smaller := Pivot.bipartite_mono (a := drop g [e.1]) (fun _ ph => (drop_iff.mp ph).1) bip
      rcases ih sides smaller remaining (e.1 :: seen) hv with new | previous
      · exact .inl (Finset.mem_erase.mp new).2
      · rcases List.mem_cons.mp previous with rfl | old
        · exact .inl (orientation e List.mem_cons_self).1
        · exact .inr old

theorem previous_empty_if_tight_bound {es : Edges} (best : Exact (lifted es) (vertices es).toFinset.card) :
    DoubleCover.extra es = none := by
  let l := packed (vertices es).toFinset ∅
  have sides (f : Nat × Nat) (hf : f ∈ lifted es) : f.1 ∈ l ∧ f.2 ∉ l := by
    obtain ⟨e,he,side⟩ := List.mem_flatMap.mp hf
    have a : e.1 ∈ (vertices es).toFinset := List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)
    have b : e.2 ∈ (vertices es).toFinset := List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at side
    rcases side with rfl | rfl <;> simp [l,a,b]
  have cost : l.card = (vertices es).toFinset.card := by simp [l,packed_card]
  have all {v : Nat} (hv : v ∈ MatchingCover.recover (lifted es)) : v ∈ l := by
    have found := iterate_first sides (lifted_bipartite es) (cost.symm ▸ best) (lifted es).length [] hv
    simpa using found
  have off : pins es (MatchingCover.recover (lifted es)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have flags : (MatchingCover.recover (lifted es)).contains (leftCopy v) = true ∧
        (MatchingCover.recover (lifted es)).contains (rightCopy v) = true := by
      simpa only [Bool.and_eq_true] using (List.mem_filter.mp hv).2
    have impossible := all (List.contains_iff_mem.mp flags.2)
    simp [l] at impossible
  simp [DoubleCover.extra,off]

def exampleGraph : Edges :=
  [(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(0,1)]

private def matching : Edges := [(0,5),(1,6),(2,7),(3,4)]

private theorem charge {m : Edges}
    (apart : m.Pairwise fun a b => a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)
    (s : Finset Nat) (hit : edgeCover m s) : m.length ≤ s.card := by
  induction m generalizing s with
  | nil => simp
  | cons e tail ih =>
    obtain ⟨headOK,tailOK⟩ := List.pairwise_cons.mp apart
    have pay (v : Nat) (side : v = e.1 ∨ v = e.2) (paid : v ∈ s) : (e :: tail).length ≤ s.card := by
      have tailHit : edgeCover tail (s.erase v) := by
        intro f hf
        obtain ⟨a,b,c,d⟩ := headOK f hf
        have x : f.1 ≠ v := side.elim (fun h => h.symm ▸ a.symm) (fun h => h.symm ▸ c.symm)
        have y : f.2 ≠ v := side.elim (fun h => h.symm ▸ b.symm) (fun h => h.symm ▸ d.symm)
        exact (hit f (List.mem_cons_of_mem _ hf)).imp
          (fun mem => Finset.mem_erase.mpr ⟨x,mem⟩) (fun mem => Finset.mem_erase.mpr ⟨y,mem⟩)
      have bound := ih tailOK _ tailHit
      have size := Finset.card_erase_add_one paid
      simp only [List.length_cons]
      omega
    exact (hit e List.mem_cons_self).elim (pay _ (.inl rfl)) (pay _ (.inr rfl))

theorem example_lifted : Exact (lifted exampleGraph) (vertices exampleGraph).toFinset.card := by
  let paid := packed (vertices exampleGraph).toFinset ∅
  have within : paid ⊆ (vertices (lifted exampleGraph)).toFinset := by decide +kernel
  have hits : edgeCover (lifted exampleGraph) paid := by unfold edgeCover; decide +kernel
  have count : paid.card = (vertices exampleGraph).toFinset.card := by simp [paid,packed_card]
  have sub : lifted matching ⊆ lifted exampleGraph := by decide +kernel
  have size : (lifted matching).length = (vertices exampleGraph).toFinset.card := by decide +kernel
  refine ⟨⟨paid,within,hits,count⟩,fun s hs => ?_⟩
  exact size ▸ charge (m := lifted matching) (by decide +kernel) s (fun e he => hs e (sub he))

private theorem stops_of_empty {es : Edges} (old : Neighborhood.Crown.simplify es = none)
    (batch : DoubleCover.extra es = none) : DoubleCover.simplify es = none := by
  simp [DoubleCover.simplify,old,batch]

theorem old_stops : DoubleCover.simplify exampleGraph = none :=
  stops_of_empty (by decide +kernel) (previous_empty_if_tight_bound example_lifted)

private theorem continues_of_tight {es : Edges} {i h : Finset Nat} (tight : Tight es i h)
    (old : DoubleCover.simplify es = none) :
    ∃ p,simplify es = some p ∧ Leaves.Closure.Joint.Rule es p := by
  cases found : pick es with
  | none => exact ((pick_none_tight _).mp found ⟨_,_,tight⟩).elim
  | some v =>
    have step : simplify es = some (drop es [v],1) := by simp [simplify,old,extra,found]
    exact ⟨_,step,simplify_valid step⟩

theorem new_continues : ∃ p,simplify exampleGraph = some p ∧ Leaves.Closure.Joint.Rule exampleGraph p := by
  have tight : Tight exampleGraph (Finset.range 8 \ Finset.range 4) (Finset.range 4) := by
    unfold Tight
    decide +kernel
  exact continues_of_tight tight old_stops

def triangle : Edges := [(0,1),(1,2),(2,0)]

theorem triangle_no_pin : pick triangle = none := by
  apply (pick_none_tight _).mpr
  rintro ⟨i,h,tight⟩
  let source := (vertices triangle).toFinset
  have all : ∀ a ∈ source.powerset,∀ b ∈ source.powerset,¬Tight triangle a b := by
    unfold Tight
    decide +kernel
  exact all _ (Finset.mem_powerset.mpr tight.2.1) _ (Finset.mem_powerset.mpr tight.2.2.1) tight

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.Coverage
