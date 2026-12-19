import ResidualProbeSharedSeedPairCoverTwoPortContract

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (ports inner)
open Gadget (Slots labels)

abbrev Ports := Nat × Nat
abbrev Offer := (List Nat × Ports) × Slots × Prices

def slotNames (xs : List Nat) : Slots :=
  (xs.getD 0 0,xs.getD 1 0,xs.getD 2 0,xs.getD 3 0)

theorem labels_take (xs : List Nat) (size : 4 ≤ xs.length) :
    labels (slotNames xs) = xs.take 4 := by
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ := xs <;>
    simp [slotNames,labels] at size ⊢

def quote (q : WeightedQuery) (uv : Ports) (xs : List Nat) (ps : RookNestedCut.Plan) : Offer :=
  ((xs,uv),slotNames xs,fromPlan q.1.1 q.1.2 xs uv.1 uv.2 ps)

def summarize (q : WeightedQuery) (uv : Ports) (xs : List Nat) : Option Offer :=
  if (ports q.1.1 xs == [uv.1,uv.2]) && decide (4 < xs.length) && (xs == xs.dedup)
  then (RookNestedCut.compile (inner q.1.1 xs)).map (quote q uv xs)
  else none

def Sound (q : WeightedQuery) (o : Offer) : Prop :=
  ports q.1.1 o.1.1 = [o.1.2.1,o.1.2.2] ∧
  (labels o.2.1).Nodup ∧ labels o.2.1 ⊆ o.1.1 ∧ o.1.1.Nodup ∧ 4 < o.1.1.length ∧
  Profile q.1.1 q.1.2 o.1.1 o.1.2.1 o.1.2.2 o.2.2

theorem summarize_exact {q : WeightedQuery} {uv : Ports} {xs : List Nat} {o : Offer}
    (h : summarize q uv xs = some o) : o.1 = (xs,uv) ∧ Sound q o := by
  unfold summarize at h
  split at h
  next guard =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at guard
    obtain ⟨⟨boundary,size⟩,unique⟩ := guard
    cases built : RookNestedCut.compile (inner q.1.1 xs) with
    | none => simp [built] at h
    | some ps =>
      simp only [built,Option.map_some,Option.some.injEq] at h
      subst o
      have sub : (xs.take 4).Sublist xs := List.take_sublist ..
      have names := labels_take xs (Nat.le_of_lt size)
      have distinct := List.dedup_eq_self.mp unique.symm
      exact ⟨rfl,boundary,names.symm ▸ distinct.sublist sub,names.symm ▸ sub.subset,
        distinct,size,from_plan_exact uv.1 uv.2 built⟩
  next => simp at h

def regions (g : Edges) (uv : Ports) : List (List Nat) :=
  CoverAdditive.parts g ((vertices g).filter fun x => (x != uv.1) && (x != uv.2))

def atPorts (q : WeightedQuery) (uv : Ports) : Option Offer :=
  (regions q.1.1 uv).findSome? (summarize q uv)

def atLeft (q : WeightedQuery) (u : Nat) : Option Offer :=
  (vertices q.1.1).findSome? (fun v => atPorts q (u,v))

def discover (q : WeightedQuery) : Option Offer :=
  (vertices q.1.1).findSome? (atLeft q)

theorem discover_exact {q : WeightedQuery} {o : Offer} (h : discover q = some o) :
    Sound q o ∧ o.1.1 ⊆ vertices q.1.1 := by
  obtain ⟨_,_,first⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_,_,second⟩ := List.exists_of_findSome?_eq_some first
  obtain ⟨region,inParts,found⟩ := List.exists_of_findSome?_eq_some second
  obtain ⟨data,sound⟩ := summarize_exact found
  refine ⟨sound,?_⟩
  rw [data]
  intro x hx
  have appears := List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨region,inParts,hx⟩)
  rw [regions,CoverAdditive.parts_cover] at appears
  exact (List.mem_filter.mp (List.mem_toFinset.mp appears)).1

def commit (q : WeightedQuery) (o : Offer) : Option WeightedQuery :=
  if (code o.2.2).fixed ≤ q.2 then some (contract q o.1.1 o.1.2.1 o.1.2.2 o.2.1 o.2.2) else none

def reduce (q : WeightedQuery) : Option WeightedQuery :=
  (discover q).elim (some q) (commit q)

theorem reduce_exact (q : WeightedQuery) : LeafCredit.Holds (reduce q) ↔ weightedWithin q := by
  cases found : discover q with
  | none => simp [reduce,found,LeafCredit.Holds]
  | some o =>
    obtain ⟨⟨ports,valid,inside,_,_,profile⟩,_⟩ := discover_exact found
    have eq := contract_exact ports valid inside profile
    by_cases budget : (code o.2.2).fixed ≤ q.2
    · simpa [reduce,found,commit,budget,LeafCredit.Holds] using eq.symm
    · simp [reduce,found,commit,budget,LeafCredit.Holds,eq]

theorem reduce_decreases {q rest : WeightedQuery} {o : Offer} (found : discover q = some o)
    (done : reduce q = some rest) :
    (vertices rest.1.1).toFinset.card < (vertices q.1.1).toFinset.card := by
  obtain ⟨⟨ports,_,_,unique,size,_⟩,scope⟩ := discover_exact found
  by_cases budget : (code o.2.2).fixed ≤ q.2
  · have eq : contract q o.1.1 o.1.2.1 o.1.2.2 o.2.1 o.2.2 = rest := by
      simpa [reduce,found,commit,budget] using done
    rw [← eq]
    exact contract_fewer_vertices _ ports scope unique size
  · simp [reduce,found,commit,budget] at done

def solve (q : WeightedQuery) : Option Bool := (reduce q).elim (some false) PendantCredit.solve

theorem solve_exact {q : WeightedQuery} {b : Bool} (h : solve q = some b) :
    b = true ↔ weightedWithin q := by
  have exactReduce := reduce_exact q
  cases reduced : reduce q with
  | none =>
    have no : ¬ weightedWithin q := by simpa [reduced,LeafCredit.Holds] using exactReduce.mpr
    have eq : false = b := by simpa [solve,reduced] using h
    subst b
    simp [no]
  | some rest =>
    have prior : PendantCredit.solve rest = some b := by simpa [solve,reduced] using h
    exact (PendantCredit.solve_exact prior).trans (by simpa [reduced,LeafCredit.Holds] using exactReduce)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices
