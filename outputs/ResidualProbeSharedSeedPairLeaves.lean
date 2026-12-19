import ResidualProbeSharedSeedPairStarNative

/-! Reroute selected leaves to distinct centers and solve only the remaining graph. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop neighbors neighbors_iff)

def mate (es : Edges) (v : Nat) : Option Nat :=
  match neighbors es v with
  | [u] => if v = u then none else some u
  | _ => none

def offer (es : Edges) (v : Nat) : Option Nat :=
  (mate es v).bind fun u =>
    if (mate es u).isNone || decide (u < v) then some u else none

def hubs (es : Edges) : List Nat := ((vertices es).filterMap (offer es)).dedup

def reroute (es : Edges) (v : Nat) : Nat := (offer es v).getD v

theorem mate_some {es : Edges} {v u : Nat} :
    mate es v = some u ↔ neighbors es v = [u] ∧ v ≠ u := by
  cases h : neighbors es v with
  | nil => simp [mate,h]
  | cons a as =>
    cases as with
    | nil => by_cases eq : v = a <;> simp [mate,h,eq] <;> aesop
    | cons b bs => simp [mate,h]

theorem offer_some {es : Edges} {v u : Nat} (h : offer es v = some u) :
    mate es v = some u ∧ (mate es u = none ∨ u < v) := by
  cases m : mate es v with
  | none => simp [offer,m] at h
  | some a =>
    simp [offer,m] at h
    obtain ⟨allowed,rfl⟩ := h
    exact ⟨rfl,allowed⟩

theorem hub_iff {es : Edges} {u : Nat} : u ∈ hubs es ↔ ∃ v ∈ vertices es,offer es v = some u := by
  simp [hubs,List.mem_filterMap]

theorem hub_vertex {es : Edges} {u : Nat} (found : u ∈ hubs es) : u ∈ vertices es := by
  obtain ⟨v,_,used⟩ := hub_iff.mp found
  have occurrence : u ∈ neighbors es v := by simp [(mate_some.mp (offer_some used).1).1]
  exact (List.mem_filter.mp occurrence).1

theorem offers_disjoint {es : Edges} {v u : Nat} (a : offer es v = some u) :
    offer es u = none := by
  cases b : offer es u with
  | none => rfl
  | some w =>
    have seen : u ∈ neighbors es v := by simp [(mate_some.mp (offer_some a).1).1]
    have reverse : v ∈ neighbors es u := neighbors_iff.mpr (neighbors_iff.mp seen).symm
    rw [(mate_some.mp (offer_some b).1).1] at reverse
    have eq := List.mem_singleton.mp reverse
    subst w
    have first : u < v := (offer_some a).2.resolve_left (by simp [(offer_some b).1])
    have second : v < u := (offer_some b).2.resolve_left (by simp [(offer_some a).1])
    exact (Nat.lt_asymm first second).elim

theorem reroute_idempotent (es : Edges) (v : Nat) :
    reroute es (reroute es v) = reroute es v := by
  cases h : offer es v with
  | none => simp [reroute,h]
  | some u => simp [reroute,h,offers_disjoint h]

theorem reroute_cover {es : Edges} {s : Finset Nat} (all : edgeCover es s) :
    edgeCover es (s.image (reroute es)) := by
  have routed {a b : Nat} (arc : (a,b) ∈ es ∨ (b,a) ∈ es) (used : a ∈ s) :
      a ∈ s.image (reroute es) ∨ b ∈ s.image (reroute es) := by
    cases h : offer es a with
    | none => exact Or.inl (Finset.mem_image.mpr ⟨a,used,by simp [reroute,h]⟩)
    | some u =>
      have seen : b ∈ neighbors es a := neighbors_iff.mpr arc
      rw [(mate_some.mp (offer_some h).1).1] at seen
      exact Or.inr (Finset.mem_image.mpr ⟨a,used,by simp [reroute,h,List.mem_singleton.mp seen]⟩)
  intro e present
  rcases all e present with a | b
  · exact routed (Or.inl present) a
  · exact (routed (Or.inr present) b).symm

theorem reroute_selects_hubs {es : Edges} {s : Finset Nat} (all : edgeCover es s) :
    (hubs es).toFinset ⊆ s.image (reroute es) := by
  intro u hu
  obtain ⟨v,_,reading⟩ := hub_iff.mp (List.mem_toFinset.mp hu)
  have seen : u ∈ neighbors es v := by simp [(mate_some.mp (offer_some reading).1).1]
  have used : v ∈ s ∨ u ∈ s := (neighbors_iff.mp seen).elim (all (v,u)) (fun h => (all (u,v) h).symm)
  rcases used with leaf | center
  · exact Finset.mem_image.mpr ⟨v,leaf,by simp [reroute,reading]⟩
  · exact Finset.mem_image.mpr ⟨u,center,by simp [reroute,offers_disjoint reading]⟩

theorem leaf_reduction {es : Edges} {n : Nat} (best : Exact (drop es (hubs es)) n) :
    Exact es ((hubs es).length+n) := by
  have unique := List.nodup_dedup ((vertices es).filterMap (offer es))
  obtain ⟨⟨s,inside,_,covers,cost⟩,lower⟩ :=
    Pivot.force_exact unique (fun _ => hub_vertex) best
  refine ⟨⟨s,inside,covers,cost⟩,fun t cover => ?_⟩
  exact (lower _ (reroute_cover cover) (reroute_selects_hubs cover)).trans Finset.card_image_le

def reduced (es : Edges) : Edges × Nat :=
  let selected := hubs es
  (drop es selected,selected.length)

def minimum (es : Edges) : Option Nat :=
  let q := reduced es
  if q.2 = 0 then Star.minimum es
  else ((Star.minimum q.1).map fun n => q.2+n).orElse (fun _ => Star.minimum es)

theorem minimum_exact {es : Edges} {n : Nat} (answer : minimum es = some n) : Exact es n := by
  by_cases empty : (hubs es).length = 0
  · exact Star.minimum_exact (by simpa [minimum,reduced,empty] using answer)
  · cases h : Star.minimum (drop es (hubs es)) with
    | none => exact Star.minimum_exact (by simpa [minimum,reduced,empty,h] using answer)
    | some k =>
      have eq : (hubs es).length+k = n := by simpa [minimum,reduced,empty,h] using answer
      exact eq ▸ leaf_reduction (Star.minimum_exact h)

theorem minimum_none (es : Edges) :
    minimum es = none ↔ Star.minimum es = none ∧
      ((hubs es).length = 0 ∨ Star.minimum (drop es (hubs es)) = none) := by
  by_cases empty : (hubs es).length = 0 <;>
    cases h : Star.minimum (drop es (hubs es)) <;> simp [minimum,reduced,empty,h]

theorem minimum_preserves {es : Edges} {n : Nat} (base : Star.minimum es = some n) :
    minimum es = some n := by
  cases h : minimum es with
  | none =>
    have impossible := ((minimum_none es).mp h).1
    rw [base] at impossible
    cases impossible
  | some k =>
    have old := Star.minimum_exact base
    have new := minimum_exact h
    obtain ⟨s,_,hitS,sizeS⟩ := old.1
    obtain ⟨t,_,hitT,sizeT⟩ := new.1
    have eq : k = n := Nat.le_antisymm (sizeS ▸ new.2 s hitS) (sizeT ▸ old.2 t hitT)
    simp [eq]

def within (q : Input × Nat) : Option Bool :=
  let rows := normalized q.1
  let fixed := singles rows
  let rest := residual rows fixed
  if rows.any List.isEmpty then Star.within q
  else if pairOnly rest then (minimum (edges rest)).map fun n => decide (fixed.length+n ≤ q.2)
  else none

theorem within_exact (q : Input × Nat) {b : Bool} (answer : within q = some b) :
    b = true ↔ grouped q.1.1 q.1.2 q.2 ∈ SmallRefutation := by
  unfold within at answer
  dsimp only at answer
  split at answer
  · exact Star.within_exact q answer
  · split at answer
    · rename_i shape
      cases h : minimum (edges (residual (normalized q.1) (singles (normalized q.1)))) with
      | none => simp [h] at answer
      | some n =>
        simp only [h,Option.map_some,Option.some.injEq] at answer
        rw [← answer,decide_eq_true_eq,optimum_grouped (Components.optimum_of_exact shape (minimum_exact h))]
    · contradiction

def attempt (q : Instance × Input) : Option Bool :=
  if q.1 == grouped q.2.1 q.2.2 q.1.2.2 then within (q.2,q.1.2.2) else none

theorem attempt_exact (q : Instance × Input) {b : Bool} (answer : attempt q = some b) :
    b = true ↔ q.1 ∈ SmallRefutation := by
  unfold attempt at answer
  split at answer
  · rename_i eq
    exact (within_exact _ answer).trans
      (Iff.of_eq (congrArg (fun x => x ∈ SmallRefutation) (beq_iff_eq.mp eq).symm))
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves
