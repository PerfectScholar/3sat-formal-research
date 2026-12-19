import ResidualHornPairNearby
import ResidualHornPairDepthOneNative

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL DistinctSupports
open ParityReach (Edge)

abbrev Arc := Nat × Nat

def rowArcs (names : List Nat) : List Arc :=
  names.flatMap fun u => names.map fun v => (u,v)

def adjacency (f : CNF Nat) : List Arc := f.flatMap fun r => rowArcs (r.map Prod.fst)

def neighbors (arcs : List Arc) (u : Nat) : List Nat :=
  ((arcs.filter fun p => p.1 == u).map Prod.snd).dedup

def radiusTwo (arcs : List Arc) (u : Nat) : List Nat :=
  let one := neighbors arcs u
  (one ++ one.flatMap (neighbors arcs)).dedup

def nearbyPairs (f : CNF Nat) : List Edge :=
  let arcs := adjacency f
  f.distinctVars.flatMap fun u => (radiusTwo arcs u).flatMap (directedPair u)

def nearbyEvidence (f : CNF Nat) : List Edge := (nearbyPairs f).filter (detectsOne f)

theorem arc_iff {f : CNF Nat} {u v : Nat} : (u,v) ∈ adjacency f ↔ Shares f u v := by
  simp only [adjacency,rowArcs,Shares,support,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    List.mem_toFinset]
  constructor
  · rintro ⟨r,hr,x,⟨l,hl,rfl⟩,y,⟨q,hq,rfl⟩,rfl,rfl⟩
    exact ⟨r,hr,⟨l,hl,rfl⟩,⟨q,hq,rfl⟩⟩
  · rintro ⟨r,hr,⟨l,hl,rfl⟩,⟨q,hq,rfl⟩⟩
    exact ⟨r,hr,l.1,⟨l,hl,rfl⟩,q.1,⟨q,hq,rfl⟩,rfl,rfl⟩

theorem neighbors_iff {arcs : List Arc} {u v : Nat} :
    v ∈ neighbors arcs u ↔ (u,v) ∈ arcs := by
  simp only [neighbors,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨used,hx⟩,hy⟩
    change x = u at hx
    change y = v at hy
    exact hy ▸ hx ▸ used
  · intro used
    exact ⟨(u,v),⟨used,rfl⟩,rfl⟩

theorem radiusTwo_iff {f : CNF Nat} {u v : Nat} :
    v ∈ radiusTwo (adjacency f) u ↔ Nearby f u v := by
  simp only [radiusTwo,List.mem_dedup,List.mem_append,List.mem_flatMap,neighbors_iff,arc_iff,Nearby]
  exact or_congr Iff.rfl (exists_congr fun w => and_congr_right fun _ =>
    ⟨fun ⟨r,hr,h₁,h₂⟩ => ⟨r,hr,h₂,h₁⟩,fun ⟨r,hr,h₁,h₂⟩ => ⟨r,hr,h₂,h₁⟩⟩)

private theorem share_live {f : CNF Nat} {u v : Nat} (h : Shares f u v) : v ∈ f.vars := by
  obtain ⟨r,hr,_,seen⟩ := h
  obtain ⟨l,hl,same⟩ := support_mem.mp seen
  exact same ▸ CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩

private theorem nearby_live {f : CNF Nat} {u v : Nat} (h : Nearby f u v) : v ∈ f.vars := by
  rcases h with direct | ⟨w,_,r,hr,hv,_⟩
  · exact share_live direct
  · exact share_live (v := v) (u := w) ⟨r,hr,by assumption,hv⟩

private theorem directed_mem {u v x y : Nat} {b : Bool} :
    (u,v,b) ∈ directedPair x y ↔ u = x ∧ v = y ∧ x < y := by
  by_cases lt : x < y
  · cases b <;> simp [directedPair,lt,eq_comm]
  · simp [directedPair,lt]

theorem nearbyPairs_iff {f : CNF Nat} {u v : Nat} {b : Bool} :
    (u,v,b) ∈ nearbyPairs f ↔ u ∈ f.vars ∧ v ∈ f.vars ∧ u < v ∧ Nearby f u v := by
  simp only [nearbyPairs,List.mem_flatMap,directed_mem,CNF.mem_distinctVars,radiusTwo_iff]
  constructor
  · rintro ⟨x,hx,y,close,rfl,rfl,lt⟩
    exact ⟨hx,nearby_live close,lt,close⟩
  · rintro ⟨hu,_,lt,close⟩
    exact ⟨u,hu,v,close,rfl,rfl,lt⟩

theorem nearbyEvidence_live {f : CNF Nat} {e : Edge} (h : e ∈ nearbyEvidence f) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 < e.2.1 := by
  obtain ⟨u,v,b⟩ := e
  obtain ⟨hu,hv,lt,_⟩ := nearbyPairs_iff.mp (List.mem_filter.mp h).1
  exact ⟨hu,hv,lt⟩

theorem nearbyEvidence_subset (f : CNF Nat) : nearbyEvidence f ⊆ evidenceOne f := by
  intro e h
  obtain ⟨u,v,b⟩ := e
  obtain ⟨hu,hv,lt⟩ := nearbyEvidence_live h
  exact List.mem_filter.mpr ⟨(pair_iff ..).mpr
    ⟨CNF.mem_distinctVars.mpr hu,CNF.mem_distinctVars.mpr hv,lt⟩,(List.mem_filter.mp h).2⟩

theorem nearbyEvidence_iff {f : CNF Nat} (shape : LinearThree f) {e : Edge} :
    e ∈ nearbyEvidence f ↔ e ∈ evidenceOne f := by
  obtain ⟨u,v,b⟩ := e
  simp only [nearbyEvidence,evidenceOne,List.mem_filter,nearbyPairs_iff,pair_iff,CNF.mem_distinctVars]
  refine ⟨fun ⟨⟨hu,hv,lt,_⟩,yes⟩ => ⟨⟨hu,hv,lt⟩,yes⟩,?_⟩
  rintro ⟨⟨hu,hv,lt⟩,yes⟩
  have certified := (detectsOne_eq (linear_unique shape) (u,v,b)) ▸ yes
  exact ⟨⟨hu,hv,lt,depth_one_pair_nearby shape certified⟩,yes⟩

private theorem flatLength_le {A B : Type} (xs : List A) (emit : A → List B) (k : Nat)
    (cut : ∀ x ∈ xs, (emit x).length ≤ k) : (xs.flatMap emit).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (cut x (by simp))
      (ih (fun y h => cut y (List.mem_cons_of_mem _ h))) |>.trans_eq (Nat.add_comm _ _)

theorem adjacency_length {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (adjacency f).length ≤ 9 * f.length := by
  apply flatLength_le
  intro r hr
  let ns := r.map Prod.fst
  have small : ns.length ≤ 3 := by simpa [ns] using width r hr
  have row := flatLength_le ns (fun u => ns.map fun v => (u,v)) 3
    (fun _ _ => by simpa using small)
  exact row.trans (Nat.mul_le_mul_left 3 small)

theorem nearbyPairs_count (f : CNF Nat) (degree : Nat)
    (bounded : ∀ u, (neighbors (adjacency f) u).length ≤ degree) :
    (nearbyPairs f).length ≤ 2 * (degree + degree * degree) * f.numVars := by
  rw [← CNF.length_distinctVars]
  apply flatLength_le
  intro u _
  let one := neighbors (adjacency f) u
  have two := flatLength_le one (neighbors (adjacency f)) degree (fun v _ => bounded v)
  have ball : (radiusTwo (adjacency f) u).length ≤ degree + degree * degree := by
    apply ((List.dedup_sublist (one ++ one.flatMap (neighbors (adjacency f)))).length_le).trans
    rw [List.length_append]
    exact Nat.add_le_add (bounded u) (two.trans (Nat.mul_le_mul_left degree (bounded u)))
  exact (flatLength_le _ (directedPair u) 2 (fun v _ => by
    unfold directedPair
    split <;> simp)).trans (Nat.mul_le_mul_left 2 ball)

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.nearbyEvidence_iff
#print axioms CanonicalResidual.HornPair.nearbyPairs_count
