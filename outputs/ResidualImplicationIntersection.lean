import ResidualImplicationDiscovery
import ResidualImplicationSmallWitness

/-! Search source pairs and target pairs for every kind of saving explicit rectangle. -/
namespace CanonicalResidual.ImplicationIntersection

open Cslib.Logic.PL SharedImplication
open ImplicationDiscovery (successors mem_successors profitable_has_small_block)

abbrev Block := List Nat × List Nat

def flip (es : Edges) : Edges := es.map Prod.swap

def common (p : Edges × Edge) : List Nat :=
  (successors (p.1,p.2.1)).filter (successors (p.1,p.2.2)).contains

def savesPair (p : Edges × Edge) : Bool := (p.2.1 != p.2.2) && decide (3 ≤ (common p).length)

def pickPair (es : Edges) : Option Edge :=
  (TwoTerminal.endpointPairs (sources es)).find? fun e => savesPair (es,e)

def blockAt (p : Edges × Edge) : Block := ([p.2.1,p.2.2],common p)

def leftBlock (es : Edges) : Option Block := (pickPair es).map fun e => blockAt (es,e)

def find (es : Edges) : Option Block :=
  match leftBlock es with
  | some b => some b
  | none => (leftBlock (flip es)).map Prod.swap

structure Profitable (es : Edges) (b : Block) : Prop where
  uniqueL : b.1.Nodup
  uniqueR : b.2.Nodup
  included : ∀ x ∈ b.1, ∀ y ∈ b.2, (x,y) ∈ es
  gain : b.1.length + b.2.length < b.1.length * b.2.length

theorem mem_flip {es : Edges} {x y : Nat} : (x,y) ∈ flip es ↔ (y,x) ∈ es := by
  constructor
  · intro h
    obtain ⟨p,seen,eq⟩ := List.mem_map.mp h
    have same : p = (y,x) := Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
    exact same ▸ seen
  · intro h
    exact List.mem_map_of_mem h

theorem mem_common {es : Edges} {x y v : Nat} :
    v ∈ common (es,(x,y)) ↔ (x,v) ∈ es ∧ (y,v) ∈ es := by
  simp only [common,List.mem_filter,List.contains_iff_mem,mem_successors]

theorem common_nodup (p : Edges × Edge) : (common p).Nodup :=
  (List.filter_sublist).nodup (List.nodup_dedup _)

theorem savesPair_spec {es : Edges} {x y : Nat} :
    savesPair (es,(x,y)) = true ↔ x ≠ y ∧ 3 ≤ (common (es,(x,y))).length := by
  simp [savesPair,Bool.and_eq_true]

private theorem valid_left {es : Edges} {p : Edge} (h : savesPair (es,p) = true) :
    Profitable es (blockAt (es,p)) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨apart,size⟩ := savesPair_spec.mp h
  refine ⟨by simp [blockAt,apart],common_nodup _,?_,?_⟩
  · intro u hu v hv
    obtain ⟨left,right⟩ := mem_common.mp hv
    simp only [blockAt,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> assumption
  · change 2 + (common (es,(x,y))).length < 2 * (common (es,(x,y))).length
    omega

theorem leftBlock_sound {es : Edges} {b : Block} (h : leftBlock es = some b) : Profitable es b := by
  cases hit : pickPair es with
  | none => simp [leftBlock,hit] at h
  | some p =>
    have shape : blockAt (es,p) = b := by simpa [leftBlock,hit] using h
    have test := List.find?_some (p := fun e => savesPair (es,e)) hit
    exact shape ▸ valid_left test

theorem Profitable.unflip {es : Edges} {b : Block} (h : Profitable (flip es) b) :
    Profitable es b.swap :=
  ⟨h.uniqueR,h.uniqueL,fun x hx y hy => mem_flip.mp (h.included y hy x hx),
    by simpa only [Prod.fst_swap,Prod.snd_swap,Nat.add_comm,Nat.mul_comm] using h.gain⟩

theorem find_sound {es : Edges} {b : Block} (h : find es = some b) : Profitable es b := by
  cases first : leftBlock es with
  | some a =>
    have same : a = b := by simpa [find,first] using h
    exact same ▸ leftBlock_sound first
  | none =>
    cases second : leftBlock (flip es) with
    | none => simp [find,first,second] at h
    | some a =>
      have same : a.swap = b := by simpa [find,first,second] using h
      subst b
      exact (leftBlock_sound second).unflip

private theorem leftBlock_exists {es : Edges} {x y : Nat} (apart : x ≠ y) (rs : List Nat)
    (unique : rs.Nodup) (size : rs.length = 3)
    (allX : ∀ v ∈ rs, (x,v) ∈ es) (allY : ∀ v ∈ rs, (y,v) ∈ es) : (leftBlock es).isSome = true := by
  have gain : savesPair (es,(x,y)) = true := savesPair_spec.mpr ⟨apart,by
    have inside : rs ⊆ common (es,(x,y)) := fun v hv => mem_common.mpr ⟨allX v hv,allY v hv⟩
    simpa only [size] using (unique.subperm inside).length_le⟩
  have nonempty : 0 < rs.length := by simp [size]
  cases rs with
  | nil => simp at nonempty
  | cons v vs =>
    have hx : x ∈ sources es := List.mem_dedup.mpr (List.mem_map_of_mem (allX v (by simp)))
    have hy : y ∈ sources es := List.mem_dedup.mpr (List.mem_map_of_mem (allY v (by simp)))
    have pair : (x,y) ∈ TwoTerminal.endpointPairs (sources es) := by
      simp [TwoTerminal.endpointPairs,List.mem_flatMap,List.mem_map,hx,hy]
    cases picked : pickPair es with
    | none =>
      have no := List.find?_eq_none.mp picked (x,y) pair
      exact (no gain).elim
    | some p => simp [leftBlock,picked]

theorem find_complete {es : Edges} {b : Block} (h : Profitable es b) : (find es).isSome = true := by
  obtain ⟨xs,ys,nx,ny,small,inside⟩ :=
    profitable_has_small_block es b.1 b.2 h.uniqueL h.uniqueR h.included h.gain
  rcases small with ⟨lenL,lenR⟩ | ⟨lenL,lenR⟩
  · rcases xs with _ | ⟨x,_ | ⟨y,tail⟩⟩
    · simp at lenL
    · simp at lenL
    · have apart : x ≠ y := fun eq => (List.nodup_cons.mp nx).1 (by simp [eq])
      have hit := leftBlock_exists apart ys ny lenR (inside x (by simp)) (inside y (by simp))
      cases left : leftBlock es <;> simp [find,left] at hit ⊢
  · rcases ys with _ | ⟨x,_ | ⟨y,tail⟩⟩
    · simp at lenR
    · simp at lenR
    · have apart : x ≠ y := fun eq => (List.nodup_cons.mp ny).1 (by simp [eq])
      have hit := leftBlock_exists (es := flip es) apart xs nx lenL
        (fun v hv => mem_flip.mpr (inside v hv x (by simp)))
        (fun v hv => mem_flip.mpr (inside v hv y (by simp)))
      cases left : leftBlock es with
      | some a => simp [find,left]
      | none =>
        cases right : leftBlock (flip es) <;> simp [find,left,right] at hit ⊢

theorem find_iff (es : Edges) : (find es).isSome = true ↔ ∃ b : Block, Profitable es b := by
  refine ⟨fun h => ?_,fun ⟨_,valid⟩ => find_complete valid⟩
  cases result : find es with
  | none => simp [result] at h
  | some b => exact ⟨b,find_sound result⟩

theorem find_none (es : Edges) : find es = none ↔ ¬ ∃ b : Block, Profitable es b := by
  rw [← find_iff]
  cases found : find es <;> simp

theorem common_bound_at_fixed {es : Edges} (h : ¬ ∃ b : Block, Profitable es b)
    {x y : Nat} (apart : x ≠ y) :
    (common (es,(x,y))).length ≤ 2 ∧ (common (flip es,(x,y))).length ≤ 2 := by
  constructor
  · by_contra! large
    have gain : savesPair (es,(x,y)) = true := savesPair_spec.mpr ⟨apart,by omega⟩
    exact h ⟨_,valid_left gain⟩
  · by_contra! large
    have gain : savesPair (flip es,(x,y)) = true := savesPair_spec.mpr ⟨apart,by omega⟩
    exact h ⟨_,(valid_left gain).unflip⟩

theorem candidate_count (es : Edges) :
    (TwoTerminal.endpointPairs (sources es)).length +
        (TwoTerminal.endpointPairs (sources (flip es))).length =
      (sources es).length ^ 2 + (sources (flip es)).length ^ 2 := by
  simp [TwoTerminal.endpointPairs,List.length_flatMap,List.map_const',pow_two]

def inBlock (b : Block) (e : Edge) : Bool := b.1.contains e.1 && b.2.contains e.2

def plan (f : CNF Nat) (b : Block) (z : Nat) : SharedImplication.Input :=
  ImplicationDiscovery.splitPlan f (inBlock b) z

theorem extracted_edges {f : CNF Nat} {b : Block} (h : Profitable (ImplicationDiscovery.read f) b)
    (z : Nat) (e : Edge) : e ∈ (plan f b z).2.1 ↔ e.1 ∈ b.1 ∧ e.2 ∈ b.2 := by
  rw [plan,ImplicationDiscovery.mem_split_block]
  simp only [inBlock,Bool.and_eq_true,List.contains_iff_mem]
  refine ⟨fun h => h.2,fun h' => ⟨?_,h'⟩⟩
  exact h.included e.1 h'.1 e.2 h'.2

theorem plan_ready {f : CNF Nat} {b : Block} (h : Profitable (ImplicationDiscovery.read f) b) (z : Nat) :
    complete (plan f b z).2.1 = true ∧ saves (plan f b z).2.1 = true := by
  let es := (plan f b z).2.1
  have edges (e : Edge) : e ∈ es ↔ e.1 ∈ b.1 ∧ e.2 ∈ b.2 := extracted_edges h z e
  have posL : 0 < b.1.length := by
    by_contra! none
    have zero : b.1.length = 0 := by omega
    have gain := h.gain
    simp [zero] at gain
  have posR : 0 < b.2.length := by
    by_contra! none
    have zero : b.2.length = 0 := by omega
    have gain := h.gain
    simp [zero] at gain
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp posL
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp posR
  have left : (sources es).toFinset = b.1.toFinset := by
    ext v
    simp only [List.mem_toFinset,sources,List.mem_dedup,List.mem_map]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact (edges e).mp he |>.1
    · intro hv
      exact ⟨(v,y),(edges _).mpr ⟨hv,hy⟩,rfl⟩
  have right : (targets es).toFinset = b.2.toFinset := by
    ext v
    simp only [List.mem_toFinset,targets,List.mem_dedup,List.mem_map]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact (edges e).mp he |>.2
    · intro hv
      exact ⟨(x,v),(edges _).mpr ⟨hx,hv⟩,rfl⟩
  have square : es.toFinset = (sources es).toFinset ×ˢ (targets es).toFinset := by
    rw [left,right]
    ext e
    simpa only [Finset.mem_product,List.mem_toFinset] using edges e
  have nx : (sources es).Nodup := List.nodup_dedup _
  have ny : (targets es).Nodup := List.nodup_dedup _
  have count := congrArg Finset.card square
  rw [List.card_toFinset,Finset.card_product,List.toFinset_card_of_nodup nx,
    List.toFinset_card_of_nodup ny] at count
  have nl : (sources es).length = b.1.length := by
    simpa only [List.toFinset_card_of_nodup nx,List.toFinset_card_of_nodup h.uniqueL] using
      congrArg Finset.card left
  have nr : (targets es).length = b.2.length := by
    simpa only [List.toFinset_card_of_nodup ny,List.toFinset_card_of_nodup h.uniqueR] using
      congrArg Finset.card right
  refine ⟨decide_eq_true count,decide_eq_true ?_⟩
  change (sources es).length + (targets es).length < es.dedup.length
  rw [count,nl,nr]
  exact h.gain

end CanonicalResidual.ImplicationIntersection

#print axioms CanonicalResidual.ImplicationIntersection.find_sound
#print axioms CanonicalResidual.ImplicationIntersection.find_iff
#print axioms CanonicalResidual.ImplicationIntersection.common_bound_at_fixed
#print axioms CanonicalResidual.ImplicationIntersection.plan_ready
