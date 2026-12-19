import ModThreeResidueLocalGlue

/-! Boundary sharing leaves a product of independent local field fibers. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
open Counting (Models columns sumAt)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples)

set_option maxHeartbeats 5300000
set_option maxRecDepth 20500

theorem columns_match {f : CNF Nat} (shape : f.IsExactThreeDistinct) (v : Nat) :
    v ∈ columns (triples f) ↔ v ∈ f.vars := by
  have names (r : Clause Nat) (hr : r ∈ f) : Barrier.names (Barrier.triple r) = r.map Prod.fst := by
    obtain ⟨_,_,_,rfl⟩ := List.length_eq_three.mp (shape r hr).1
    rfl
  constructor
  · intro h
    obtain ⟨t,ht,here⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    rw [names r hr] at here
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp here
    exact CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using inside⟩
  · intro h
    obtain ⟨r,hr,b,inside⟩ := CNF.mem_vars.mp h
    refine List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨Barrier.triple r,List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩)
    rw [names r hr]
    exact List.mem_map.mpr ⟨(v,b),inside,rfl⟩

private theorem models_packet (n k : Nat) (c : Cell) (a : Nat → F) :
    Models (triples (packet n k c)) a ↔
      Models (triples (positivePacket c.pole)) (a ∘ rename n k c) := by
  simp only [Models,triples,packet,CNF.relabel,List.forall_mem_map]
  apply forall₂_congr
  intro r hr
  obtain ⟨_,_,_,rfl⟩ := List.length_eq_three.mp ((positive_packet_shape c.pole).1 r hr).1
  rfl

theorem models_assemble (n : Nat) (cs : List Cell) (a : Nat → F) :
    Models (triples (assemble n cs)) a ↔
      ∀ k < cs.length,let c := readCell cs k
        Models (triples (positivePacket c.pole)) (a ∘ rename n k c) := by
  simp only [Models,triples,assemble,List.forall_mem_map,List.forall_mem_flatMap,List.mem_range]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  simpa only [Models,triples,List.forall_mem_map] using models_packet n k (readCell cs k) a

theorem assemble_live {n : Nat} {cs : List Cell} (valid : Valid n cs)
    {k i : Nat} (hk : k < cs.length)
    (hi : i ∈ columns (triples (positivePacket (readCell cs k).pole))) :
    rename n k (readCell cs k) i ∈ columns (triples (assemble n cs)) := by
  let c := readCell cs k
  have v := (columns_match (positive_packet_shape c.pole).1 i).mp hi
  apply (columns_match (assemble_shape valid).1 _).mpr
  have inPacket : rename n k c i ∈ (packet n k c).vars := by
    rw [packet,CNF.vars_relabel]
    exact List.mem_map_of_mem v
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp inPacket
  exact CNF.mem_vars.mpr ⟨r,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,hr⟩,b,hb⟩

private structure Lift (c : Cell) (a : Nat → F) where
  localAt : Nat
  live : localAt ∈ columns (triples (positivePacket c.pole))
  value : F → Nat → F
  restrict : ∀ t,Models (triples (positivePacket c.pole)) (value t) ∧
    value t (boundaryName c.pole 0) = a c.x ∧ value t (boundaryName c.pole 1) = a c.y ∧
      value t (boundaryName c.pole 2) = a c.z
  varies : Function.Injective (fun t => value t localAt)

private theorem exists_lift (c : Cell) (a : Nat → F) : Nonempty (Lift c a) := by
  have shape := positive_packet_shape c.pole
  have exactBoundary := positive_packet_exact c.pole
  obtain ⟨b,x,y,z,ok⟩ := field_extends shape.1 shape.2 exactBoundary (a c.x) (a c.y) (a c.z)
  obtain ⟨i,hi,lifts,hl,inj⟩ := three_field_lifts shape.1 shape.2 exactBoundary b ok
  refine ⟨⟨i,hi,lifts,fun t => ?_,inj⟩⟩
  obtain ⟨hold,hx,hy,hz⟩ := hl t
  exact ⟨hold,hx.trans x,hy.trans y,hz.trans z⟩

private theorem lift_fits {c : Cell} {a : Nat → F} (lift : Lift c a) : lift.localAt < 128 :=
  of_decide_eq_true (List.all_eq_true.mp (live_bound c.pole) lift.localAt
    ((columns_match (positive_packet_shape c.pole).1 _).mp lift.live))

/-- Every field boundary has at least one independent ternary degree
of freedom per packet occurrence, witnessed on the actual live columns. -/
theorem product_fiber {n : Nat} {cs : List Cell} (valid : Valid n cs) (a : Nat → F) :
    ∃ lift : (Fin cs.length → F) → Nat → F,
      (∀ p,Models (triples (assemble n cs)) (lift p) ∧ ∀ i < n,lift p i = a i) ∧
      Function.Injective (fun p => (columns (triples (assemble n cs))).map (lift p)) := by
  classical
  let localLift (k : Nat) := Classical.choice (exists_lift (readCell cs k) a)
  let values (p : Fin cs.length → F) (k : Nat) : Nat → F :=
    (localLift k).value (if hk : k < cs.length then p ⟨k,hk⟩ else 0)
  let joined (p : Fin cs.length → F) := combine n a (values p)
  have get (p : Fin cs.length → F) (k : Nat) (hk : k < cs.length) :
      values p k = (localLift k).value (p ⟨k,hk⟩) := by simp only [values,dite_eq_left hk]
  have localModel (p : Fin cs.length → F) (k : Nat) (hk : k < cs.length) :
      Models (triples (positivePacket (readCell cs k).pole)) (values p k) := by
    rw [get p k hk]
    exact ((localLift k).restrict _).1
  have same (p : Fin cs.length → F) (k : Nat) (hk : k < cs.length) {i : Nat} (hi : i < 128) :
      joined p (rename n k (readCell cs k) i) = values p k i := by
    have ports := (localLift k).restrict (p ⟨k,hk⟩)
    apply combine_reads (valid k hk) _ _ _ hi
    · rw [get p k hk]; exact ports.2.1
    · rw [get p k hk]; exact ports.2.2.1
    · rw [get p k hk]; exact ports.2.2.2
  refine ⟨joined,fun p => ⟨?_,fun i hi => combine_boundary _ _ hi⟩,?_⟩
  · apply (models_assemble n cs (joined p)).mpr
    intro k hk
    dsimp only
    intro t ht
    have fits (i : Nat) (used : i ∈ Barrier.names t) : i < 128 := by
      have column : i ∈ columns (triples (positivePacket (readCell cs k).pole)) :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t,ht,used⟩)
      exact of_decide_eq_true (List.all_eq_true.mp (live_bound (readCell cs k).pole) i
        ((columns_match (positive_packet_shape (readCell cs k).pole).1 i).mp column))
    rw [sumAt]
    simp only [Function.comp_apply]
    rw [same p k hk (fits t.1 (by simp [Barrier.names])),
      same p k hk (fits t.2.1 (by simp [Barrier.names])),
      same p k hk (fits t.2.2 (by simp [Barrier.names]))]
    exact localModel p k hk t ht
  · intro p q eq
    funext k
    let i := (localLift k.val).localAt
    let v := rename n k.val (readCell cs k.val) i
    have live : v ∈ columns (triples (assemble n cs)) :=
      assemble_live valid k.isLt (localLift k.val).live
    have both := (List.map_inj_left.mp eq) v live
    change joined p v = joined q v at both
    rw [show v = rename n k.val (readCell cs k.val) i from rfl,
      same p k.val k.isLt (lift_fits (localLift k.val)),
      same q k.val k.isLt (lift_fits (localLift k.val)),
      get p k.val k.isLt,get q k.val k.isLt] at both
    exact (localLift k.val).varies both

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue
