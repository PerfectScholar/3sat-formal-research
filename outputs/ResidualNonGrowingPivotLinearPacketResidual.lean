import ResidualNonGrowingPivotLinearPacketRecovery

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket

open Cslib.Logic.PL
open PacketBarrier
open Interfaces (edgeNames)
open ParityElimination (ParityCNF ParityLiteral parityEval)

set_option maxHeartbeats 2400000

def SourceLinear (f : CNF Nat) : Prop :=
  ∀ p ∈ f.zipIdx, ∀ q ∈ f.zipIdx, ∀ u ∈ p.1.map Prod.fst, ∀ v ∈ p.1.map Prod.fst,
    u ≠ v → u ∈ q.1.map Prod.fst → v ∈ q.1.map Prod.fst → p.2 = q.2

private theorem indexed_eq {f : CNF Nat} {p q : Indexed}
    (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx) (same : p.2 = q.2) : p = q := by
  obtain ⟨r,i⟩ := p
  obtain ⟨s,j⟩ := q
  change i = j at same
  subst j
  have a := List.mk_mem_zipIdx_iff_getElem?.mp hp
  have b := List.mk_mem_zipIdx_iff_getElem?.mp hq
  rw [Option.some.inj (a.symm.trans b)]

theorem triple_names {r : Clause Nat} (len : r.length = 3) (v : Nat) :
    v ∈ [(triple r).1.1,(triple r).2.1.1,(triple r).2.2.1] ↔ v ∈ r.map Prod.fst := by
  obtain ⟨u,x,y,rfl⟩ := List.length_eq_three.mp len
  by_cases ux : u.1 ≤ x.1 <;> by_cases xu : x.1 ≤ u.1 <;>
    by_cases uy : u.1 ≤ y.1 <;> by_cases xy : x.1 ≤ y.1 <;>
    simp [triple,ordered,orderPair,anchor,ux,xu,uy,xy] <;> tauto

private theorem attach_visible {p : Indexed} (len : p.1.length = 3) (m v : Nat) :
    v ∈ Direct.visibleNames (attach m p) ↔ ∃ u ∈ p.1.map Prod.fst, m + u = v := by
  change v ∈ ([(triple p.1).1.1,(triple p.1).2.1.1,(triple p.1).2.2.1].map (m + ·)) ↔ _
  rw [List.mem_map]
  exact exists_congr fun n => and_congr_left' (triple_names len n)

private theorem attach_names {p : Indexed} (len : p.1.length = 3) (m v : Nat) :
    v ∈ edgeNames (attach m p) ↔ v = p.2 ∨ ∃ u ∈ p.1.map Prod.fst, m + u = v := by
  change v ∈ p.2 :: Direct.visibleNames (attach m p) ↔ _
  rw [List.mem_cons,attach_visible len]

private theorem low_index {p : Indexed} (len : p.1.length = 3) {m v : Nat} (low : v < m)
    (seen : v ∈ edgeNames (attach m p)) : v = p.2 := by
  rcases (attach_names len m v).mp seen with same | ⟨name,_,eq⟩
  · exact same
  · omega

private theorem high_visible {f : CNF Nat} {p : Indexed} (hp : p ∈ f.zipIdx)
    (len : p.1.length = 3) {v : Nat} (high : ¬ v < f.length)
    (seen : v ∈ edgeNames (attach f.length p)) : ∃ u ∈ p.1.map Prod.fst,f.length + u = v := by
  rcases (attach_names len f.length v).mp seen with same | data
  · exact (high (same ▸ List.snd_lt_of_mem_zipIdx hp)).elim
  · exact data

theorem plant_canonical {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∀ e ∈ plant f, Canonical e := by
  intro e used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  have angle := ordered_triple (shape _ (List.fst_mem_of_mem_zipIdx hp))
  have below := List.snd_lt_of_mem_zipIdx hp
  refine ⟨rfl,?_,Nat.add_lt_add_left angle.1 _,Nat.add_lt_add_left angle.2 _⟩
  change p.2 < f.length + (triple p.1).1.1
  omega

theorem plant_pairUnique {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    PairUnique (plant f) := by
  intro e he q hq u v diverge ue ve uq vq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  have lenA := (shape _ (List.fst_mem_of_mem_zipIdx ha)).1
  have lenB := (shape _ (List.fst_mem_of_mem_zipIdx hb)).1
  apply congrArg (attach f.length)
  apply indexed_eq ha hb
  by_cases loU : u < f.length
  · exact (low_index lenA loU ue).symm.trans (low_index lenB loU uq)
  by_cases loV : v < f.length
  · exact (low_index lenA loV ve).symm.trans (low_index lenB loV vq)
  obtain ⟨x,hx,eqX⟩ := high_visible ha lenA loU ue
  obtain ⟨y,hy,eqY⟩ := high_visible ha lenA loV ve
  obtain ⟨x',hx',eqX'⟩ := high_visible hb lenB loU uq
  obtain ⟨y',hy',eqY'⟩ := high_visible hb lenB loV vq
  have xx : x' = x := by omega
  have yy : y' = y := by omega
  exact linear a ha b hb x hx y hy (by omega) (xx ▸ hx') (yy ▸ hy')

theorem exact_recovery {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    (extract (raw f)).Perm (plant f) := by
  have forward := extract_subset (plant_canonical shape) (plant_pairUnique shape linear)
  have backward := plant_recognized f shape
  have plantDistinct : (plant f).Nodup := by
    apply List.Nodup.of_map Direct.pivot
    simpa only [plant,List.map_map,Function.comp_def,Direct.pivot,attach] using List.nodup_zipIdx_map_snd f
  exact (List.subperm_of_subset (List.nodup_dedup _) forward).antisymm
    (List.subperm_of_subset plantDistinct backward)

theorem recovered_private {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f)
    {e : Edge} (used : e ∈ extract (raw f)) : Direct.privatePivot (extract (raw f)) e = true := by
  have recovered := exact_recovery shape linear
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (recovered.mem_iff.mp used)
  have len := (shape _ (List.fst_mem_of_mem_zipIdx hp)).1
  have low := List.snd_lt_of_mem_zipIdx hp
  apply (Direct.privatePivot_exact _ _).mpr
  refine ⟨?_,?_⟩
  · intro used
    obtain ⟨_,_,eq⟩ := (attach_visible len f.length p.2).mp used
    omega
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (recovered.mem_iff.mp hq)
    by_cases shares : p.2 ∈ edgeNames (attach f.length r)
    · have lenR := (shape _ (List.fst_mem_of_mem_zipIdx hr)).1
      exact .inl (congrArg (attach f.length) (indexed_eq hr hp (low_index lenR low shares).symm))
    · exact .inr shares

theorem direct_projected {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    (Direct.compileRaw (raw f)).Perm ((plant f).flatMap Direct.projected) := by
  unfold Direct.compileRaw Direct.compile
  apply List.Perm.trans (l₂ := (extract (raw f)).flatMap Direct.projected)
  · apply List.Perm.flatMap_left
    intro e present
    rw [Direct.emit,ite_eq_left (recovered_private shape linear present)]
  · exact (exact_recovery shape linear).flatMap_right _

theorem direct_count {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    (Direct.compileRaw (raw f)).length = f.length := by
  rw [(direct_projected shape linear).length_eq]
  simp [plant,Direct.projected,List.length_flatMap,Function.comp_def,List.map_const',List.sum_replicate]

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket
