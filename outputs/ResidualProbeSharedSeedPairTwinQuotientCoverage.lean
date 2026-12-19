import ResidualProbeSharedSeedPairTwinQuotientNative
import ResidualProbeSharedSeedPairSaturationCloneCoverage

/-! Recover the repeated classes of the fixed-point construction from its edge list alone. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwinQuotient

open Cslib.Logic.PL Cslib.Complexity
open Pivot (neighbors neighbors_iff)
open DoubleCover.Tie.FixedPoint (Adjoins Port tag mem_cells pad)
open SaturationClones (blow tagged_adj vertices_blow blow_edges allCopies block_count)

theorem rows_iff_adjoins {g : Edges} {x y : Nat} :
    neighbors g x = neighbors g y ↔ ∀ z, Adjoins g x z ↔ Adjoins g y z := by
  constructor
  · intro h z
    change ((x,z) ∈ g ∨ (z,x) ∈ g) ↔ ((y,z) ∈ g ∨ (z,y) ∈ g)
    rw [← neighbors_iff, ← neighbors_iff,h]
  · intro h
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simpa only [adjacent,Bool.or_eq_true,List.contains_iff_mem,Adjoins] using h z

theorem quotient_adjoins {g : Edges} {x y : Nat} :
    Adjoins (quotient g) (representative g x) (representative g y) ↔ Adjoins g x y := by
  constructor
  · intro e
    rcases e with f | f
    · obtain ⟨p,hp,eq⟩ := mem_quotient.mp f
      exact complete_between (.inl hp) (congrArg Prod.fst eq).symm (congrArg Prod.snd eq).symm
    · obtain ⟨p,hp,eq⟩ := mem_quotient.mp f
      exact complete_between (.inr hp) (congrArg Prod.snd eq).symm (congrArg Prod.fst eq).symm
  · intro e
    exact e.elim (fun h => .inl (mem_quotient.mpr ⟨(x,y),h,rfl⟩))
      (fun h => .inr (mem_quotient.mpr ⟨(y,x),h,rfl⟩))

theorem quotient_vertices {g : Edges} {r : Nat} : r ∈ vertices (quotient g) ↔ r ∈ roots g := by
  constructor
  · intro hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_quotient.mp he
    rcases side with rfl | rfl
    · exact mem_roots.mpr ⟨p.1,vertices_iff.mpr ⟨p,hp,.inl rfl⟩,rfl⟩
    · exact mem_roots.mpr ⟨p.2,vertices_iff.mpr ⟨p,hp,.inr rfl⟩,rfl⟩
  · intro hx
    obtain ⟨x,active,rfl⟩ := mem_roots.mp hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp active
    have keeps := mem_quotient.mpr ⟨e,he,rfl⟩
    rcases side with rfl | rfl
    · exact vertices_iff.mpr ⟨_,keeps,.inl rfl⟩
    · exact vertices_iff.mpr ⟨_,keeps,.inr rfl⟩

theorem quotient_no_twins {g : Edges} {r s : Nat} (hr : r ∈ vertices (quotient g))
    (hs : s ∈ vertices (quotient g)) (same : neighbors (quotient g) r = neighbors (quotient g) s) :
    r = s := by
  obtain ⟨x,hx,rfl⟩ := mem_roots.mp (quotient_vertices.mp hr)
  obtain ⟨y,_,rfl⟩ := mem_roots.mp (quotient_vertices.mp hs)
  apply representative_eq hx
  apply rows_iff_adjoins.mpr
  intro z
  exact quotient_adjoins.symm.trans ((rows_iff_adjoins.mp same (representative g z)).trans quotient_adjoins)

theorem quotient_idempotent (g : Edges) : quotient (quotient g) = quotient g := by
  let q := quotient g
  have fixed (x : Nat) (hx : x ∈ vertices q) : representative q x = x :=
    quotient_no_twins (representative_active hx) hx (representative_row q x)
  have maps : q.map (fun e => (representative q e.1,representative q e.2)) = q.map id := by
    apply List.map_congr_left
    intro e he
    exact Prod.ext (fixed _ (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
      (fixed _ (vertices_iff.mpr ⟨e,he,.inr rfl⟩))
  change (q.map _).dedup = q
  have unique : q.Nodup := List.nodup_dedup _
  rw [maps,List.map_id,List.dedup_eq_self.mpr unique]

theorem clone_rows_iff {g : Edges} {a b : Nat} (i j : Port) :
    neighbors (blow g) (tag a i) = neighbors (blow g) (tag b j) ↔ neighbors g a = neighbors g b := by
  rw [rows_iff_adjoins,rows_iff_adjoins]
  constructor
  · intro h z
    simpa only [tagged_adj] using h (tag z 0)
  · intro h z
    by_cases active : z ∈ vertices (blow g)
    · obtain ⟨w,_,k,rfl⟩ := vertices_blow.mp active
      simpa only [tagged_adj] using h w
    · have absent (x : Nat) : ¬Adjoins (blow g) x z := fun side =>
        active (vertices_iff.mpr (side.elim (fun he => ⟨(x,z),he,.inr rfl⟩)
          (fun he => ⟨(z,x),he,.inl rfl⟩)))
      simp [absent]

def copyRoot (g : Edges) (v : Nat) : Nat := representative (blow g) (tag v 0)

theorem clone_root {g : Edges} {x : Nat} (hx : x ∈ vertices g) (i : Port) :
    representative (blow g) (tag x i) = copyRoot g x :=
  representative_eq (vertices_blow.mpr ⟨x,hx,i,rfl⟩) ((clone_rows_iff i 0).mpr rfl)

theorem copyRoot_iff {g : Edges} {x y : Nat} (hx : x ∈ vertices g) :
    copyRoot g x = copyRoot g y ↔ representative g x = representative g y :=
  (representative_iff (vertices_blow.mpr ⟨x,hx,0,rfl⟩)).trans
    ((clone_rows_iff 0 0).trans (representative_iff hx).symm)

theorem copy_members (g : Edges) (x : Nat) :
    (members (blow g) (copyRoot g x)).toFinset =
      allCopies (members g (representative g x)).toFinset := by
  ext z
  constructor
  · intro h
    obtain ⟨active,inClass⟩ := mem_members.mp (List.mem_toFinset.mp h)
    obtain ⟨v,hv,i,rfl⟩ := vertices_blow.mp active
    rw [clone_root hv i] at inClass
    have base := mem_members.mpr ⟨hv,(copyRoot_iff hv).mp inClass⟩
    exact SaturationClones.block_mem (List.mem_toFinset.mpr base) i
  · intro h
    obtain ⟨v,hv,i,_,rfl⟩ := mem_cells.mp h
    obtain ⟨active,inClass⟩ := mem_members.mp (List.mem_toFinset.mp hv)
    refine List.mem_toFinset.mpr (mem_members.mpr
      ⟨vertices_blow.mpr ⟨v,active,i,rfl⟩,?_⟩)
    rw [clone_root active i]
    exact (copyRoot_iff active).mpr inClass

theorem copy_weight (g : Edges) (x : Nat) :
    weight (blow g) (copyRoot g x) = 7 * weight g (representative g x) := by
  have counts (f : Edges) (r : Nat) : (members f r).toFinset.card = weight f r :=
    List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
  rw [← counts,copy_members,block_count,counts]

theorem copy_roots (g : Edges) :
    (roots (blow g)).toFinset = (vertices g).toFinset.image (copyRoot g) := by
  ext r
  simp only [List.mem_toFinset,mem_roots,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv,i,rfl⟩ := vertices_blow.mp hx
    exact ⟨v,hv,(clone_root hv i).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨tag v 0,vertices_blow.mpr ⟨v,hv,0,rfl⟩,rfl⟩

theorem copy_edges (g : Edges) :
    (quotient (blow g)).toFinset =
      g.toFinset.image (fun e => (copyRoot g e.1,copyRoot g e.2)) := by
  ext p
  simp only [List.mem_toFinset,mem_quotient,Finset.mem_image]
  constructor
  · rintro ⟨e,he,rfl⟩
    obtain ⟨f,hf,i,j,rfl⟩ := blow_edges he
    have a := clone_root (vertices_iff.mpr ⟨f,hf,.inl rfl⟩) i
    have b := clone_root (vertices_iff.mpr ⟨f,hf,.inr rfl⟩) j
    exact ⟨f,hf,Prod.ext a.symm b.symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,SaturationClones.blow_edge hf 0 0,rfl⟩

theorem copy_root_count (g : Edges) :
    (roots (blow g)).toFinset.card = (roots g).toFinset.card := by
  have preserves (x : Nat) (hx : x ∈ vertices g) : copyRoot g x = copyRoot g (representative g x) :=
    (copyRoot_iff hx).mpr (representative_fixed hx).symm
  have rootFacts {r : Nat} (hr : r ∈ (roots g).toFinset) :
      r ∈ vertices g ∧ representative g r = r := by
    obtain ⟨x,hx,rfl⟩ := mem_roots.mp (List.mem_toFinset.mp hr)
    exact ⟨representative_active hx,representative_fixed hx⟩
  have image : (vertices g).toFinset.image (copyRoot g) = (roots g).toFinset.image (copyRoot g) := by
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have active := List.mem_toFinset.mp hx
      exact ⟨representative g x,List.mem_toFinset.mpr (mem_roots.mpr ⟨x,active,rfl⟩),
        (preserves x active).symm⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨r,List.mem_toFinset.mpr (rootFacts hr).1,rfl⟩
  rw [copy_roots,image]
  apply Finset.card_image_of_injOn
  intro r hr s hs same
  have eq := (copyRoot_iff (rootFacts hr).1).mp same
  rwa [(rootFacts hr).2,(rootFacts hs).2] at eq

theorem copy_edge_count (g : Edges) : (quotient (blow g)).length = (quotient g).length := by
  let relabel (e : Nat × Nat) := (copyRoot g e.1,copyRoot g e.2)
  have stable (x : Nat) (hx : x ∈ vertices g) :
      copyRoot g (representative g x) = copyRoot g x :=
    (copyRoot_iff (representative_active hx)).mpr (representative_fixed hx)
  have image : g.toFinset.image relabel = (quotient g).toFinset.image relabel := by
    ext p
    simp only [Finset.mem_image,List.mem_toFinset,mem_quotient]
    constructor
    · rintro ⟨e,he,rfl⟩
      have a : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
      have b : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inr rfl⟩
      exact ⟨_,⟨e,he,rfl⟩,Prod.ext (stable _ a) (stable _ b)⟩
    · rintro ⟨_,⟨e,he,rfl⟩,rfl⟩
      have a : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
      have b : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inr rfl⟩
      exact ⟨e,he,Prod.ext (stable _ a).symm (stable _ b).symm⟩
  have counts (f : Edges) : (quotient f).toFinset.card = (quotient f).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [← counts,← counts,copy_edges,image]
  apply Finset.card_image_of_injOn
  intro a ha b hb same
  obtain ⟨e,he,rfl⟩ := mem_quotient.mp (List.mem_toFinset.mp ha)
  obtain ⟨f,hf,rfl⟩ := mem_quotient.mp (List.mem_toFinset.mp hb)
  have eLeft : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
  have eRight : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inr rfl⟩
  have fLeft : f.1 ∈ vertices g := vertices_iff.mpr ⟨f,hf,.inl rfl⟩
  have fRight : f.2 ∈ vertices g := vertices_iff.mpr ⟨f,hf,.inr rfl⟩
  apply Prod.ext
  · apply (copyRoot_iff eLeft).mp
    exact (stable _ eLeft).symm.trans ((congrArg Prod.fst same).trans (stable _ fLeft))
  · apply (copyRoot_iff eRight).mp
    exact (stable _ eRight).symm.trans ((congrArg Prod.snd same).trans (stable _ fRight))

theorem blow_compression (g : Edges) :
    (roots (blow g)).toFinset.card ≤ (vertices g).toFinset.card ∧
    (quotient (blow g)).length ≤ g.length := by
  refine ⟨by rw [copy_roots]; exact Finset.card_image_le,?_⟩
  have nodup : (quotient (blow g)).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nodup,copy_edges]
  exact Finset.card_image_le.trans (List.toFinset_card_le g)

open SaturationClones.Coverage (positive negative matched_fixed_answers)
open DoubleCover.Tie.FixedPoint.Coverage (cycleSix twoTriangles same_counts)

theorem matched_compression :
    (roots positive).toFinset.card ≤ 42 ∧ (quotient positive).length ≤ 90 ∧
    (roots negative).toFinset.card ≤ 42 ∧ (quotient negative).length ≤ 90 ∧
    weightedWithin (compress (positive,189)) ∧ ¬weightedWithin (compress (negative,189)) := by
  obtain ⟨a,b,c,d⟩ := same_counts
  have left := blow_compression (pad cycleSix)
  have right := blow_compression (pad twoTriangles)
  rw [a,b] at left
  rw [c,d] at right
  exact ⟨left.1,left.2,right.1,right.2,
    (compress_exact (positive,189)).mpr matched_fixed_answers.1.2,
    fun h => matched_fixed_answers.2.2 ((compress_exact (negative,189)).mp h)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwinQuotient
