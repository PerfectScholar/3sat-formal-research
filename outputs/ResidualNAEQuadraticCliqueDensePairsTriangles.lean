import ResidualNAEQuadraticCliqueDensePairsBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)

set_option maxHeartbeats 4700000

private theorem source_reserved (es : List Coupling) {u v : Nat} (hu : u < 16) (hv : v < 16) :
    keySum (es.map sourceRow) (edge (anchor u) (anchor v)) = 0 := by
  apply key_sum_none
  rintro r used eq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  have key := congrArg (fun p : Key => p.1/2) eq
  by_cases order : anchor u ≤ anchor v
  · have p : s.1.1+16 = u := by simpa only [sourceRow,edge,order,↓reduceIte,anchor_owner] using key
    omega
  · have p : s.1.1+16 = v := by simpa only [sourceRow,edge,order,↓reduceIte,anchor_owner] using key
    omega

theorem reserved_edge (e : Energy) {u v : Nat} (hu : u < 16) (hv : v < 16) (off : u ≠ v) :
    (edge (anchor u) (anchor v),bandWeight (magnitude (Budget.normalize e).2) u v) ∈ (pad e).2 := by
  have left := pad_live.mp (anchor_live e hu)
  have right := pad_live.mp (anchor_live e hv)
  have different : anchor u ≠ anchor v := fun eq => off (anchor_eq_anchor.mp eq)
  have row := pad_complete (e := e) different left right
  have weight := padded_weight (Fixed.normalize_canonical e) different left right
  simp only [anchor_owner,off,↓reduceIte,source_reserved _ hu hv,add_zero,
    neutralWeight,anchor_tag] at weight
  rw [← weight]
  exact row

private theorem three_members {xs : List Nat} (nd : xs.Nodup) (enough : 3 ≤ xs.length) :
    ∃ x ∈ xs, ∃ y ∈ xs, ∃ z ∈ xs, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩ := xs <;> simp at enough
  obtain ⟨first,rest⟩ := List.nodup_cons.mp nd
  have next := (List.nodup_cons.mp rest).1
  exact ⟨x,by simp,y,by simp,z,by simp,
    fun h => first (by simp [h]),fun h => first (by simp [h]),fun h => next (by simp [h])⟩

private theorem outside_three (ports : List Nat) (width : ports.length ≤ 5) (offset : Nat) :
    ∃ u, ∃ v, ∃ w, offset ≤ u ∧ u < offset+8 ∧ offset ≤ v ∧ v < offset+8 ∧
      offset ≤ w ∧ w < offset+8 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      anchor u ∉ ports ∧ anchor v ∉ ports ∧ anchor w ∉ ports := by
  let band := (List.range 8).map (· + offset)
  let included := fun v => ports.contains (anchor v)
  let inside := band.filter included
  let outside := band.filter (fun v => !included v)
  have nd : band.Nodup := (List.nodup_range).map (fun _ _ h => by omega)
  have retained : (inside.map anchor).Nodup := (nd.sublist List.filter_sublist).map (fun _ _ h =>
    anchor_eq_anchor.mp h)
  have cover : inside.map anchor ⊆ ports := by
    intro x hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
    exact List.contains_iff_mem.mp (List.mem_filter.mp hv).2
  have few := retained.length_le_of_subset cover
  rw [List.length_map] at few
  have all : 8 = inside.length + outside.length := List.length_eq_length_filter_add (l := band) included
  have enough : 3 ≤ outside.length := by omega
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := three_members (nd.sublist List.filter_sublist) enough
  have data (x : Nat) (hx : x ∈ outside) : offset ≤ x ∧ x < offset+8 ∧ anchor x ∉ ports := by
    obtain ⟨present,absent⟩ := List.mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp present
    have bound := List.mem_range.mp hj
    refine ⟨by omega,by omega,?_⟩
    simpa [included] using absent
  exact ⟨u,v,w,(data u hu).1,(data u hu).2.1,(data v hv).1,(data v hv).2.1,
    (data w hw).1,(data w hw).2.1,uv,uw,vw,(data u hu).2.2,(data v hv).2.2,(data w hw).2.2⟩

private theorem outside_member {ports : List Nat} {es : List Coupling} {x y : Nat} {w : Int}
    (r : (edge x y,w) ∈ es) (hx : x ∉ ports) (hy : y ∉ ports) :
    (edge x y,w) ∈ PortPartition.outside ports es := by
  apply List.mem_filter.mpr
  refine ⟨r,?_⟩
  unfold edge
  split <;> simp [hx,hy]

private theorem edge_bit (g : Nat → Bool) (u v : Nat) :
    edgeBit g (edge u v) = (g u ^^ g v) := by
  unfold edge
  split
  · rfl
  · exact Bool.xor_comm _ _

theorem outside_unswitchable (e : Energy) (ports : List Nat) (width : ports.length ≤ 5) (negative : Bool) :
    Gauge.switchable negative (PortPartition.outside ports (pad e).2) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  obtain ⟨g,switches⟩ := (Gauge.switchable_exact _ _).mp accepted
  let offset := if negative then 0 else 8
  obtain ⟨u,v,w,lu,hu,lv,hv,lw,hw,uv,uw,vw,bu,bv,bw⟩ := outside_three ports width offset
  have top : offset+8 ≤ 16 := by cases negative <;> decide
  have a := outside_member (reserved_edge e (Nat.lt_of_lt_of_le hu top) (Nat.lt_of_lt_of_le hv top) uv) bu bv
  have b := outside_member (reserved_edge e (Nat.lt_of_lt_of_le hu top) (Nat.lt_of_lt_of_le hw top) uw) bu bw
  have c := outside_member (reserved_edge e (Nat.lt_of_lt_of_le hv top) (Nat.lt_of_lt_of_le hw top) vw) bv bw
  let k := magnitude (Budget.normalize e).2
  have kpos : 0 < k := magnitude_positive _
  have demand (i j : Nat) (li : offset ≤ i) (hi : i < offset+8) (lj : offset ≤ j) (hj : j < offset+8) :
      Gauge.demand negative (edge (anchor i) (anchor j),bandWeight k i j) = true := by
    cases negative
    · have si : signBand i = true := by simp [signBand]; change 8 ≤ i at li; change i < 16 at hi; omega
      have sj : signBand j = true := by simp [signBand]; change 8 ≤ j at lj; change j < 16 at hj; omega
      simp [Gauge.demand,Budget.preferred,bandWeight,si,sj,kpos.le]
    · have si : signBand i = false := by simp [signBand]; change i < 8 at hi; omega
      have sj : signBand j = false := by simp [signBand]; change j < 8 at hj; omega
      simp [Gauge.demand,Budget.preferred,bandWeight,si,sj,kpos]
  have one := switches _ a
  have two := switches _ b
  have three := switches _ c
  rw [edge_bit,demand u v lu hu lv hv] at one
  rw [edge_bit,demand u w lu hu lw hw] at two
  rw [edge_bit,demand v w lv hv lw hw] at three
  cases x : g (anchor u) <;> cases y : g (anchor v) <;> cases z : g (anchor w) <;> simp_all

#print axioms reserved_edge
#print axioms outside_unswitchable

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
