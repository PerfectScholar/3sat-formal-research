
import ResidualQuarticReturnIndexedLinear
import ResidualFourLiteralReturnFixture
import ResidualScopeGuardStarTriangleFreeNative
import ResidualPrivateWireCopyFoldControls

namespace CanonicalResidual.FourLiteralReturn.Indexed.Controls

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open ThreeLiteralClosure (Lit)
open BoundedInputResolution (opposite)
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

private theorem in_support {r : Clause Nat} {l : Lit} (h : l ∈ r) : l.1 ∈ support r :=
  support_mem.mpr ⟨l,h,rfl⟩

theorem no_triangle_no_return {f : CNF Nat} (barrier : NoTriangle f) : recover f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro out found
  obtain ⟨a,ha,b,hb,row,yes,_⟩ := mem_recover.mp found
  obtain ⟨c,polarity,left,_,apart,_⟩ := query_spec yes
  obtain ⟨t,p,x⟩ := a
  obtain ⟨v,q,y⟩ := b
  change v = opposite t at polarity
  subst v
  obtain ⟨r,hr,hR⟩ := mem_index.mp ha
  obtain ⟨s,hs,hS⟩ := mem_index.mp hb
  obtain ⟨u,hu,hU⟩ := mem_index.mp left
  have oppFirst (a : Lit) : (opposite a).1 = a.1 := rfl
  have apart' := apart
  change ([t.1,p.1,q.1,x.1,y.1,c.1] : List Nat).Nodup at apart'
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at apart'
  have tInR : t ∈ r := hR.mem_iff.mpr (by simp [View.row])
  have pInR : p ∈ r := hR.mem_iff.mpr (by simp [View.row])
  have tInS : opposite t ∈ s := hS.mem_iff.mpr (by simp [View.row])
  have qInS : q ∈ s := hS.mem_iff.mpr (by simp [View.row])
  have yInS : y ∈ s := hS.mem_iff.mpr (by simp [View.row])
  have yInU : y ∈ u := hU.mem_iff.mpr (by simp [View.row])
  have pInU : opposite p ∈ u := hU.mem_iff.mpr (by simp [View.row])
  have rs : r ≠ s := by
    intro eq
    have seen := hS.mem_iff.mp (eq ▸ pInR)
    simp only [View.row,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h
    · have equal := congrArg Prod.fst h
      rw [oppFirst] at equal
      grind
    · have equal := congrArg Prod.fst h
      grind
    · have equal := congrArg Prod.fst h
      grind
  have su : s ≠ u := by
    intro eq
    have seen := hU.mem_iff.mp (eq ▸ qInS)
    simp only [View.row,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h
    · have equal := congrArg Prod.fst h
      rw [oppFirst] at equal
      grind
    · have equal := congrArg Prod.fst h
      grind
    · have equal := congrArg Prod.fst h
      grind
  have ur : u ≠ r := by
    intro eq
    have seen := hU.mem_iff.mp (eq.symm ▸ tInR)
    simp only [View.row,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h
    · have equal := congrArg Prod.fst h
      rw [oppFirst] at equal
      grind
    · have equal := congrArg Prod.fst h
      grind
    · have equal := congrArg Prod.fst h
      grind
  have acrossT : t.1 ∈ support r ∩ support s :=
    Finset.mem_inter.mpr ⟨in_support tInR,in_support (l := opposite t) tInS⟩
  have acrossY : y.1 ∈ support s ∩ support u :=
    Finset.mem_inter.mpr ⟨in_support yInS,in_support yInU⟩
  have acrossP : p.1 ∈ support u ∩ support r :=
    Finset.mem_inter.mpr ⟨in_support (l := opposite p) pInU,in_support pInR⟩
  have impossible := barrier r hr s hs u hu rs su ur _ acrossT _ acrossY _ acrossP
  grind

theorem no_return_hard :
    NPHard encCNF {f : CNF Nat | (Padding.Shape f ∧ f ≠ []) ∧ enrich f = f ∧ f.Satisfiable} := by
  have same :
      {f : CNF Nat | (Padding.Shape f ∧ f ≠ []) ∧ enrich f = f ∧ f.Satisfiable} =
        {f : CNF Nat | (Padding.Shape f ∧ f ≠ []) ∧ f.Satisfiable} := by
    ext f
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨shape,_,yes⟩ => ⟨shape,yes⟩,
      fun ⟨shape,yes⟩ => ⟨shape,by simp [enrich,no_triangle_no_return shape.1.2],yes⟩⟩
  rw [same]
  exact Encoding.shape_npHard

open PrivateWireContraction.CopyFold (paint mark fold exact_three_only_reindexes)
open PrivateWireContraction.Image (projectedHard)

private theorem paint_no_triangle {f : CNF Nat} {s : Nat → Nat × Bool}
    (shape : NoTriangle f) (inj : Set.InjOn (fun v => (s v).1) {v | v ∈ f.vars}) :
    NoTriangle (paint s f) := by
  have pull {r : Clause Nat} (hr : r ∈ f) {v : Nat} (h : v ∈ support (r.map (mark s))) :
      ∃ w ∈ support r, (s w).1 = v ∧ w ∈ f.vars := by
    obtain ⟨l,hl,eq⟩ := support_mem.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact ⟨k.1,in_support hk,eq,CNF.mem_vars.mpr ⟨r,hr,k.2,hk⟩⟩
  have pair {r row : Clause Nat} (hr : r ∈ f) (hs : row ∈ f) {v : Nat}
      (h : v ∈ support (r.map (mark s)) ∩ support (row.map (mark s))) :
      ∃ w ∈ support r ∩ support row, (s w).1 = v := by
    obtain ⟨left,right⟩ := Finset.mem_inter.mp h
    obtain ⟨a,ha,eqA,aLive⟩ := pull hr left
    obtain ⟨b,hb,eqB,bLive⟩ := pull hs right
    obtain rfl := inj aLive bLive (eqA.trans eqB.symm)
    exact ⟨a,Finset.mem_inter.mpr ⟨ha,hb⟩,eqA⟩
  intro r hr u hu v hv ru uv vr x hx y hy z hz
  obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u0,hu0,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v0,hv0,rfl⟩ := List.mem_map.mp hv
  obtain ⟨a,ha,ax⟩ := pair hr0 hu0 hx
  obtain ⟨b,hb,by'⟩ := pair hu0 hv0 hy
  obtain ⟨c,hc,cz⟩ := pair hv0 hr0 hz
  have hit := shape r0 hr0 u0 hu0 v0 hv0
    (fun eq => ru (by rw [eq])) (fun eq => uv (by rw [eq])) (fun eq => vr (by rw [eq])) _ ha _ hb _ hc
  rw [← ax,← by',← cz]
  rcases hit with h | h | h
  · exact .inl (congrArg (fun v => (s v).1) h)
  · exact .inr (.inl (congrArg (fun v => (s v).1) h))
  · exact .inr (.inr (congrArg (fun v => (s v).1) h))

theorem actual_no_return {f : CNF Nat} (shape : Padding.Shape f) :
    recover (fold (projectedHard f)) = [] := by
  obtain ⟨s,inj,order⟩ := exact_three_only_reindexes (CanonicalResidual.CoveredPivot.Linear.exact_three shape.1)
  have after : NoTriangle (paint s f) := paint_no_triangle shape.2 inj
  apply no_triangle_no_return
  intro r hr u hu v hv ru uv vr x hx y hy z hz
  exact after r (order.mem_iff.mp hr) u (order.mem_iff.mp hu) v (order.mem_iff.mp hv) ru uv vr
    x hx y hy z hz

def ClosedImageSAT : Set (CNF Nat) :=
  {g | (∃ source : CNF Nat, Padding.Shape source ∧ g = fold (projectedHard source)) ∧
    (recover g = [] ∧ g.Satisfiable)}

set_option maxHeartbeats 900000 in
attribute [local irreducible] ComputableInPolyTime fold projectedHard Encoding.reduce recover in
theorem actual_closed_image_hard : NPHard encCNF ClosedImageSAT := by
  obtain ⟨gadget⟩ := Padding.gadget_exists
  let src := Encoding.reduce gadget
  have comp : ComputableInPolyTime (fold ∘ projectedHard ∘ src) encCNF encCNF :=
    PrivateWireContraction.CopyFold.fold_poly.comp
    (PrivateWireContraction.Image.projectedHard_poly.comp (Encoding.reduce_poly gadget))
  apply EUThreeSAT_npHard.trans
  refine ⟨fold ∘ projectedHard ∘ src,comp,fun f => ?_⟩
  have shape := (Encoding.reduce_shape gadget f).1
  let residual := fold (projectedHard (src f))
  have ready : ∃ source : CNF Nat, Padding.Shape source ∧ residual = fold (projectedHard source) :=
    ⟨src f,shape,rfl⟩
  have sat := (PrivateWireContraction.CopyFold.fold_sat (projectedHard (src f))).trans
    (PrivateWireContraction.Image.projectedHard_exact (src f))
  change residual.Satisfiable ↔ (∀ r ∈ src f, (r : Clause Nat).length ≤ 3) ∧ (src f).Satisfiable at sat
  have width : ∀ r ∈ src f, (r : Clause Nat).length ≤ 3 := fun r used => (shape.1.1 r used).1.le
  change f ∈ EUThreeSAT ↔ (∃ source : CNF Nat, Padding.Shape source ∧
    residual = fold (projectedHard source)) ∧ (recover residual = [] ∧ residual.Satisfiable)
  rw [and_iff_right ready,and_iff_right (actual_no_return shape)]
  exact ((sat.trans (and_iff_right width)).trans (Encoding.reduce_exact gadget f)).symm

open CanonicalResidual.FourLiteralReturn.Fixture (source target)

theorem closed_and_open_signs :
    target true ∈ recover (source true) ∧ recover (source false) = [] := by
  decide +kernel

private def overlap : CNF Nat :=
  [[(1,true),(3,false),(4,false)],[(1,false),(3,true),(5,false)],
   [(2,true),(4,true),(5,true)],[(1,false),(3,false),(4,false)]]

theorem overlap_outside_exact_coverage :
    ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet overlap) [(3,false),(2,true),(5,true)] ∈
      FourLiteralReturn.recover overlap ∧ recover overlap = [] := by
  decide +kernel

private def star : CNF Nat := (List.range 8).map fun i =>
  [(0,i < 4),(2*i+1,true),(2*i+2,true)]

theorem star_no_intermediate_rows :
    (FourLiteralReturn.quartic star).length = 32 ∧ (index star).length = 48 ∧ recover star = [] := by
  decide +kernel

#print axioms no_triangle_no_return
#print axioms no_return_hard
#print axioms actual_no_return
#print axioms actual_closed_image_hard
#print axioms closed_and_open_signs
#print axioms overlap_outside_exact_coverage
#print axioms star_no_intermediate_rows

end CanonicalResidual.FourLiteralReturn.Indexed.Controls
