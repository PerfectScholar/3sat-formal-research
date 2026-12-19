import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def unitIntervalHit (ps : List FieldInterval) (lo hi : Int) : Bool :=
  ps.any fun p=>decide (p.1≤hi ∧ lo<p.2)

theorem unit_interval_hit_exact {ps : List FieldInterval}
    (widths : ∀ p∈ps,p.1<p.2) {lo hi : Int} (order : lo≤hi) :
    unitIntervalHit ps lo hi=true↔∃ x,unitIntervalUnion ps x ∧ lo≤x ∧ x≤hi := by
  simp only [unitIntervalHit,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,mem,lower,upper⟩
    let x := max lo p.1
    refine ⟨x,⟨p,mem,?_⟩,le_max_left _ _,max_le order lower⟩
    unfold unitIntervalContains
    exact ⟨le_max_right _ _,max_lt upper (widths p mem)⟩
  · rintro ⟨x,⟨p,mem,inside⟩,lower,upper⟩
    exact ⟨p,mem,inside.1.trans upper,lt_of_le_of_lt lower inside.2⟩

def erodedAnchorHit (radius : Nat) (p : FieldInterval) (lo hi : Int) : Bool :=
  let range := erodedRange radius p
  decide (lo≤range.1 ∧ range.1≤hi) || decide (lo≤range.2 ∧ range.2≤hi)

def erodedRangeHit (radius : Nat) (p : FieldInterval) (lo hi : Int) : Bool :=
  let range := erodedRange radius p
  decide (range.1≤hi ∧ lo≤range.2)

def thickFiberRangeQuery (radius : Nat) (ps : List FieldInterval) (lo hi : Int) : Option Bool :=
  if hi<lo then some false
  else if ps.any (fun p=>erodedAnchorHit radius p lo hi) then some true
  else if !(ps.any (fun p=>erodedRangeHit radius p lo hi)) then some false
  else if lo+2*(radius:Int)≤hi then some (unitIntervalHit ps (lo+(radius:Int)) (hi-(radius:Int)))
  else none

theorem radius_fiber_wide_query {keys : List Int} {radius : Nat} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {q lo hi : Int}
    (wide : lo+2*(radius:Int)≤hi) :
    unitIntervalHit (radiusFiberList keys radius vs q) (lo+(radius:Int)) (hi-(radius:Int))=true↔
      ∃ y,pointScore vs q y ∧ lo≤y ∧ y≤hi := by
  let ps := radiusFiberList keys radius vs q
  have valid := unit_fiber_radius_thick_valid keys radius vs q
  have width (p : FieldInterval) (mem : p∈ps) : p.1<p.2 := by
    have h := valid.1 p mem
    omega
  have order : lo+(radius:Int)≤hi-(radius:Int) := by omega
  rw [unit_interval_hit_exact width order]
  constructor
  · rintro ⟨x,inside,l,h⟩
    obtain ⟨y,actual,close⟩ := (unit_fiber_radius_exact keys radius vs cover q x).mp inside
    exact ⟨y,actual,by omega,by omega⟩
  · rintro ⟨y,actual,l,h⟩
    let x := max (lo+(radius:Int)) (y-(radius:Int))
    have low : lo+(radius:Int)≤x := le_max_left _ _
    have high : x≤hi-(radius:Int) := max_le order (by omega)
    have close : (x-y).natAbs≤radius := by
      unfold x
      omega
    have inside := (unit_fiber_radius_exact keys radius vs cover q x).mpr ⟨y,actual,close⟩
    exact ⟨x,inside,low,high⟩

theorem thick_fiber_range_query_exact {keys : List Int} {radius : Nat} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {q lo hi : Int} {o : Bool}
    (hit : thickFiberRangeQuery radius (radiusFiberList keys radius vs q) lo hi=some o) :
    o=true↔∃ y,pointScore vs q y ∧ lo≤y ∧ y≤hi := by
  let ps := radiusFiberList keys radius vs q
  by_cases empty : hi<lo
  · have eq : false=o := by simpa [thickFiberRangeQuery,ps,empty] using hit
    rw [← eq]
    exact ⟨fun h=>by contradiction,fun ⟨_,_,_,_⟩=>by omega⟩
  · by_cases anchor : ps.any (fun p=>erodedAnchorHit radius p lo hi)=true
    · have eq : true=o := by simpa [thickFiberRangeQuery,ps,empty,anchor] using hit
      rw [← eq]
      constructor
      · intro _
        obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp anchor
        have ends := radius_fiber_endpoints_actual keys radius vs cover mem
        simp only [erodedAnchorHit,erodedRange,Bool.or_eq_true] at yes
        rcases yes with h | h
        · have hh := of_decide_eq_true h
          exact ⟨p.1+(radius:Int),ends.1,hh.1,hh.2⟩
        · have hh := of_decide_eq_true h
          exact ⟨p.2-1-(radius:Int),ends.2,hh.1,hh.2⟩
      · intro _
        rfl
    · by_cases overlaps : ps.any (fun p=>erodedRangeHit radius p lo hi)=true
      · by_cases wide : lo+2*(radius:Int)≤hi
        · have eq : unitIntervalHit ps (lo+(radius:Int)) (hi-(radius:Int))=o := by
            simpa [thickFiberRangeQuery,ps,empty,anchor,overlaps,wide] using hit
          rw [← eq]
          exact radius_fiber_wide_query cover wide
        · simp [thickFiberRangeQuery,ps,empty,anchor,overlaps,wide] at hit
      · have eq : false=o := by simpa [thickFiberRangeQuery,ps,empty,anchor,overlaps] using hit
        rw [← eq]
        constructor
        · intro h
          contradiction
        · rintro ⟨y,actual,l,h⟩
          exfalso
          obtain ⟨p,mem,lower,upper⟩ := radius_fiber_contains_actual keys radius vs cover actual
          apply overlaps
          refine List.any_eq_true.mpr ⟨p,mem,?_⟩
          simp [erodedRangeHit,erodedRange,show p.1+(radius:Int)≤hi by omega,
            show lo≤p.2-1-(radius:Int) by omega]

#print axioms radius_fiber_wide_query
#print axioms thick_fiber_range_query_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
