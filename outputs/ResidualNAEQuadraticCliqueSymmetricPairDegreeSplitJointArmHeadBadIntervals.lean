import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadAffineKnots

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def rangeContains (range : ScoreRange) (x : Int) : Prop := range.1≤x ∧ x≤range.2

def validRanges (xs : List ScoreRange) : List ScoreRange := xs.filter fun p=>decide (p.1≤p.2)

def affineBadRanges (l : AffineValue) (lo hi : Int) : List ScoreRange :=
  if hi<lo then []
  else if l.1=0 then if l.2=0 then [] else [(lo,hi)]
  else
    let z := (-l.2)/l.1
    if affineAt l z=0 ∧ lo≤z ∧ z≤hi then validRanges [(lo,z-1),(z+1,hi)] else [(lo,hi)]

theorem affine_bad_ranges_exact (l : AffineValue) (lo hi x : Int) :
    (∃ p∈affineBadRanges l lo hi,rangeContains p x)↔lo≤x ∧ x≤hi ∧ affineAt l x≠0 := by
  by_cases empty : hi<lo
  · simp [affineBadRanges,empty]
    omega
  · by_cases zero : l.1=0
    · by_cases intercept : l.2=0
      · simp [affineBadRanges,empty,zero,intercept,affineAt]
      · simp [affineBadRanges,empty,zero,intercept,rangeContains,affineAt]
    · let z := (-l.2)/l.1
      have root_unique (eq : affineAt l x=0) : x=z := by
        unfold affineAt at eq
        unfold z
        rw [show -l.2=l.1*x by nlinarith only [eq],Int.mul_ediv_cancel_left x zero]
      by_cases root : affineAt l z=0 ∧ lo≤z ∧ z≤hi
      · have left : ∀ y,affineAt l y=0→y=z := by
          intro y eq
          unfold affineAt at eq
          unfold z
          rw [show -l.2=l.1*y by nlinarith only [eq],Int.mul_ediv_cancel_left y zero]
        have neq : affineAt l x≠0↔x≠z := by
          constructor
          · intro a h
            exact a (h.symm ▸ root.1)
          · intro a h
            exact a (left x h)
        have ranges : affineBadRanges l lo hi=validRanges [(lo,z-1),(z+1,hi)] := by
          unfold affineBadRanges
          rw [ite_eq_right empty,ite_eq_right zero]
          change (if affineAt l z=0 ∧ lo≤z ∧ z≤hi then _ else _) = _
          rw [ite_eq_left root]
        rw [ranges]
        constructor
        · rintro ⟨p,mem,h⟩
          obtain ⟨pm,_⟩ := List.mem_filter.mp mem
          have cases : p=(lo,z-1) ∨ p=(z+1,hi) := by simpa using pm
          rcases cases with rfl | rfl
          · exact ⟨h.1,by have u:=h.2; omega,neq.mpr (by have u:=h.2; omega)⟩
          · exact ⟨by have low:=h.1; omega,h.2,neq.mpr (by have low:=h.1; omega)⟩
        · rintro ⟨low,high,bad⟩
          have ne := neq.mp bad
          by_cases lt : x<z
          · refine ⟨(lo,z-1),List.mem_filter.mpr ⟨by simp,decide_eq_true_eq.mpr (by omega)⟩,low,by omega⟩
          · refine ⟨(z+1,hi),List.mem_filter.mpr ⟨by simp,decide_eq_true_eq.mpr (by omega)⟩,by omega,high⟩
      · have no : lo≤x→x≤hi→affineAt l x≠0 := by
          intro lower upper h
          have eq := root_unique h
          apply root
          rw [eq] at lower upper h
          exact ⟨h,lower,upper⟩
        have ranges : affineBadRanges l lo hi=[(lo,hi)] := by
          unfold affineBadRanges
          rw [ite_eq_right empty,ite_eq_right zero]
          change (if affineAt l z=0 ∧ lo≤z ∧ z≤hi then _ else _) = _
          rw [ite_eq_right root]
        rw [ranges]
        constructor
        · rintro ⟨p,mem,h⟩
          have eq : p=(lo,hi) := by simpa using mem
          rw [eq] at h
          exact ⟨h.1,h.2,no h.1 h.2⟩
        · rintro ⟨lower,upper,_⟩
          exact ⟨(lo,hi),List.mem_cons_self,lower,upper⟩
def headRangeAnchors (rs : Ramps) (w lo hi : Int) : List Int :=
  lo::hi::(headKnots rs w).filter fun k=>decide (lo≤k ∧ k≤hi)

def headRangeSegments (rs : Ramps) (w lo hi : Int) : List ScoreRange :=
  let anchors := headRangeAnchors rs w lo hi
  (anchors.flatMap fun a=>anchors.map fun b=>(a,b)).filter fun p=>
    decide (p.1≤p.2) && (headKnots rs w).all (fun k=>!(decide (p.1<k ∧ k<p.2)))

theorem head_range_anchor_inside {rs : Ramps} {w lo hi x : Int} (order : lo≤hi)
    (mem : x∈headRangeAnchors rs w lo hi) : lo≤x ∧ x≤hi := by
  simp only [headRangeAnchors,List.mem_cons,List.mem_filter,decide_eq_true_eq] at mem
  rcases mem with rfl | rfl | h
  · exact ⟨le_rfl,order⟩
  · exact ⟨order,le_rfl⟩
  · exact h.2

theorem head_range_segment_spec {rs : Ramps} {w lo hi : Int} {p : ScoreRange}
    (order : lo≤hi) (mem : p∈headRangeSegments rs w lo hi) :
    lo≤p.1 ∧ p.1≤p.2 ∧ p.2≤hi ∧
      ∀ k∈headKnots rs w,¬(p.1<k ∧ k<p.2) := by
  unfold headRangeSegments at mem
  obtain ⟨raw,test⟩ := List.mem_filter.mp mem
  obtain ⟨a,ha,raw⟩ := List.mem_flatMap.mp raw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp raw
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at test
  refine ⟨(head_range_anchor_inside order ha).1,test.1,(head_range_anchor_inside order hb).2,?_⟩
  intro k hk
  exact fun inRange=>by simpa [inRange] using test.2 k hk

theorem head_range_segment_cover (rs : Ramps) (w lo hi x : Int) (lower : lo≤x) (upper : x≤hi) :
    ∃ p∈headRangeSegments rs w lo hi,rangeContains p x := by
  classical
  let anchors := headRangeAnchors rs w lo hi
  have loMem : lo∈anchors := List.mem_cons_self
  have hiMem : hi∈anchors := List.mem_cons_of_mem _ List.mem_cons_self
  let L := anchors.toFinset.filter (fun k=>k≤x)
  let R := anchors.toFinset.filter (fun k=>x≤k)
  have nonemptyL : L.Nonempty := ⟨lo,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr loMem,lower⟩⟩
  have nonemptyR : R.Nonempty := ⟨hi,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hiMem,upper⟩⟩
  let a := L.max' nonemptyL
  let b := R.min' nonemptyR
  have am := Finset.mem_filter.mp (Finset.max'_mem L nonemptyL)
  have bm := Finset.mem_filter.mp (Finset.min'_mem R nonemptyR)
  have aMem : a∈anchors := List.mem_toFinset.mp am.1
  have bMem : b∈anchors := List.mem_toFinset.mp bm.1
  have ax : a≤x := am.2
  have xb : x≤b := bm.2
  have no (k : Int) (hk : k∈headKnots rs w) : ¬(a<k ∧ k<b) := by
    intro inside
    have low := (head_range_anchor_inside (lower.trans upper) aMem).1
    have high := (head_range_anchor_inside (lower.trans upper) bMem).2
    have km : k∈anchors := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨hk,decide_eq_true_eq.mpr ⟨by omega,by omega⟩⟩))
    by_cases left : k≤x
    · have m : k∈L := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr km,left⟩
      have e := Finset.le_max' L k m
      change k≤a at e
      omega
    · have m : k∈R := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr km,by omega⟩
      have e := Finset.min'_le R k m
      change b≤k at e
      omega
  refine ⟨(a,b),?_,ax,xb⟩
  unfold headRangeSegments
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨a,aMem,List.mem_map_of_mem bMem⟩,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  exact ⟨ax.trans xb,fun k hk=>by simp [no k hk]⟩

def headBadRanges (rs : Ramps) (w : Int) (l : AffineValue) (lo hi : Int) : List ScoreRange :=
  (headRangeSegments rs w lo hi).flatMap fun p=>
    let source := headLineAt rs w p.1
    affineBadRanges (source.1-l.1,source.2-l.2) p.1 p.2

theorem head_bad_ranges_exact {rs : Ramps} {w : Int} {l : AffineValue} {lo hi x : Int}
    (order : lo≤hi) :
    (∃ p∈headBadRanges rs w l lo hi,rangeContains p x)↔
      lo≤x ∧ x≤hi ∧ patchPairValue rs w x≠affineAt l x := by
  constructor
  · rintro ⟨p,mem,contains⟩
    obtain ⟨seg,hs,hp⟩ := List.mem_flatMap.mp mem
    have spec := head_range_segment_spec order hs
    let source := headLineAt rs w seg.1
    have bad := (affine_bad_ranges_exact (source.1-l.1,source.2-l.2) seg.1 seg.2 x).mp ⟨p,hp,contains⟩
    have eq := head_line_at_right rs w seg.1 x bad.1
      (fun k hk h=>spec.2.2.2 k hk ⟨h.1,by omega⟩)
    refine ⟨by omega,by omega,?_⟩
    intro zero
    apply bad.2.2
    change patchPairValue rs w x=affineAt source x at eq
    unfold affineAt at eq zero ⊢
    linarith only [eq,zero]
  · rintro ⟨lower,upper,bad⟩
    obtain ⟨seg,hs,hx⟩ := head_range_segment_cover rs w lo hi x lower upper
    have spec := head_range_segment_spec order hs
    let source := headLineAt rs w seg.1
    have eq := head_line_at_right rs w seg.1 x hx.1
      (fun k hk h=>spec.2.2.2 k hk ⟨h.1,lt_of_lt_of_le h.2 hx.2⟩)
    have ne : affineAt (source.1-l.1,source.2-l.2) x≠0 := by
      intro zero
      apply bad
      change patchPairValue rs w x=affineAt source x at eq
      unfold affineAt at eq zero ⊢
      linarith only [eq,zero]
    obtain ⟨p,hp,contains⟩ := (affine_bad_ranges_exact (source.1-l.1,source.2-l.2) seg.1 seg.2 x).mpr
      ⟨hx.1,hx.2,ne⟩
    exact ⟨p,List.mem_flatMap.mpr ⟨seg,hs,hp⟩,contains⟩

#print axioms affine_bad_ranges_exact
#print axioms head_range_segment_cover
#print axioms head_bad_ranges_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

