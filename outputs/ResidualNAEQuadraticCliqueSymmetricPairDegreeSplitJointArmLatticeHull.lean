import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitFiberGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def latticeField (d : Nat) (r x : Int) : Int := (d:Int)*x+r

def latticeHeadKnots (rs : Ramps) (w : Int) (d : Nat) (r : Int) : List Int :=
  (headKnots rs w).flatMap fun k=>[(k-r)/(d:Int),(k-r)/(d:Int)+1]

def latticeHeadPoint (rs : Ramps) (w : Int) (l : AffineValue) (d : Nat) (r x : Int) : Bool :=
  headGraphPoint rs w l (latticeField d r x)

def latticeHeadHull (rs : Ramps) (w : Int) (l : AffineValue) (d : Nat) (r : Int) (range : ScoreRange) : Bool :=
  (latticeHeadPoint rs w l d r range.1 && latticeHeadPoint rs w l d r range.2) &&
    (latticeHeadKnots rs w d r).all (fun k=>if range.1≤k ∧ k≤range.2 then latticeHeadPoint rs w l d r k else true)

theorem lattice_field_mono (d : Nat) (r : Int) {a b : Int} (order : a≤b) :
    latticeField d r a≤latticeField d r b := by
  unfold latticeField
  have le := mul_le_mul_of_nonneg_left order (by omega : (0:Int)≤(d:Int))
  omega

theorem lattice_knots_exclude (rs : Ramps) (w : Int) (d : Nat) (pos : 0<d) (r a b : Int)
    (wide : a+1<b) (noKnot : ∀ k∈latticeHeadKnots rs w d r,¬(a<k ∧ k<b)) :
    ∀ k∈headKnots rs w,¬(latticeField d r a<k ∧ k<latticeField d r b) := by
  intro k hk inside
  let u := (k-r)/(d:Int)
  have positive : 0<(d:Int) := by omega
  have bounds := (Int.ediv_eq_iff_of_pos positive).mp (rfl : (k-r)/(d:Int)=u)
  have low : a≤u := by
    by_contra h
    have le := mul_le_mul_of_nonneg_left (show u+1≤a by omega) (le_of_lt positive)
    have l := inside.1
    unfold latticeField at l
    nlinarith only [bounds.2,le,l]
  have high : u<b := by
    by_contra h
    have le := mul_le_mul_of_nonneg_left (show b≤u by omega) (le_of_lt positive)
    have h' := inside.2
    unfold latticeField at h'
    nlinarith only [bounds.1,le,h']
  have one : u∈latticeHeadKnots rs w d r := List.mem_flatMap.mpr ⟨k,hk,by simp [u]⟩
  have two : u+1∈latticeHeadKnots rs w d r := List.mem_flatMap.mpr ⟨k,hk,by simp [u]⟩
  by_cases strict : a<u
  · exact noKnot u one ⟨strict,high⟩
  · exact noKnot (u+1) two ⟨by omega,by omega⟩

theorem lattice_head_interpolates (rs : Ramps) (w : Int) (d : Nat) (pos : 0<d) (r : Int) :
    ∀ lo hi,InterpolatesBetween (fun x=>patchPairValue rs w (latticeField d r x))
      (latticeHeadKnots rs w d r) lo hi := by
  intro lo hi a b x _ _ ax xb noKnot
  by_cases short : b≤a+1
  · have h : x=a ∨ x=b := by omega
    rcases h with rfl | rfl <;> ring
  · have noOriginal := lattice_knots_exclude rs w d pos r a b (by omega) noKnot
    have h := head_difference_between_knots rs w (latticeField d r a) (latticeField d r b) (latticeField d r x)
      (lattice_field_mono d r ax) (lattice_field_mono d r xb) noOriginal
    let F := fun y=>patchPairValue rs w (latticeField d r y)
    have left : latticeField d r b-latticeField d r a=(d:Int)*(b-a) := by unfold latticeField; ring
    have mid : latticeField d r b-latticeField d r x=(d:Int)*(b-x) := by unfold latticeField; ring
    have right : latticeField d r x-latticeField d r a=(d:Int)*(x-a) := by unfold latticeField; ring
    rw [left,mid,right] at h
    change (d:Int)*(b-a)*F x=(d:Int)*(b-x)*F a+(d:Int)*(x-a)*F b at h
    have z : (d:Int)*((b-a)*F x-((b-x)*F a+(x-a)*F b))=0 := by linear_combination h
    have nz : (d:Int)≠0 := by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)

theorem lattice_head_hull_exact {rs : Ramps} {w : Int} {l : AffineValue}
    {d : Nat} (pos : 0<d) {r : Int} {range : ScoreRange} (ordered : range.1≤range.2) :
    latticeHeadHull rs w l d r range=true ↔
      ∀ x,range.1≤x→x≤range.2→patchPairValue rs w (latticeField d r x)=affineAt l (latticeField d r x) := by
  constructor
  · intro passed
    simp only [latticeHeadHull,latticeHeadPoint,headGraphPoint,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at passed
    let F := fun x=>patchPairValue rs w (latticeField d r x)
    let A := l.1*(d:Int)
    let B := l.1*r+l.2
    have relation (x : Int) : affineAt l (latticeField d r x)=A*x+B := by
      unfold affineAt latticeField A B
      ring
    have lo : F range.1=A*range.1+B := passed.1.1.trans (relation _)
    have hi : F range.2=A*range.2+B := passed.1.2.trans (relation _)
    have knots (k : Int) (mem : k∈latticeHeadKnots rs w d r) (lower : range.1≤k) (upper : k≤range.2) :
        F k=A*k+B := by
      have eq : F k=affineAt l (latticeField d r k) := by
        simpa [lower,upper,F] using passed.2 k mem
      exact eq.trans (relation _)
    have all := knot_line_complete F (latticeHeadKnots rs w d r) range.1 range.2 A B
      (lattice_head_interpolates rs w d pos r _ _) lo hi knots
    intro x low high
    exact (all x low high).trans (relation x).symm
  · intro fits
    simp only [latticeHeadHull,latticeHeadPoint,headGraphPoint,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
    refine ⟨⟨fits _ le_rfl ordered,fits _ ordered le_rfl⟩,?_⟩
    intro k _
    by_cases inside : range.1≤k ∧ k≤range.2
    · simp [inside,fits k inside.1 inside.2]
    · simp [inside]

theorem lattice_hull_controls :
    latticeHeadHull [(2,1)] 1 (0,0) 4 0 (0,0)=true ∧
    latticeHeadHull [(2,1)] 1 (0,0) 4 0 (0,1)=false := by decide

#print axioms lattice_knots_exclude
#print axioms lattice_head_interpolates
#print axioms lattice_head_hull_exact
#print axioms lattice_hull_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective


