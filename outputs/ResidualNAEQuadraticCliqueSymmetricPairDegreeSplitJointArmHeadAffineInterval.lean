import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmRoundedCoarse

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem ramp_signed_left (t : Nat) (h : Int) (bound : h≤ -(t:Int)) :
    rampValue t h.natAbs=(t:Int)+h := by
  rw [signed_ramp_min,min_eq_right (by omega : (t:Int)+h≤(t:Int)-h),
    min_eq_right (by omega : (t:Int)+h≤0)]

theorem ramp_signed_right (t : Nat) (h : Int) (bound : (t:Int)≤h) :
    rampValue t h.natAbs=(t:Int)-h := by
  rw [signed_ramp_min,min_eq_left (by omega : (t:Int)-h≤(t:Int)+h),
    min_eq_right (by omega : (t:Int)-h≤0)]

theorem ramp_signed_middle (t : Nat) (h : Int) (lo : -(t:Int)≤h) (hi : h≤(t:Int)) :
    rampValue t h.natAbs=0 := by
  rw [signed_ramp_min,min_eq_left (le_min (by omega) (by omega))]

theorem ramp_between_knots (t : Nat) (a b h : Int) (lo : a≤h) (hi : h≤b)
    (neg : ¬(a< -(t:Int) ∧ -(t:Int)<b)) (pos : ¬(a<(t:Int) ∧ (t:Int)<b)) :
    (b-a)*rampValue t h.natAbs =
      (b-h)*rampValue t a.natAbs+(h-a)*rampValue t b.natAbs := by
  by_cases left : b≤ -(t:Int)
  · rw [ramp_signed_left t a (by omega),ramp_signed_left t b left,ramp_signed_left t h (by omega)]
    ring
  · by_cases right : (t:Int)≤a
    · rw [ramp_signed_right t a right,ramp_signed_right t b (by omega),ramp_signed_right t h (by omega)]
      ring
    · have al : -(t:Int)≤a := by omega
      have bh : b≤(t:Int) := by omega
      rw [ramp_signed_middle t a al (by omega),ramp_signed_middle t b (by omega) bh,
        ramp_signed_middle t h (by omega) (by omega)]
      ring

theorem signed_profile_between_knots (rs : Ramps) (a b h : Int) (lo : a≤h) (hi : h≤b)
    (noKnot : ∀ r∈rs, ¬(a< -(r.1:Int) ∧ -(r.1:Int)<b) ∧ ¬(a<(r.1:Int) ∧ (r.1:Int)<b)) :
    (b-a)*signedProfile rs h =
      (b-h)*signedProfile rs a+(h-a)*signedProfile rs b := by
  induction rs with
  | nil => simp [signedProfile,profile]
  | cons r rs ih =>
    obtain ⟨neg,pos⟩ := noKnot r List.mem_cons_self
    have one := ramp_between_knots r.1 a b h lo hi neg pos
    have tail := ih (fun p hp => noKnot p (List.mem_cons_of_mem _ hp))
    simp only [signedProfile,profile,List.map_cons,List.sum_cons] at tail ⊢
    linear_combination (r.2:Int)*one+tail

def headKnots (rs : Ramps) (w : Int) : List Int :=
  rs.flatMap fun r => [-(r.1:Int),(r.1:Int),-(r.1:Int)-w,(r.1:Int)-w]

theorem head_difference_between_knots (rs : Ramps) (w a b h : Int) (lo : a≤h) (hi : h≤b)
    (noKnot : ∀ k∈headKnots rs w, ¬(a<k ∧ k<b)) :
    (b-a)*patchPairValue rs w h =
      (b-h)*patchPairValue rs w a+(h-a)*patchPairValue rs w b := by
  have nok (r : Ramp) (hr : r∈rs) : ∀ k∈([-(r.1:Int),(r.1:Int),-(r.1:Int)-w,(r.1:Int)-w]:List Int),
      ¬(a<k ∧ k<b) := fun k hk => noKnot k (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  have tail := signed_profile_between_knots rs a b h lo hi (fun r hr =>
    ⟨nok r hr _ (by simp),nok r hr _ (by simp)⟩)
  have shifted := signed_profile_between_knots rs (w+a) (w+b) (w+h) (by omega) (by omega) (by
    intro r hr
    have low := nok r hr (-(r.1:Int)-w) (by simp)
    have high := nok r hr ((r.1:Int)-w) (by simp)
    exact ⟨by omega,by omega⟩)
  unfold patchPairValue
  linear_combination shifted-tail

def InterpolatesBetween (F : Int→Int) (ks : List Int) (lo hi : Int) : Prop :=
  ∀ a b h, lo≤a → b≤hi → a≤h → h≤b →
    (∀ k∈ks, ¬(a<k ∧ k<b)) → (b-a)*F h=(b-h)*F a+(h-a)*F b

theorem knot_line_complete (F : Int→Int) (ks : List Int) (lo hi A B : Int)
    (affine : InterpolatesBetween F ks lo hi)
    (hlo : F lo=A*lo+B) (hhi : F hi=A*hi+B)
    (knots : ∀ k∈ks, lo≤k → k≤hi → F k=A*k+B) :
    ∀ h,lo≤h → h≤hi → F h=A*h+B := by
  induction ks generalizing lo hi with
  | nil =>
    intro h low high
    by_cases zero : lo=hi
    · have eq : h=lo := by omega
      rw [eq,hlo]
    · have line := affine lo hi h le_rfl le_rfl low high (by simp)
      rw [hlo,hhi] at line
      have z : (hi-lo)*(F h-(A*h+B))=0 := by linear_combination line
      have nz : hi-lo≠0 := by omega
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)
  | cons k ks ih =>
    intro h low high
    by_cases inside : lo<k ∧ k<hi
    · have hk := knots k List.mem_cons_self (by omega) (by omega)
      by_cases side : h≤k
      · apply ih lo k _ hlo hk (fun j hj l r => knots j (List.mem_cons_of_mem _ hj) l (by omega)) h low side
        intro a b x la bk ax xb no
        exact affine a b x la (by omega) ax xb (fun j hj => by
          rcases List.mem_cons.mp hj with rfl | mem
          · omega
          · exact no j mem)
      · apply ih k hi _ hk hhi (fun j hj l r => knots j (List.mem_cons_of_mem _ hj) (by omega) r) h (by omega) high
        intro a b x ka bh ax xb no
        exact affine a b x (by omega) bh ax xb (fun j hj => by
          rcases List.mem_cons.mp hj with rfl | mem
          · omega
          · exact no j mem)
    · apply ih lo hi _ hlo hhi (fun j hj l r => knots j (List.mem_cons_of_mem _ hj) l r) h low high
      intro a b x la bh ax xb no
      exact affine a b x la bh ax xb (fun j hj => by
        rcases List.mem_cons.mp hj with rfl | mem
        · omega
        · exact no j mem)

abbrev AffineValue := Int×Int

def affineAt (l : AffineValue) (h : Int) : Int := l.1*h+l.2

def headIntervalLine (rs : Ramps) (w lo hi : Int) : AffineValue :=
  let A := if lo=hi then 0 else patchPairValue rs w (lo+1)-patchPairValue rs w lo
  (A,patchPairValue rs w lo-A*lo)

def headIntervalCheck (rs : Ramps) (w lo hi : Int) : Bool :=
  let l := headIntervalLine rs w lo hi
  (patchPairValue rs w hi == affineAt l hi) &&
  (headKnots rs w).all fun k => if lo≤k ∧ k≤hi then patchPairValue rs w k == affineAt l k else true

theorem head_interval_line_left (rs : Ramps) (w lo hi : Int) :
    patchPairValue rs w lo=affineAt (headIntervalLine rs w lo hi) lo := by
  unfold headIntervalLine affineAt
  ring

theorem head_interval_check_sound {rs : Ramps} {w lo hi : Int}
    (pass : headIntervalCheck rs w lo hi=true) :
    ∀ h,lo≤h → h≤hi → patchPairValue rs w h=affineAt (headIntervalLine rs w lo hi) h := by
  let l := headIntervalLine rs w lo hi
  change ((patchPairValue rs w hi==affineAt l hi) &&
    (headKnots rs w).all (fun k => if lo≤k ∧ k≤hi then patchPairValue rs w k==affineAt l k else true))=true at pass
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at pass
  have hiEq : patchPairValue rs w hi=affineAt l hi := pass.1
  have knots (k : Int) (hk : k∈headKnots rs w) (low : lo≤k) (high : k≤hi) :
      patchPairValue rs w k=affineAt l k := by
    have seen := pass.2 k hk
    simpa [low,high] using seen
  exact knot_line_complete (patchPairValue rs w) (headKnots rs w) lo hi l.1 l.2
    (fun a b h _ _ low high no => head_difference_between_knots rs w a b h low high no)
    (head_interval_line_left rs w lo hi) hiEq knots

theorem head_interval_check_complete {rs : Ramps} {w lo hi : Int} (ordered : lo≤hi)
    (fit : ∃ l : AffineValue, ∀ h,lo≤h → h≤hi → patchPairValue rs w h=affineAt l h) :
    headIntervalCheck rs w lo hi=true := by
  obtain ⟨l,h⟩ := fit
  have same (x : Int) (low : lo≤x) (high : x≤hi) :
      affineAt (headIntervalLine rs w lo hi) x=patchPairValue rs w x := by
    by_cases eq : lo=hi
    · have hx : x=lo := by omega
      rw [hx]
      exact (head_interval_line_left rs w lo hi).symm
    · have first := h lo le_rfl ordered
      have second := h (lo+1) (by omega) (by omega)
      have value := h x low high
      unfold headIntervalLine affineAt
      rw [ite_eq_right eq,first,second,value]
      unfold affineAt
      ring
  unfold headIntervalCheck
  simp only [Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr (same hi ordered le_rfl).symm,List.all_eq_true.mpr ?_⟩
  intro k hk
  by_cases inside : lo≤k ∧ k≤hi
  · rw [ite_eq_left inside]
    exact beq_iff_eq.mpr (same k inside.1 inside.2).symm
  · simp [inside]

#print axioms head_difference_between_knots
#print axioms head_interval_check_sound
#print axioms head_interval_check_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

