import ResidualHornSharedJoinHardness

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open SharedClosure (Blocks boardModel shared eligible Trace glue)
open PinSummary.ExteriorScope.BinaryComponentInterface (majority binary_cnf_majority)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (twist twist_holds)

set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem odd_trace (i : Nat) (s : Names) : SharedAffine.ParityClosed (odd i) s := by
  rintro x y z ⟨a,ha,agreeA⟩ ⟨b,hb,agreeB⟩ ⟨c,hc,agreeC⟩
  refine ⟨twist a b c,⟨twist_holds ha.1 hb.1 hc.1,rfl⟩,fun v hv => ?_⟩
  simp only [twist,agreeA v hv,agreeB v hv,agreeC v hv]

theorem link_trace (u : Nat) (l : Literal Nat) (s : Names) : SharedBinary.MajorityClosed (link u l) s := by
  rintro x y z ⟨a,ha,agreeA⟩ ⟨b,hb,agreeB⟩ ⟨c,hc,agreeC⟩
  have thin : ∀ r ∈ (link u l).2,r.length ≤ 2 := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    simp
  refine ⟨majority a b c,⟨(fun _ h => nomatch h),binary_cnf_majority thin ha.2 hb.2 hc.2⟩,fun v hv => ?_⟩
  simp only [majority,agreeA v hv,agreeB v hv,agreeC v hv]

def AffineOrBinary (bs : Blocks) : Prop := ∀ b ∈ bs,
  SharedAffine.ParityClosed b (shared bs) ∨ SharedBinary.MajorityClosed b (shared bs)

theorem encode_local_exact (f : CNF Nat) : AffineOrBinary (encode f) := by
  intro b hb
  obtain ⟨⟨r,i⟩,_,hit⟩ := List.mem_flatMap.mp hb
  rcases packet_cases.mp hit with rfl | ⟨j,_,rfl⟩
  · exact .inl (odd_trace i (shared (encode f)))
  · exact .inr (link_trace (slot i j) (r.getD j (0,false)) (shared (encode f)))

def binary (bs : Blocks) : CNF Nat := SharedBinary.frame 1 (bs,shared bs)

def affine (bs : Blocks) : Equations := SharedAffine.frame 1 (bs,shared bs)

theorem frames_exact {bs : Blocks} (shape : ∀ b ∈ bs,eligible 1 b = true) (cover : AffineOrBinary bs) :
    (∃ a, (binary bs).eval a = true ∧ (affine bs).Holds a) ↔ ∃ a,boardModel bs a := by
  constructor
  · rintro ⟨a,bin,lin⟩
    apply glue bs a
    intro b hb
    rcases cover b hb with xorClosed | majorClosed
    · have exactness := (SharedAffine.hull_represents_iff (p := (b,shared bs)) (shape b hb)
        (SharedAffine.shared_nodup bs)).mpr xorClosed
      exact (exactness a).mp ((SharedAffine.frame_exact ..).mp lin b hb)
    · exact SharedBinary.trace_of_envelope (shape b hb) majorClosed ((SharedBinary.frame_eval ..).mp bin b hb)
  · rintro ⟨a,model⟩
    have global (b : Mixed) (hb : b ∈ bs) : Trace b (shared bs) a := ⟨a,model b hb,fun _ _ => rfl⟩
    refine ⟨a,(SharedBinary.frame_eval ..).mpr (fun b hb => SharedBinary.envelope_contains_trace (shape b hb)
      (global b hb)),(SharedAffine.frame_exact ..).mpr (fun b hb => ?_)⟩
    exact (SharedAffine.hull_exact (p := (b,shared bs)) (shape b hb) (SharedAffine.shared_nodup bs)).1 a
      (global b hb)

private theorem absent_slot {i : Nat} {t : Names} (short : t.length ≤ 2) :
    ∃ v ∈ band i,v ∉ t := by
  by_contra! all
  have few : t.toFinset.card ≤ 2 := (List.toFinset_card_le t).trans short
  have covers : (band i).toFinset ⊆ t.toFinset := fun v hv =>
    List.mem_toFinset.mpr (all v (List.mem_toFinset.mp hv))
  have many := Finset.card_le_card covers
  rw [List.toFinset_card_of_nodup (band_nodup i)] at many
  change 3 ≤ t.toFinset.card at many
  omega

private theorem one_hot {i v : Nat} (hv : v ∈ band i) : MixedHolds (odd i) (fun w => w == v) := by
  have ne (j k : Nat) (h : j ≠ k) : slot i j ≠ slot i k := by
    intro q
    apply h
    dsimp [slot] at q
    omega
  have n01 := ne 0 1 (by decide)
  have n02 := ne 0 2 (by decide)
  have n12 := ne 1 2 (by decide)
  simp only [band,List.mem_cons,List.not_mem_nil,or_false] at hv
  apply (odd_exact ..).mpr
  rcases hv with rfl | rfl | rfl <;> simp [n01,n02,n12,Ne.symm]

theorem binary_zero_model (f : CNF Nat) : (binary (encode f)).eval (fun _ => false) = true := by
  apply (SharedBinary.frame_eval ..).mpr
  intro b hb
  obtain ⟨⟨r,i⟩,_,hit⟩ := List.mem_flatMap.mp hb
  rcases packet_cases.mp hit with rfl | ⟨j,_,rfl⟩
  · apply (SharedBinary.envelope_exact (odd_shape i) ..).mpr
    intro t _ short
    obtain ⟨v,used,absent⟩ := absent_slot (i := i) short
    refine ⟨fun w => w == v,one_hot used,fun w hw => ?_⟩
    have ne : w ≠ v := fun eq => absent (eq ▸ hw)
    simp [ne]
  · exact SharedBinary.envelope_contains_trace (link_shape ..)
      ⟨fun _ => false,(link_exact ..).mpr (by simp),fun _ _ => rfl⟩

theorem binary_always_live (f : CNF Nat) : (binary (encode f)).Satisfiable := ⟨_,binary_zero_model f⟩

def changeAt (w : Assignment) (v : Nat) (bit : Bool) : Assignment :=
  fun j => if j = v then bit else w j

private theorem changeAt_twist (a : Assignment) (u v : Nat) (k l : Bool) (distinct : u ≠ v) :
    twist (changeAt a u k) (changeAt a v l) (changeAt (changeAt a u k) v l) = a := by
  funext j
  by_cases hu : j = u
  · subst j
    cases k <;> cases h : a u <;> simp [twist,changeAt,distinct,h,Bool.add_eq_xor]
  · by_cases hv : j = v
    · subst j
      cases l <;> cases h : a v <;> simp [twist,changeAt,hu,h,Bool.add_eq_xor]
    · cases h : a j <;> simp [twist,changeAt,hu,hv,h,Bool.add_eq_xor]

theorem link_affine_unrestricted {u : Nat} {l : Literal Nat} (distinct : u ≠ (visible l).1)
    {s : Names} (scope : s.Nodup) (a : Assignment) : (SharedAffine.hull 1 (link u l,s)).Holds a := by
  let v := (visible l).1
  let k := l.2
  have left (w : Assignment) : MixedHolds (link u l) (changeAt w u false) := by
    apply (link_exact ..).mpr
    simp [changeAt]
  have right (w : Assignment) : MixedHolds (link u l) (changeAt w v k) := by
    apply (link_exact ..).mpr
    intro _
    change (changeAt w v k v == k) = true
    simp [changeAt]
  have covers := (SharedAffine.hull_exact (p := (link u l,s)) (link_shape u l) scope).1
  have has (w : Assignment) (good : MixedHolds (link u l) w) :
      (SharedAffine.hull 1 (link u l,s)).Holds w := covers w ⟨w,good,fun _ _ => rfl⟩
  rw [← changeAt_twist a u v false k distinct]
  exact twist_holds (has _ (left a)) (has _ (right a)) (has _ (right (changeAt a u false)))

def firstSlots (v : Nat) : Bool := v % 6 == 1

theorem affine_always_live (f : CNF Nat) : XORSAT.Satisfiable (affine (encode f)) := by
  refine ⟨firstSlots,(SharedAffine.frame_exact ..).mpr ?_⟩
  intro b hb
  obtain ⟨⟨r,i⟩,_,hit⟩ := List.mem_flatMap.mp hb
  rcases packet_cases.mp hit with rfl | ⟨j,_,rfl⟩
  · have rem (j : Nat) (small : j < 3) : slot i j % 6 = 2*j+1 := by dsimp [slot]; omega
    have a0 : firstSlots (slot i 0) = true := by simp [firstSlots,rem 0 (by decide)]
    have a1 : firstSlots (slot i 1) = false := by simp [firstSlots,rem 1 (by decide)]
    have a2 : firstSlots (slot i 2) = false := by simp [firstSlots,rem 2 (by decide)]
    exact (SharedAffine.hull_exact (p := (odd i,shared (encode f))) (odd_shape i)
      (SharedAffine.shared_nodup ..)).1 _
      ⟨_,(odd_exact ..).mpr (by simp [a0,a1,a2]),fun _ _ => rfl⟩
  · exact link_affine_unrestricted (slot_ne_master i j (r.getD j (0,false)).1) (SharedAffine.shared_nodup ..) _

theorem encode_frames_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    (∃ a,(binary (encode f)).eval a = true ∧ (affine (encode f)).Holds a) ↔ f.Satisfiable :=
  (frames_exact (encode_shape f) (encode_local_exact f)).trans (encode_exact width)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness
