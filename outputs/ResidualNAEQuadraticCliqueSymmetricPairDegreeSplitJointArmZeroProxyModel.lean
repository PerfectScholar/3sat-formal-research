import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxyExact
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def zeroBlock (rs : Ramps) (bs : Charges) : Charges :=
  bs.filter fun d => signedProfile rs d.2 == 0

def coreBlock (rs : Ramps) (bs : Charges) : Charges :=
  bs.filter fun d => signedProfile rs d.2 != 0

theorem zero_core_perm (rs : Ramps) (bs : Charges) :
    bs.Perm (zeroBlock rs bs++coreBlock rs bs) := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    by_cases h : signedProfile rs d.2=0
    · have eq : zeroBlock rs (d::bs)=d::zeroBlock rs bs := by simp [zeroBlock,h]
      have ne : coreBlock rs (d::bs)=coreBlock rs bs := by simp [coreBlock,h]
      rw [eq,ne,List.cons_append]
      exact ih.cons d
    · have eq : zeroBlock rs (d::bs)=zeroBlock rs bs := by simp [zeroBlock,h]
      have ne : coreBlock rs (d::bs)=d::coreBlock rs bs := by simp [coreBlock,h]
      rw [eq,ne]
      exact (ih.cons d).trans List.perm_middle.symm

def proxyLabel (bs : Charges) : Nat := (bs.map Prod.fst).sum+1

theorem proxy_label_fresh (bs : Charges) : proxyLabel bs ∉ bs.map Prod.fst := by
  intro h
  have bound := List.single_le_sum (fun _ _ => Nat.zero_le _) _ h
  unfold proxyLabel at bound
  omega

def compressedBoundary (rs : Ramps) (bs : Charges) : Charges :=
  let zs := zeroBlock rs bs
  if baseRadius zs=0 then bs else (proxyLabel bs,(baseRadius zs:Int))::coreBlock rs bs

def zeroProxyCheck (rs : Ramps) (cap : Nat) (bs : Charges) : Bool :=
  let zs := zeroBlock rs bs
  if baseRadius zs=0 then packedChainCheck rs cap bs
  else (signedProfile rs (baseRadius zs:Int)==0) && packedChainCheck rs cap (compressedBoundary rs bs)

theorem zero_core_unique {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    (((zeroBlock rs bs++coreBlock rs bs).map Prod.fst).Nodup) :=
  ((zero_core_perm rs bs).map Prod.fst).nodup_iff.mp unique

theorem compressed_labels_nodup {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    ((compressedBoundary rs bs).map Prod.fst).Nodup := by
  dsimp only [compressedBoundary]
  split
  · exact unique
  · have part := zero_core_unique (rs:=rs) unique
    rw [List.map_append,List.nodup_append] at part
    refine List.nodup_cons.mpr ⟨?_,part.2.1⟩
    intro h
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
    exact proxy_label_fresh bs (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,eq⟩)

theorem zero_proxy_check_sound {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (passed : zeroProxyCheck rs cap bs=true) :
    SampleFits rs bs := by
  let zs := zeroBlock rs bs
  let core := coreBlock rs bs
  by_cases empty : baseRadius zs=0
  · have p : packedChainCheck rs cap bs=true := by simpa [zeroProxyCheck,zs,empty] using passed
    exact packed_chain_sound unique p
  · have p : signedProfile rs (baseRadius zs:Int)=0 ∧ packedChainCheck rs cap (compressedBoundary rs bs)=true := by
      simpa [zeroProxyCheck,zs,empty,Bool.and_eq_true] using passed
    have fit := packed_chain_sound (compressed_labels_nodup unique) p.2
    change SampleFits rs (if baseRadius zs=0 then bs else (proxyLabel bs,(baseRadius zs:Int))::core) at fit
    rw [ite_eq_right empty] at fit
    have part := zero_core_unique (rs:=rs) unique
    have all : ∀ d ∈ zs, signedProfile rs d.2=0 := by
      intro d hd
      exact beq_iff_eq.mp (List.mem_filter.mp hd).2
    have fresh : proxyLabel bs ∉ core.map Prod.fst := by
      intro h
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
      exact proxy_label_fresh bs (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,eq⟩)
    have original := (zero_proxy_exact part all (Nat.pos_of_ne_zero empty) fresh).mpr ⟨p.1,fit⟩
    exact (sample_fit_perm (zero_core_perm rs bs)).mpr original

theorem zero_proxy_check_complete {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup)
    (bound : (fieldValues ((compressedBoundary rs bs).map Prod.snd)).length ≤ cap)
    (fit : SampleFits rs bs) : zeroProxyCheck rs cap bs=true := by
  let zs := zeroBlock rs bs
  let core := coreBlock rs bs
  by_cases empty : baseRadius zs=0
  · have eq : compressedBoundary rs bs=bs := by simp [compressedBoundary,zs,empty]
    rw [eq] at bound
    simpa [zeroProxyCheck,zs,empty] using packed_chain_complete unique bound fit
  · have part := zero_core_unique (rs:=rs) unique
    have all : ∀ d ∈ zs, signedProfile rs d.2=0 := by
      intro d hd
      exact beq_iff_eq.mp (List.mem_filter.mp hd).2
    have fresh : proxyLabel bs ∉ core.map Prod.fst := by
      intro h
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
      exact proxy_label_fresh bs (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,eq⟩)
    have tested := (zero_proxy_exact part all (Nat.pos_of_ne_zero empty) fresh).mp
      ((sample_fit_perm (zero_core_perm rs bs)).mp fit)
    have cf : SampleFits rs (compressedBoundary rs bs) := by
      simpa [compressedBoundary,zs,core,empty] using tested.2
    have passed := packed_chain_complete (compressed_labels_nodup unique) bound cf
    simp [zeroProxyCheck,zs,empty,tested.1,passed]

theorem zero_proxy_check_exact {rs : Ramps} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup)
    (bound : (fieldValues ((compressedBoundary rs bs).map Prod.snd)).length ≤ cap) :
    zeroProxyCheck rs cap bs=true ↔ SampleFits rs bs :=
  ⟨zero_proxy_check_sound unique,zero_proxy_check_complete unique bound⟩

def zeroJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  let rs := groupRamps m cs
  decide (2 ≤ cs.length) && zeroProxyCheck rs (generalCap rs bs) bs

def tryZeroJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if zeroJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem try_zero_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel} (hit : tryZeroJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : zeroJointCandidate m bs=true := by
    cases h : zeroJointCandidate m bs
    · change (if zeroJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if zeroJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have check : zeroProxyCheck (groupRamps m cs) (generalCap (groupRamps m cs) bs) bs=true := by
    simp only [zeroJointCandidate,Bool.and_eq_true] at passed
    exact passed.2
  rw [← e]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2))
    (zero_proxy_check_sound (primitive_base_labels_nodup m p.2) check) p.1.2

def findZeroRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u => zeroJointCandidate p.1 (primitiveBase p.1 u))

def autoZeroJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findZeroRoot p).bind fun u => tryZeroJoint (p,u)

theorem auto_zero_joint_exact {p out : ThresholdModel} (hit : autoZeroJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findZeroRoot p with
  | none => simp [autoZeroJoint,h] at hit
  | some u => exact try_zero_joint_exact (by simpa [autoZeroJoint,h] using hit : tryZeroJoint (p,u)=some out)

#print axioms compressed_labels_nodup
#print axioms zero_proxy_check_exact
#print axioms auto_zero_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

