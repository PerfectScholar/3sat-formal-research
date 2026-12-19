import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmMonotoneHeadNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxyModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem zero_weight_block_cross (rs : Ramps) (zs core : Charges) (radius : baseRadius zs=0)
    (s : Nat→Int) : betweenCost rs zs core s=0 := by
  unfold betweenCost
  have each (d : Nat×Int) (mem : d∈zs) : patchCrossCost rs d core s=0 := by
    have w := row_weight_bound zs mem
    have eq : d.2=0 := by omega
    have same (e : Nat×Int) : patchPairValue rs d.2 e.2=0 := by
      simp [eq,patchPairValue,signedProfile,profile_zero]
    unfold patchCrossCost
    have mapped : (core.map fun e=>patchPairValue rs d.2 e.2*s d.1*s e.1)=core.map (fun _=>0) := by
      apply List.map_congr_left
      intro e _
      simp [same e]
    rw [mapped]
    simp
  have mapped : (zs.map fun d=>patchCrossCost rs d core s)=zs.map (fun _=>0) := by
    apply List.map_congr_left
    intro d mem
    exact each d mem
  rw [mapped]
  simp

theorem zero_radius_block_removable {rs : Ramps} {zs core : Charges}
    (radius : baseRadius zs=0) :
    SampleFits rs (zs++core)↔SampleFits rs core := by
  have zero : signedProfile rs (baseRadius zs:Int)=0 := by
    simp [radius,signedProfile,profile_zero]
  have expansion (s : Nat→Int) : energy (sampledPatch rs (zs++core)) s=energy (sampledPatch rs core) s := by
    rw [sampled_patch_append,zero_patch_energy rs zs zero s,zero_weight_block_cross rs zs core radius s]
    simp
  have field (s : Nat→Int) (valid : Ternary s) : fieldRows (zs++core) s=fieldRows core s := by
    have bound := field_radius zs s valid
    have eq : fieldRows zs s=0 := by omega
    rw [field_rows_append,eq,zero_add]
  constructor
  · intro fit s valid
    simpa [expansion s,field s valid] using fit s valid
  · intro fit s valid
    simpa [expansion s,field s valid] using fit s valid

theorem monotone_head_zero_pass {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (zero : signedProfile rs d.2=0) :
    monotoneHeadCheck rs d bs=some true↔HeadFits rs d bs := by
  obtain ⟨o,hit⟩ := monotone_head_zero_complete (bs:=bs) zero
  have ex := monotone_head_check_exact unique hit
  rw [hit]
  cases o <;> simp_all

def zeroCoreGate (rs : Ramps) (bs : Charges) : Bool :=
  let radius := baseRadius (zeroBlock rs bs)
  if radius=0 then true
  else if signedProfile rs (radius:Int)=0 then
    monotoneHeadCheck rs (proxyLabel bs,(radius:Int)) (coreBlock rs bs)==some true
  else false

theorem core_block_labels_nodup {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    ((coreBlock rs bs).map Prod.fst).Nodup := by
  have pair := zero_core_unique (rs:=rs) unique
  rw [List.map_append,List.nodup_append] at pair
  exact pair.2.1

theorem zero_core_gate_exact {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) :
    SampleFits rs bs↔zeroCoreGate rs bs=true ∧ SampleFits rs (coreBlock rs bs) := by
  let zs := zeroBlock rs bs
  let core := coreBlock rs bs
  let radius := baseRadius zs
  have perm := sample_fit_perm (rs:=rs) (zero_core_perm rs bs)
  have part := zero_core_unique (rs:=rs) unique
  have coreUnique := core_block_labels_nodup (rs:=rs) unique
  have samples : ∀ d∈zs,signedProfile rs d.2=0 := by
    intro d mem
    exact beq_iff_eq.mp (List.mem_filter.mp mem).2
  have fresh : proxyLabel bs∉core.map Prod.fst := by
    intro h
    obtain ⟨d,hd,e⟩ := List.mem_map.mp h
    exact proxy_label_fresh bs (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,e⟩)
  by_cases empty : radius=0
  · rw [perm,zero_radius_block_removable empty]
    simp [zeroCoreGate,zs,radius,empty]
  · have pos : 0<baseRadius zs := Nat.pos_of_ne_zero empty
    rw [perm,zero_proxy_exact part samples pos fresh,sample_head_fit fresh]
    by_cases zero : signedProfile rs (radius:Int)=0
    · have hit := monotone_head_zero_pass (rs:=rs) (d:=(proxyLabel bs,(radius:Int))) (bs:=core) coreUnique zero
      change signedProfile rs (radius:Int)=0 ∧ SampleFits rs core ∧ HeadFits rs (proxyLabel bs,(radius:Int)) core ↔ _
      simp [zeroCoreGate,zs,core,radius,empty,zero,beq_iff_eq,hit,and_comm]
    · change signedProfile rs (radius:Int)=0 ∧ SampleFits rs core ∧ HeadFits rs (proxyLabel bs,(radius:Int)) core ↔ _
      simp [zeroCoreGate,zs,core,radius,empty,zero]

theorem core_block_nonzero (rs : Ramps) (bs : Charges) :
    ∀ d∈coreBlock rs bs,signedProfile rs d.2≠0 := by
  intro d mem
  simpa [coreBlock] using (List.mem_filter.mp mem).2

-- A block that is individually zero but crosses a positive threshold cannot be exact.
theorem zero_core_gate_controls :
    zeroCoreGate [(10,1)] [(0,2),(1,3)] = true ∧
    zeroCoreGate [(4,1)] [(0,2),(1,3)] = false ∧
    zeroCoreGate [(10,1)] [(0,2),(1,20)] = true := by decide

#print axioms zero_radius_block_removable
#print axioms monotone_head_zero_pass
#print axioms zero_core_gate_exact
#print axioms core_block_nonzero
#print axioms zero_core_gate_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
