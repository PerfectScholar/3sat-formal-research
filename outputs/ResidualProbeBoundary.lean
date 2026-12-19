import ResidualProbeTransport
import ResidualProbeNative
import SupportBlindNative
import CanonicalResidualBoundary

/-! The earlier contradictory boundary survives normalization as a short refutation. -/
namespace CanonicalResidual.Probe

open Cslib.Logic.PL
open AutarkyProfile.UniqueBlocks

def cube : CNF Nat :=
  [[(0,false),(1,false),(2,false)],[(0,false),(1,false),(2,true)],
    [(0,false),(1,true),(2,false)],[(0,false),(1,true),(2,true)],
    [(0,true),(1,false),(2,false)],[(0,true),(1,false),(2,true)],
    [(0,true),(1,true),(2,false)],[(0,true),(1,true),(2,true)]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem normalized_cube_trace : Trace 4 (SupportBlindReduction.native cube) := by
  apply Trace.split 6
  all_goals apply Trace.split 7
  all_goals apply Trace.split 9
  all_goals apply Trace.split 11
  all_goals exact scan_trace 0 _ (by decide)

def boundarySuffix (before : CNF Nat) (offset : Nat) : CNF Nat :=
  before ++ cube.relabel (fun v => v+offset)

theorem boundarySuffix_width {before : CNF Nat} (wide : ∀ r ∈ before, r.length ≤ 3) (offset : Nat) :
    ∀ r ∈ boundarySuffix before offset, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact wide r old
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp new
    rw [Clause.length_relabel]
    simpa [cube] using (show q.length ≤ 3 by
      simp only [cube,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem reduced_boundary_trace {before : CNF Nat} (wide : ∀ r ∈ before, r.length ≤ 3)
    (offset : Nat) : Trace 4 (BinaryLookahead.reduce (boundarySuffix before offset)) := by
  let mapped := SupportBlindReduction.shiftLabels offset before.length
  have inNative := (normalized_cube_trace.relabel mapped
    (SupportBlindReduction.shiftLabels_injective offset before.length)).mono
    (SupportBlindReduction.native_suffix cube before offset)
  unfold BinaryLookahead.reduce
  rw [SupportBlindReduction.reduceThreeSAT_eq_native (boundarySuffix_width wide offset)]
  apply (inNative.relabel (fun v => v+6) (by intro v w same; exact Nat.add_right_cancel same)).mono
  intro r hr
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)

theorem Trace.decorate {k : Nat} {f : CNF Nat} (h : Trace k f) : Trace k (image f) := by
  have shifted : Trace k (FenceLinks.sourceRows 8 f) :=
    h.relabel _ (ScopePadding.renamed_injective _)
  have inside : FenceLinks.sourceRows 8 f ⊆ ScopePadding.autarkyPad 8 f := by
    rw [FenceLinks.sourceRows,← ScopePadding.autarkyPad_filter_source]
    exact List.filter_sublist.subset
  have mainTrace := (shifted.mono inside).change AutarkyProfile.parityMask
  have atBlock : Trace k (block f 0) := by
    rw [block_as_parity]
    simpa only [ite_true,AutarkyProfile.parityImage] using mainTrace
  exact (atBlock.relabel (tag 0) (tag_injective 0)).mono (fun _ hr => copy_mem (by simp [indices]) hr)

attribute [local irreducible] image

theorem boundary_recovered {before : CNF Nat} (wide : ∀ r ∈ before, r.length ≤ 3)
    (offset : Nat) (flip : Nat → Bool) :
    scan 4 (TwoLayerRecovery.step (PolarityChange.formula flip
      (image (BinaryLookahead.reduce (boundarySuffix before offset))))) = true :=
  trace_scan 4 _ (((reduced_boundary_trace wide offset).decorate.change flip).twoLayer)

theorem boundary_partial_rejects {before : CNF Nat} (wide : ∀ r ∈ before, r.length ≤ 3)
    (offset : Nat) (flip : Nat → Bool) :
    tryProbe (PolarityChange.formula flip
      (image (BinaryLookahead.reduce (boundarySuffix before offset)))) = some false := by
  rw [tryProbe,ite_eq_left (boundary_recovered wide offset flip)]

def priorFamily (n : Nat) : CNF Nat := boundarySuffix (Boundary.prefixCNF n) (3*n)

theorem priorFamily_key (n : Nat) : encode (priorFamily n) = Boundary.root n := by
  apply Boundary.encode_prefix_core
  intro r
  have members (q : Clause Nat) : q ∈ cube ↔
      ∃ s t u : Bool, q = [(0,s),(1,t),(2,u)] := by
    simp only [cube,List.mem_cons,List.not_mem_nil,or_false,Bool.exists_bool]
    constructor <;> aesop
  constructor
  · rintro ⟨q,appears,eq⟩
    obtain ⟨origin,atCube,rfl⟩ := List.mem_map.mp appears
    obtain ⟨s,t,u,rfl⟩ := (members origin).mp atCube
    exact ⟨s,t,u,by simpa [Clause.relabel,Nat.add_comm] using eq.symm⟩
  · rintro ⟨s,t,u,rfl⟩
    refine ⟨Clause.relabel (fun v => v+3*n) [(0,s),(1,t),(2,u)],
      List.mem_map_of_mem ((members _).mpr ⟨s,t,u,rfl⟩),?_⟩
    simp [Clause.relabel,Nat.add_comm]

theorem priorFamily_old_lower (n : Nat) :
    2^n ≤ (SharedResidualSearch.callTrace step
      (2^((vars (encode (priorFamily n))).card+1)) [] [encode (priorFamily n)]).length := by
  rw [priorFamily_key]
  exact Boundary.terminal_keys_lower n

theorem priorFamily_rejects (n : Nat) (flip : Nat → Bool) :
    tryProbe (PolarityChange.formula flip (image (BinaryLookahead.reduce (priorFamily n)))) = some false :=
  boundary_partial_rejects (Boundary.prefixCNF_width n) (3*n) flip

end CanonicalResidual.Probe

#print axioms CanonicalResidual.Probe.normalized_cube_trace
#print axioms CanonicalResidual.Probe.boundary_partial_rejects
#print axioms CanonicalResidual.Probe.priorFamily_old_lower
#print axioms CanonicalResidual.Probe.priorFamily_rejects
