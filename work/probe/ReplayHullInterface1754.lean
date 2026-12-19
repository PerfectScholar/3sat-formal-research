import ModThreeResidueHullInterfaceProduct

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Interface.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 9000000
set_option maxRecDepth 22000

def localLift : CNF Nat := positivePacket 2
def x : Nat := boundaryName 2 0
def y : Nat := boundaryName 2 1
def z : Nat := boundaryName 2 2

def outsideOne : CNF Nat := productPacket x 128 129
def outsideTwo : CNF Nat := productPacket x y 129

private theorem terminal_bounds : x < 128 ∧ y < 128 := by decide +kernel

private theorem local_scope (i : Nat) (hi : i ∈ localLift.vars) : i < 128 := by
  have all := Glue.live_bound 2
  simpa using List.all_eq_true.mp all i hi

theorem shared_ports :
    (∀ i,i ∈ localLift.vars ∧ i ∈ outsideOne.vars ↔ i = x) ∧
    (∀ i,i ∈ localLift.vars ∧ i ∈ outsideTwo.vars ↔ i = x ∨ i = y) := by
  have namesLive : x ∈ localLift.vars ∧ y ∈ localLift.vars := by decide +kernel
  constructor
  · intro i
    constructor
    · rintro ⟨localUse,outsideUse⟩
      rcases product_packet_vars outsideUse with hx | fresh | high
      · exact hx
      · have bound := local_scope i localUse
        omega
      · have bound := local_scope i localUse
        omega
    · rintro rfl
      exact ⟨namesLive.1,(product_packet_inputs_live x 128 129).1⟩
  · intro i
    constructor
    · rintro ⟨localUse,outsideUse⟩
      rcases product_packet_vars outsideUse with hx | hy | high
      · exact Or.inl hx
      · exact Or.inr hy
      · have bound := local_scope i localUse
        exact False.elim (by omega)
    · rintro (rfl | rfl)
      · exact ⟨namesLive.1,(product_packet_inputs_live x y 129).1⟩
      · exact ⟨namesLive.2,(product_packet_inputs_live x y 129).2⟩

theorem phase_two_nonzero_mixed_read :
    residual ((circuits 2).getD 0 []) (fun p => p.1 && p.2.1) = 1 := by
  decide +kernel

theorem product_exteriors_are_positive :
    outsideOne.IsExactThreeDistinct ∧ OneSAT.positiveCheck outsideOne = true ∧
      outsideTwo.IsExactThreeDistinct ∧ OneSAT.positiveCheck outsideTwo = true := by
  decide +kernel

theorem both_preserve_local_models (a : Nat → Bool) (model : localLift.evalOne a = true) :
    (∃ b : Nat → Bool,(localLift ++ outsideOne).evalOne b = true ∧ ∀ i ∈ localLift.vars,b i = a i) ∧
    (∃ b : Nat → Bool,(localLift ++ outsideTwo).evalOne b = true ∧ ∀ i ∈ localLift.vars,b i = a i) := by
  have bound (i : Nat) (hi : i ∈ localLift.vars) : i < 129 := Nat.lt_trans (local_scope i hi) (by decide)
  exact ⟨product_packet_preserves localLift (Nat.lt_trans terminal_bounds.1 (by decide))
      (by decide) (Nat.ne_of_lt terminal_bounds.1) bound model,
    product_packet_preserves localLift (Nat.lt_trans terminal_bounds.1 (by decide))
      (Nat.lt_trans terminal_bounds.2 (by decide)) (Glue.name_ne 2).1 bound model⟩

theorem one_port_witness :
    ∃ d : Nat → F,Homogeneous (localLift ++ outsideOne) d ∧
      (∀ i ∉ localLift.vars,d i = 0) ∧ (∀ i ∈ outsideOne.vars,d i = 0) ∧
      d x = 0 ∧ d y = 0 ∧ d z = 0 ∧ ∃ i ∈ localLift.vars,d i ≠ 0 := by
  apply one_port_preserves_private_direction (positive_packet_shape 2).1 (positive_packet_shape 2).2
    (positive_packet_exact 2)
  · intro i hi used
    exact (shared_ports.1 i).mp ⟨hi,used⟩
  · intro b
    obtain ⟨a,model,reads,_⟩ := product_packet_witness
      (u := x) (v := 128) (start := 129) (Nat.lt_trans terminal_bounds.1 (by decide))
      (by decide) (Nat.ne_of_lt terminal_bounds.1) b false
    exact ⟨a,model,reads⟩

private theorem local_unique : UniqueOnBoundary localLift x y z := by
  intro a b ma mb hx hy hz
  apply positive_packet_boolean_unique 2 a b ma mb
  intro j
  fin_cases j <;> assumption

theorem two_port_no_private_direction (d : Nat → F)
    (h : Homogeneous (localLift ++ outsideTwo) d)
    (quiet : ∀ i ∈ outsideTwo.vars,d i = 0)
    (dx : d x = 0) (dy : d y = 0) (dz : d z = 0) :
    ∀ i ∈ localLift.vars,d i = 0 :=
  two_port_product_determines_local (positive_packet_exact 2) local_unique
    (product_packet_reads x y 129) h dx dy dz (quiet _ (product_packet_output_live x y 129))

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Interface.Replay
