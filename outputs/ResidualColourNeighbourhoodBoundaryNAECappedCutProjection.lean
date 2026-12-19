import ResidualColourNeighbourhoodBoundaryNAECappedCutPadding

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL Cslib.Complexity
open FiveBoundary (Names)

set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

def ExtendsBoundary (f : Formula) (ports : Names) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ x ∈ ports, b x = a x) ∧ f.evalNAE b = true

/-- Boundary bits on reserved worker names can be prescribed independently of the source. -/
theorem pad_projects_all_or_none {pins cap : Nat} (f : Formula) {ports : Names}
    (reserved : ports ⊆ reserves pins cap) (outside : Nat → Bool) :
    ExtendsBoundary (pad pins cap f) ports outside ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨b,_,good⟩
    exact (pad_sat pins cap f).mp ⟨b,good⟩
  · rintro ⟨a,model⟩
    let b (v : Nat) := if v ∈ ports then outside v else extend pins cap a v
    have offHub (v : Nat) (bound : v < hubCount pins) : v ∉ ports := by
      intro inside
      have floor := (mem_reserves.mp (reserved inside)).1
      omega
    have offSource (v : Nat) : rename pins cap v ∉ ports := by
      intro inside
      have top := (mem_reserves.mp (reserved inside)).2
      unfold rename at top
      omega
    have old : b ∘ rename pins cap = a := by
      funext x
      exact (ite_eq_right (offSource x)).trans (extend_renamed pins cap a x)
    refine ⟨b,fun _ used => by simp [b,used],(FourBoundary.Affine.Joint.Mixed.nae_append ..).mpr ⟨?_,?_⟩⟩
    · simpa [shifted,old] using model
    · apply (models_iff ..).mpr
      intro r used
      obtain ⟨x,_,found⟩ := List.mem_flatMap.mp used
      obtain ⟨i,listed,rfl⟩ := List.mem_map.mp found
      have pair := List.mem_range.mp listed
      have hub₀ : 2*i < hubCount pins := by unfold hubCount; omega
      have hub₁ : 2*i+1 < hubCount pins := by unfold hubCount; omega
      have odd : (2*i+1)%2 = 1 := by omega
      have read₀ : b (2*i) = false := by simp [b,extend,offHub _ hub₀,hub₀]
      have read₁ : b (2*i+1) = true := by simp [b,extend,offHub _ hub₁,hub₁,odd]
      simp [spoke,Mix,Clause.eval_cons,Literal.eval,read₀,read₁]

def fixedPorts : Names := [6,7,8,9,10]

theorem fixedPorts_reserved : fixedPorts ⊆ reserves 5 8 := by
  intro x used
  simp only [fixedPorts,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The exact projection at the fixed five-terminal cut is either the full cube or empty. -/
theorem fixed_ports_cube (f : Formula) (outside : Nat → Bool) :
    ExtendsBoundary (pad 5 8 f) fixedPorts outside ↔ f.NAESatisfiable :=
  pad_projects_all_or_none f fixedPorts_reserved outside

theorem all_spokes_incident {f : Formula} {r : Row} (used : r ∈ padding 5 8 f) :
    ∃ h < hubCount 5,(h,true) ∈ r := by
  obtain ⟨x,_,row⟩ := List.mem_flatMap.mp used
  obtain ⟨i,listed,rfl⟩ := List.mem_map.mp row
  have bound := List.mem_range.mp listed
  exact ⟨2*i,by unfold hubCount; omega,by simp [spoke]⟩

theorem fixed_cut_sees_every_row {f : Formula} (shape : f.IsExactThreeDistinct)
    {r : Row} (used : r ∈ pad 5 8 f) : ∃ l ∈ r, l.1 ∉ fixedPorts := by
  rcases List.mem_append.mp used with source | spokeRow
  · obtain ⟨row,listed,rfl⟩ := List.mem_map.mp source
    have len : row.length = 3 := (shape row listed).1
    obtain ⟨l,here⟩ := List.exists_mem_of_ne_nil row (by intro empty; simp [empty] at len)
    refine ⟨Prod.map (rename 5 8) id l,List.mem_map_of_mem here,fun onCut => ?_⟩
    have cap := (mem_reserves.mp (fixedPorts_reserved onCut)).2
    change rename 5 8 l.1 < offset 5 8 at cap
    unfold rename at cap
    omega
  · obtain ⟨h,low,hit⟩ := all_spokes_incident spokeRow
    exact ⟨(h,true),hit,fun onCut => (Nat.not_le_of_lt low) ((mem_reserves.mp (fixedPorts_reserved onCut)).1)⟩

#print axioms pad_projects_all_or_none
#print axioms fixed_ports_cube
#print axioms fixed_cut_sees_every_row

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
