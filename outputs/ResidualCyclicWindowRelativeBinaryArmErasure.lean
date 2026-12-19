import ResidualCyclicWindowRelativeBinaryArmImage
import ResidualAffinePhaseMaskSignedCoverNative
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope

namespace Implication
export CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (implies implies_exact implies_poly)
end Implication

set_option maxRecDepth 12500
set_option maxHeartbeats 1900000

def targetNames (k : Nat) : List Nat := (List.range k).map (k+·)

theorem targetNames_exact (k v : Nat) : v ∈ targetNames k ↔ k ≤ v ∧ v < 2*k := by
  unfold targetNames
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨v-k,by omega,by omega⟩

def targetRows (k : Nat) : XORSAT.System :=
  (targetNames k).map fun v => ⟨[v],true⟩

theorem targetRows_exact (k : Nat) (a : Nat → Bool) :
    (targetRows k).Holds a ↔ ∀ v ∈ targetNames k,a v = true := by
  simp [targetRows,AffineSystem.Holds,AffineEquation.Holds]

def saturation (k : Nat) (g : XORSAT.System) : Bool :=
  let hidden := targetNames k
  Implication.implies (AffineRows.project g hidden,AffineRows.project (g ++ targetRows k) hidden)

/-- The test exactly checks whether imposing all target values retains every outside affine reading. -/
theorem saturation_exact (k : Nat) (g : XORSAT.System) :
    saturation k g = true ↔
      ∀ a,g.Holds a → ∃ b,Cofactor.AgreesOutside (targetNames k) b a ∧
        g.Holds b ∧ (targetRows k).Holds b := by
  unfold saturation
  rw [Implication.implies_exact]
  constructor
  · intro yes a model
    have old := (AffineRows.project_exact g (targetNames k) a).mpr ⟨a,fun _ _ => rfl,model⟩
    obtain ⟨b,agree,holds⟩ := (AffineRows.project_exact (g ++ targetRows k) (targetNames k) a).mp (yes a old)
    exact ⟨b,agree,(holds_append ..).mp holds⟩
  · intro yes a has
    obtain ⟨b,ba,hb⟩ := (AffineRows.project_exact g (targetNames k) a).mp has
    obtain ⟨c,cb,hc⟩ := yes b hb
    exact (AffineRows.project_exact (g ++ targetRows k) (targetNames k) a).mpr
      ⟨c,fun v hv => (cb v hv).trans (ba v hv),(holds_append ..).mpr hc⟩

theorem allTargets_arms {k : Nat} {a : Nat → Bool} (pins : (targetRows k).Holds a) :
    (board k).eval a = true := by
  apply (board_exact k a).mpr
  intro i hi _
  exact (targetRows_exact k a).mp pins (k+i) ((targetNames_exact ..).mpr (by omega))

/-- Erasure lifts each accepting outside read, including through arbitrary untouched ordinary constraints. -/
theorem erase_lift {k : Nat} {g : XORSAT.System} (yes : saturation k g = true) {f : CNF Nat}
    (outside : ∀ v ∈ f.vars, v ∉ targetNames k) (a : Nat → Bool) :
    (AffineRows.project g (targetNames k)).Holds a ∧ f.eval a = true ↔
      ∃ b,Cofactor.AgreesOutside (targetNames k) b a ∧ g.Holds b ∧ (board k ++ f).eval b = true := by
  have preserves (b : Nat → Bool) (agrees : Cofactor.AgreesOutside (targetNames k) b a) :
      f.eval b = f.eval a := CNF.eval_congr (fun v hv => agrees v (outside v hv))
  constructor
  · rintro ⟨projected,ordinary⟩
    obtain ⟨x,xa,rows⟩ := (AffineRows.project_exact g (targetNames k) a).mp projected
    obtain ⟨b,bx,aff,pins⟩ := (saturation_exact k g).mp yes x rows
    have agrees : Cofactor.AgreesOutside (targetNames k) b a :=
      fun v hv => (bx v hv).trans (xa v hv)
    refine ⟨b,agrees,aff,?_⟩
    simp [CNF.eval_append,allTargets_arms pins,preserves b agrees,ordinary]
  · rintro ⟨b,agrees,rows,ordinary⟩
    have rhs := (Bool.and_eq_true_iff.mp (show ((board k).eval b && f.eval b) = true by simpa only [CNF.eval_append] using ordinary)).2
    have support := preserves b agrees
    exact ⟨(AffineRows.project_exact g (targetNames k) a).mpr ⟨b,agrees,rows⟩,support ▸ rhs⟩

theorem erase_sat {k : Nat} {g : XORSAT.System} (yes : saturation k g = true) {f : CNF Nat}
    (outside : ∀ v ∈ f.vars, v ∉ targetNames k) :
    Satisfiable (g,board k ++ f) ↔ Satisfiable (g,f) := by
  constructor
  · rintro ⟨a,rows,full⟩
    exact ⟨a,rows,(Bool.and_eq_true_iff.mp
      (show ((board k).eval a && f.eval a) = true by simpa only [CNF.eval_append] using full)).2⟩
  · rintro ⟨a,rows,plain⟩
    have projected := (AffineRows.project_exact g (targetNames k) a).mpr ⟨a,fun _ _ => rfl,rows⟩
    obtain ⟨b,_,rows',full⟩ := (erase_lift yes outside a).mp ⟨projected,plain⟩
    exact ⟨b,rows',full⟩

def attempt (s : State) : Option Bool :=
  let k := s.2.length
  if s.2 = board k then
    if saturation k s.1 then some (XORSAT.solve s.1) else none
  else none

theorem attempt_exact {s : State} {b : Bool} (out : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  let k := s.2.length
  dsimp only [attempt] at out
  split at out
  · rename_i shape
    split at out
    · rename_i yes
      change s.2 = board k at shape
      have same : Satisfiable s ↔ Satisfiable (s.1,board k ++ []) := by
        obtain ⟨g,f⟩ := s
        dsimp only at shape ⊢
        rw [shape,List.append_nil]
      have aff : XORSAT.Satisfiable s.1 ↔ Satisfiable (s.1, ([] : CNF Nat)) := by
        simp [XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
      have emptyOutside : ∀ v ∈ CNF.vars ([] : CNF Nat), v ∉ targetNames k := by
        intro v hv
        obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp hv
        exact (List.not_mem_nil hr).elim
      have erase := erase_sat yes (f := ([] : CNF Nat)) emptyOutside
      rw [← Option.some.inj out,XORSAT.solve_eq_true_iff]
      exact aff.trans (erase.symm.trans same.symm)
    · contradiction
  · contradiction

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt s).orElse (fun _ => SharedMask.solveMixed cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => SharedMask.solveMixed_exact) out

#print axioms saturation_exact
#print axioms erase_lift
#print axioms erase_sat
#print axioms attempt_exact
#print axioms solveMixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage
