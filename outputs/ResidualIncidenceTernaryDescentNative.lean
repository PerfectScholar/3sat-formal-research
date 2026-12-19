import ResidualIncidenceTernaryDescent
import ResidualIncidenceSignedCenterNormalize

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.WidthDescent

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev P := encPair F N
private abbrev O := encOption F

private theorem wide_rows_poly : ComputableInPolyTime wideRows F F := by
  let source := snd F R
  let count := (length_list L).comp source
  exact filterWithInput (test := fun (_ : CNF Nat) r => decide (2 < r.length)) id' (unary_lt' (const 2) count)

private theorem wide_count_poly : ComputableInPolyTime wideCount F Y :=
  (length_list R).comp wide_rows_poly

private theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => project p.1 p.2) P F :=
  (AutarkyProfile.dedup_poly R).comp CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.candidate_poly

attribute [local irreducible] project wideCount in
theorem offer_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => offer p.1 p.2) P O := by
  let src := fst F N
  let pivot := snd F N
  let names := (map (fst N B)).comp (flatten L)
  let eligible := bool_and' (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_poly.comp src) (contains (names.comp src) pivot)
  let stage := encPair P F
  let original := (fst P F).fst'
  let g := snd P F
  let sharper := unary_lt' (wide_count_poly.comp g) (wide_count_poly.comp original)
  let usable := bool_and' (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_poly.comp g) sharper
  let decide := usable.ite ((optionSome F).comp g) (const none)
  exact eligible.ite (decide.comp (id'.prod project_poly)) (const none)

attribute [local irreducible] offer in
private theorem next_poly : ComputableInPolyTime next F O :=
  findSome_poly CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.pivots_poly offer_poly

private theorem step_poly : ComputableInPolyTime step F F :=
  optionGetDWithInput next_poly id'

private theorem literal_bits {root state : CNF Nat} (scope : state.vars ⊆ root.vars)
    {r : Clause Nat} (hr : r ∈ state) {l : Literal Nat} (hl : l ∈ r) :
    (L l).length ≤ (F root).length := by
  have name : l.1 ∈ state.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩
  obtain ⟨old,used,sign,entry⟩ := CNF.mem_vars.mp (scope name)
  have elem : (L (l.1,sign)).length ≤ (R old).length :=
    SizedListEncoding.length_elem_le (encA := L) (encL := R) old _ entry
  have row : (R old).length ≤ (F root).length :=
    SizedListEncoding.length_elem_le (encA := R) (encL := encList R) root old used
  have same : (L l).length = (L (l.1,sign)).length := by
    change (encPair N B l).length = (encPair N B (l.1,sign)).length
    simp [encBool_apply]
  exact same.trans_le (elem.trans row)

def stateBits (f : CNF Nat) : Nat :=
  let n := (encCNF f).length
  let alphabet := 2*n+1
  n + (alphabet*alphabet*alphabet) * (2*(3*alphabet)+1)

private theorem state_bound_poly : PolyBounded (fun f : CNF Nat => (F f).length) stateBits := by
  let size (f : CNF Nat) := (F f).length
  have n : PolyBounded size size := .self
  have base : PolyBounded size (fun f => 2*size f+1) := ((PolyBounded.const 2).mul n).add (.const 1)
  have cells := (base.mul base).mul base
  have row := ((PolyBounded.const 2).mul ((PolyBounded.const 3).mul base)).add (.const 1)
  exact n.add (cells.mul row)

private def stateInvariant (root : CNF Nat) (_ : Nat) (state : CNF Nat) : Prop :=
  state.vars ⊆ root.vars ∧ (state = root ∨ (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow state = true ∧ state.Nodup))

private theorem invariant_step {root state : CNF Nat} {k : Nat} (prior : stateInvariant root k state) :
    stateInvariant root (k+1) (step state) := by
  obtain ⟨_,names,shape⟩ := step_spec state
  refine ⟨fun _ h => prior.1 (names h),?_⟩
  rcases shape with same | ⟨thin,unique,_⟩
  · rw [same]; exact prior.2
  · exact Or.inr ⟨thin,unique⟩

theorem state_bound {root state : CNF Nat} {k : Nat} (fits : stateInvariant root k state) :
    (F state).length ≤ stateBits root := by
  rcases fits.2 with rfl | ⟨thin,unique⟩
  · exact Nat.le_add_right _ _
  · have nvars := SAT.length_vars_le root
    change root.vars.length ≤ (F root).length at nvars
    have size : state.length ≤ (2*(F root).length+1)^3 :=
      (distinct_row_bound fits.1 thin unique).trans (by gcongr)
    have rowBound (r : Clause Nat) (used : r ∈ state) : (R r).length ≤ 3*(2*(F root).length+1) := by
      have bits := length_encList_le L r (fun l h => literal_bits fits.1 used h)
      exact bits.trans (Nat.mul_le_mul_right _ ((CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_exact _).mp thin _ used))
    have count := length_encList_le R state rowBound
    let n := (F root).length
    let rowCost := 2*(3*(2*n+1))+1
    have paid : state.length*rowCost ≤ n + (2*n+1)^3*rowCost :=
      (Nat.mul_le_mul_right _ size).trans (Nat.le_add_left _ _)
    have bound : (F state).length ≤ n + (2*n+1)^3*rowCost := count.trans paid
    change (F state).length ≤ n + ((2*n+1)*(2*n+1)*(2*n+1))*rowCost
    rw [show (2*n+1)^3 = (2*n+1)*(2*n+1)*(2*n+1) by ring] at bound
    exact bound

theorem close_poly : ComputableInPolyTime close F F :=
  (iterate_spec wide_count_poly id' step_poly stateInvariant
    (fun _ => ⟨fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ h => invariant_step h)
    state_bound_poly (fun _ _ _ _ h => state_bound h)).1

def solve (f : CNF Nat) : Option Bool :=
  match solveNormalized f with
  | some b => some b
  | none => solveNormalized (close f)

theorem retains_initial_decision {f : CNF Nat} {b : Bool} (hit : solveNormalized f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold solve at hit
  split at hit
  next v prior => exact normalized_answers_exact (prior.trans hit)
  next => exact (normalized_answers_exact hit).trans (close_exact f)

theorem solve_poly : ComputableInPolyTime solve F (encOption B) := by
  let fallback := solve_normalized_poly.comp close_poly
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    solve_normalized_poly fallback ((optionSome B).comp (snd F B))
  apply run.of_enc_eq
  intro f
  unfold solve
  cases solveNormalized f <;> rfl

#print axioms offer_poly
#print axioms state_bound
#print axioms close_poly
#print axioms retains_initial_decision
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.WidthDescent
