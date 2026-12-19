import ResidualCyclicWindowAffineDirectedCapacityBranchSolver
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderNative
import ResidualAffinePhaseMaskSignedCoverNative

/-! Recover exact-one rows from their scoped affine consequences before compiling
the capacity instance. The recovery does not depend on the supplied row basis. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Equations)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def bank (ns : List Nat) : List (List Nat) :=
  Interface.candidates 1 ns ++ (Interface.candidates 2 ns ++ Interface.candidates 3 ns)

theorem bank_spec {ns vs : List Nat} :
    vs ∈ bank ns ↔ 1 ≤ vs.length ∧ vs.length ≤ 3 ∧ vs ⊆ ns ∧ vs.Pairwise (· < ·) := by
  simp only [bank,List.mem_append,Interface.candidates_spec]
  constructor
  · rintro (⟨len,sub,ord⟩ | ⟨len,sub,ord⟩ | ⟨len,sub,ord⟩) <;>
      exact ⟨by omega,by omega,sub,ord⟩
  · rintro ⟨nonempty,small,sub,ord⟩
    have opts : vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 3 := by omega
    exact opts.elim (fun eq => .inl ⟨eq,sub,ord⟩)
      (fun rest => .inr (rest.elim (fun eq => .inl ⟨eq,sub,ord⟩) (fun eq => .inr ⟨eq,sub,ord⟩)))

abbrev Cache := GuardImplicationTable.Oracle × Equations

def prepare (s : State) : Cache := (GuardImplicationTable.build s.2,s.1)

def admit (p : Cache) (vs : List Nat) : Bool :=
  let e : Eqn := ⟨vs,true⟩
  CapacityBranch.exclusive p.1 e && AffineWidthTwo.implies (p.2,e)

def recover (s : State) : Equations :=
  let p := prepare s
  ((bank s.2.distinctVars).filter (admit p)).map fun vs => ⟨vs,true⟩

def Eligible (f : CNF Nat) (e : Eqn) : Prop :=
  1 ≤ e.vars.length ∧ e.vars.length ≤ 3 ∧ e.vars ⊆ f.distinctVars ∧ e.vars.Pairwise (· < ·) ∧
    e.rhs = true ∧ CapacityBranch.exclusive (GuardImplicationTable.build f) e = true

theorem recover_mem {s : State} {e : Eqn} :
    e ∈ recover s ↔ Eligible s.2 e ∧ ∀ a,s.1.Holds a → e.Holds a := by
  constructor
  · intro used
    obtain ⟨vs,keptRow,rfl⟩ := List.mem_map.mp used
    obtain ⟨ins,kept⟩ := List.mem_filter.mp keptRow
    obtain ⟨nonempty,small,scope,ord⟩ := bank_spec.mp ins
    obtain ⟨mutex,law⟩ := Bool.and_eq_true_iff.mp kept
    exact ⟨⟨nonempty,small,scope,ord,rfl,mutex⟩,(AffineWidthTwo.implies_exact ..).mp law⟩
  · rcases e with ⟨vs,b⟩
    rintro ⟨⟨nonempty,small,scope,ord,rhs,mutex⟩,law⟩
    change b = true at rhs
    subst b
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨bank_spec.mpr ⟨nonempty,small,scope,ord⟩,
      Bool.and_eq_true_iff.mpr ⟨mutex,(AffineWidthTwo.implies_exact ..).mpr law⟩⟩)

theorem recover_sound {s : State} {a : Nat → Bool} (base : s.1.Holds a) :
    (recover s).Holds a :=
  fun _ used => (recover_mem.mp used).2 a base

theorem recover_ready (s : State) : CapacityBranch.ready (recover s,s.2) = true := by
  apply List.all_eq_true.mpr
  intro e used
  obtain ⟨_,_,_,_,odd,mutex⟩ := (recover_mem.mp used).1
  simp [odd,mutex]

theorem recover_unique {s : State} {e : Eqn} (used : e ∈ recover s) : e.vars.Nodup :=
  (recover_mem.mp used).1.2.2.2.1.nodup

def covers (s : State) : Bool := SignedCoverStream.implies (recover s,s.1)

theorem covers_exact (s : State) :
    covers s = true ↔ ∃ g : Equations, (∀ e ∈ g,Eligible s.2 e) ∧
      ∀ a,s.1.Holds a ↔ g.Holds a := by
  rw [covers,SignedCoverStream.implies_exact]
  constructor
  · intro reverse
    exact ⟨recover s,fun _ h => (recover_mem.mp h).1,fun _ => ⟨recover_sound,reverse _⟩⟩
  · rintro ⟨g,well,presents⟩ a h
    apply (presents a).mpr
    intro e used
    apply h e
    exact recover_mem.mpr ⟨well e used,fun a model => (presents a).mp model e used⟩

theorem recover_congr (f : CNF Nat) {g h : Equations} (same : ∀ a,g.Holds a ↔ h.Holds a) :
    recover (g,f) = recover (h,f) := by
  unfold recover
  apply congrArg (List.map fun vs => (⟨vs,true⟩ : Eqn))
  apply List.filter_congr
  intro vs _
  unfold admit prepare
  dsimp only
  have equal : AffineWidthTwo.implies (g,⟨vs,true⟩) = AffineWidthTwo.implies (h,⟨vs,true⟩) := by
    apply Bool.eq_iff_iff.mpr
    rw [AffineWidthTwo.implies_exact,AffineWidthTwo.implies_exact]
    exact ⟨fun law a h => law a ((same a).mpr h),fun law a g => law a ((same a).mp g)⟩
  rw [equal]

def relaxed (s : State) : CNF Nat := CapacityBranch.relaxed (recover s,s.2)

theorem relaxed_model {s : State} {a : Nat → Bool} (board : s.1.Holds a) (body : s.2.eval a = true) :
    (relaxed s).eval a = true :=
  CapacityBranch.demand_relaxation (recover_sound board) body

theorem lift_model {s : State} {a : Nat → Bool} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (cover : covers s = true) (model : (relaxed s).eval a = true) :
    s.1.Holds a ∧ s.2.eval a = true := by
  obtain ⟨board,body⟩ := CapacityBranch.demand_exact_of_ready (s := (recover s,s.2)) thin (fun _ => recover_unique)
    (recover_ready s) model
  exact ⟨(SignedCoverStream.implies_exact ..).mp cover a board,body⟩

abbrev Trial := State × Equations

def trial (s : State) : Trial := (s,recover s)

def trialFormula (p : Trial) : CNF Nat := CapacityBranch.relaxed (p.2,p.1.2)

def trialCovers (p : Trial) : Bool := SignedCoverStream.implies (p.2,p.1.1)

def certify (p : Trial) (b : Bool) : Option Bool :=
  if b then (if trialCovers p then some true else none) else some false

def check (s : State) : Option Bool :=
  let p := trial s
  (WidePairSupport.Capacity.inspect (trialFormula p)).elim none (certify p)

def decideOn (s : State) : Option Bool :=
  if XORSAT.solve s.1 then check s else some false

theorem check_exact {s : State} {b : Bool} (thin : ∀ r ∈ s.2,r.length ≤ 2) (hit : check s = some b) :
    b = true ↔ Satisfiable s := by
  change (WidePairSupport.Capacity.inspect (relaxed s)).elim none (certify (trial s)) = some b at hit
  cases known : WidePairSupport.Capacity.inspect (relaxed s) with
  | none => simp [known] at hit
  | some verdict =>
    cases verdict
    · have eq : b = false := (Option.some.inj (by simpa [known,certify] using hit)).symm
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,board,body⟩
      exact Bool.false_ne_true ((WidePairSupport.Capacity.inspect_exact known).mpr ⟨a,relaxed_model board body⟩)
    · by_cases cover : covers s = true
      · have eq : b = true := (Option.some.inj (by simpa [known,certify,show trialCovers (trial s) = covers s from rfl,cover] using hit)).symm
        subst b
        refine ⟨fun _ => ?_,fun _ => rfl⟩
        obtain ⟨a,model⟩ := (WidePairSupport.Capacity.inspect_exact known).mp rfl
        obtain ⟨board,body⟩ := lift_model thin cover model
        exact ⟨a,board,body⟩
      · simp [known,certify,show trialCovers (trial s) = covers s from rfl,cover] at hit

theorem decide_on_exact {s : State} {b : Bool} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : decideOn s = some b) : b = true ↔ Satisfiable s := by
  by_cases live : XORSAT.solve s.1 = true
  · exact check_exact thin (by simpa [decideOn,live] using hit)
  · have eq : b = false := (Option.some.inj (by simpa [decideOn,live] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true (fun ⟨a,board,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

def decideDenied (s : State) (r : Clause Nat) : Option Bool := decideOn (CapacityBranch.condition s r)

theorem decide_denied_exact {s : State} {r : Clause Nat} {b : Bool}
    (thin : ∀ c ∈ s.2,c.length ≤ 2) (hit : decideDenied s r = some b) :
    b = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false :=
  (decide_on_exact (GuardedPrivateEnvelope.assume_width thin r) hit).trans (CapacityBranch.condition_exact s r)

#print axioms recover_mem
#print axioms covers_exact
#print axioms recover_congr
#print axioms lift_model
#print axioms decide_denied_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery
