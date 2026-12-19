import ResidualCyclicWindowAffineDirectedThreatFixedSolver
import ResidualCyclicWindowAffineDirectedThreatFixedReadings
import ResidualCyclicWindowAffineDirectedThreatClosureControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open PortSymmetry (translate)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls (escape cross)

private abbrev leftGroup : List Nat := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls.left
private abbrev rightGroup : List Nat := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls.right

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

def escapeDenial : Clause Nat := [(1,true),(2,false)]

theorem escape_denial_in_pool : escapeDenial ∈ threats escape focus := by
  decide +kernel

private theorem right_learned (v : Nat) (inRight : v ∈ rightGroup) :
    rightDenial v ∈ close (plan escape focus) := by
  have first : rightDenial v ∈ learned escape focus := by
    change v ∈ ([6,7,8] : List Nat) at inRight
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inRight
    rcases inRight with rfl | rfl | rfl
    · exact learn_right_six
    · exact learn_right_seven
    · exact learn_right_eight
  rw [close,(replay_exact ..).1]
  have enough : 1 ≤ (plan escape focus).2.length := by decide +kernel
  apply (rounds_mono (plan escape focus) enough).subset
  rwa [first_round]

private theorem right_fixed {a : Nat → Bool} (accepted : (frame escape focus).eval a = true)
    (v : Nat) (inRight : v ∈ rightGroup) : a v = false := by
  have cnf := ((source_model escape.2 focus a).mp (frame_source accepted)).2
  have crossRow : [(3,false),(v,false)] ∈ escape.2 :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨3,by decide,List.mem_map_of_mem inRight⟩)
  have original := (CNF.eval_eq_true_iff ..).mp cnf _ crossRow
  have added := (CNF.eval_eq_true_iff ..).mp accepted _ (List.mem_append_right _ (right_learned v inRight))
  cases h : a 3
  · simpa [rightDenial,Clause.eval_cons,Clause.eval_nil,Literal.eval,h] using added
  · simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,h] using original

private theorem freezes_inconsistent_core (s : State) {c : Clause Nat}
    (cover : SharedAffineDenialReplay.Covers (Conditional.core s) c)
    (impossible : ¬ ∃ a,(Conditional.core s).Holds a ∧ c.eval a = false) :
    rejects (Conditional.setup s) c = true := by
  apply (rejects_agrees s c).mpr
  rw [Conditional.refuted,Bool.not_eq_true',Bool.eq_false_iff]
  intro live
  obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp live
  let b := SharedAffineDenialReplay.build (Conditional.core s)
  have ruled : SharedAffineDenialReplay.survives b (SharedAffineDenialReplay.condition b c) [] = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    have emptyCover : SharedAffineDenialReplay.Covers (Conditional.core s) [] := by
      intro l used
      contradiction
    obtain ⟨a,system,off,_⟩ := (SharedAffineDenialReplay.survives_exact _ cover emptyCover).mp kept
    exact impossible ⟨a,system,off⟩
  have bank : ([] : Clause Nat) ∈ (Conditional.setup s).2.2 := List.mem_cons_self
  have query : ([] : Clause Nat) ∈ Conditional.query (Conditional.setup s) c :=
    List.mem_append_right _ (List.mem_filter.mpr ⟨bank,by
      change !SharedAffineDenialReplay.survives b (SharedAffineDenialReplay.condition b c) [] = true
      simp [ruled]⟩)
  exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp model [] query)

theorem escape_relearned :
    rejects (Conditional.setup (frameFor (plan escape focus) (close (plan escape focus)))) escapeDenial = true := by
  let q := frameFor (plan escape focus) (close (plan escape focus))
  have sub : escape.2 ⊆ q.2 := fun {_} row =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ row))
  apply freezes_inconsistent_core q (threats_covered_by sub escape_denial_in_pool)
  rintro ⟨a,board,denial⟩
  have sig : a 2 = true := by
    have both : a 1 = false ∧ a 2 = true := by
      simpa [escapeDenial,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using denial
    exact both.2
  have small : ∀ r ∈ q.2,r.length ≤ 2 := by
    apply frame_width
    have actual : escape.2.all AffineBinaryAbsorption.binary = true := by decide +kernel
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp actual r hr)
  have binary : BinarySide.binaryFrame q = q.2 :=
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (small r hr))
  have forced (v : Nat) (inRight : v ∈ rightGroup) : a v = false := by
    let e : AffineEquation Nat := ⟨[v],false⟩
    have seen : v ∈ q.2.vars := CNF.mem_vars.mpr ⟨rightDenial v,
      List.mem_append_right _ (right_learned v inRight),false,by simp [rightDenial]⟩
    have keep : e ∈ AffineFrameConsequences.hull (BinarySide.binaryFrame q) := by
      rw [binary]
      apply (AffineFrameConsequences.hull_iff small e).mpr
      refine ⟨Nat.le_succ 1,?_,?_⟩
      · intro w hw
        have same : w = v := List.mem_singleton.mp hw
        exact same.symm ▸ seen
      · intro b fit
        change b v + 0 = false
        rw [add_zero]
        exact right_fixed fit v inRight
    have listed : e ∈ Conditional.core q := List.mem_append_left _ (List.mem_append_right _ keep)
    have bit := board e listed
    change a v + 0 = false at bit
    simpa only [add_zero] using bit
  have wrong := board ⟨rightGroup ++ [2],false⟩
    (List.mem_append_left _ (List.mem_append_left _ (by decide : ⟨rightGroup ++ [2],false⟩ ∈ escape.1)))
  change ((rightGroup ++ [2]).map a).sum = false at wrong
  have zero : rightGroup.map a = rightGroup.map (fun _ => false) := List.map_congr_left forced
  rw [List.map_append,List.sum_append,zero] at wrong
  change false + (a 2 + 0) = false at wrong
  rw [sig] at wrong
  exact Bool.false_ne_true wrong.symm

theorem escape_learned_at_close : escapeDenial ∈ close (plan escape focus) := by
  rw [← close_fixed (plan escape focus)]
  exact step_spec.mpr ⟨escape_denial_in_pool,.inr escape_relearned⟩

theorem escape_fixed_repair : OnFrame escape focus (frame escape focus) := by
  let changePivot (v : Nat) := v == 1
  refine ⟨changePivot,rfl,?_,?_⟩
  · intro e used
    have shape : e = ⟨leftGroup,false⟩ ∨ e = ⟨rightGroup ++ [2],false⟩ := by
      simpa [escape,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using used
    rcases shape with rfl | rfl <;> rfl
  · intro a ok
    have sourceModel := (source_model escape.2 focus a).mp (frame_source ok)
    have p : a 1 = false := sourceModel.1
    have read := (CNF.eval_eq_true_iff ..).mp ok escapeDenial (List.mem_append_right _ escape_learned_at_close)
    have guard : a 2 = false := by
      simpa [escapeDenial,Clause.eval_cons,Clause.eval_nil,Literal.eval,p] using read
    refine (CNF.eval_eq_true_iff ..).mpr fun r used => ?_
    rcases List.mem_append.mp used with crosses | gate
    · obtain ⟨u,hu,under⟩ := List.mem_flatMap.mp crosses
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp under
      have awayU : u ≠ 1 := fun h => (by decide : 1 ∉ leftGroup) (h ▸ hu)
      have awayV : v ≠ 1 := fun h => (by decide : 1 ∉ rightGroup) (h ▸ hv)
      have valid := (CNF.eval_eq_true_iff ..).mp sourceModel.2 _ (List.mem_append_left _ crosses)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,changePivot,
        beq_eq_false_iff_ne.mpr awayU,beq_eq_false_iff_ne.mpr awayV,Bool.add_eq_xor] using valid
    · have same : r = [(1,false),(2,false)] := by simpa using gate
      subst r
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,false),by simp,by
        simpa [translate,changePivot,Bool.add_eq_xor] using guard⟩

def stall : State :=
  ([⟨[2,4,5,6],false⟩],
    [[(1,false),(2,false)],[(2,false),(3,true)],[(3,false),(4,false)],
      [(3,false),(5,false)],[(3,false),(6,false)]])

def stallPhantom (v : Nat) : Bool := v == 2 || v == 3

theorem stall_guard {a : Nat → Bool} (board : stall.1.Holds a) (body : stall.2.eval a = true) :
    a 2 = false := by
  apply Bool.eq_false_iff.mpr
  intro flag
  have pass : a 3 = true := by
    have row := (CNF.eval_eq_true_iff ..).mp body [(2,false),(3,true)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,flag] using row
  have force (v : Nat) (used : [(3,false),(v,false)] ∈ stall.2) : a v = false := by
    have row := (CNF.eval_eq_true_iff ..).mp body _ used
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,pass] using row
  have parity := board ⟨[2,4,5,6],false⟩ (by decide)
  change (List.map a [2,4,5,6]).sum = false at parity
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at parity
  rw [flag,force 4 (by decide),force 5 (by decide),force 6 (by decide)] at parity
  exact Bool.false_ne_true parity.symm

theorem stall_joint : SourceEnvelope.OnJoint stall focus := by
  let flip (v : Nat) := v == 1
  refine ⟨flip,rfl,?_,?_⟩
  · intro e used
    have shape : e = ⟨[2,4,5,6],false⟩ := by
      simpa [stall,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using used
    subst e
    rfl
  · intro a board opposite
    have body := ((source_model stall.2 focus a).mp opposite).2
    have guard := stall_guard board body
    refine (CNF.eval_eq_true_iff ..).mpr fun r used => ?_
    have prior := (CNF.eval_eq_true_iff ..).mp body r used
    simp only [stall,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,false),by simp,by
        simpa [translate,flip,Bool.add_eq_xor] using guard⟩
    all_goals simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,flip,Bool.add_eq_xor] using prior

theorem stall_if_phantom (kept : (frame stall focus).eval stallPhantom = true) :
    ¬ OnFrame stall focus (frame stall focus) := by
  rintro ⟨d,flip,_,law⟩
  have switch : d 1 = true := flip
  let allOff (_ : Nat) := false
  have real : (frame stall focus).eval allOff = true :=
    frame_contains ((AffineRows.test_exact _ allOff).mp (by decide +kernel)) (by decide +kernel)
  have force (a : Nat → Bool) (accepted : (frame stall focus).eval a = true)
      (one : a 1 = false) : d 2 + a 2 = false := by
    have read := (CNF.eval_eq_true_iff ..).mp (law a accepted) [(1,false),(2,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,switch,one] using read
  have yes : d 2 + true = false := force stallPhantom kept rfl
  have no : d 2 + false = false := force allOff real rfl
  cases bit : d 2 <;> simp [bit,Bool.add_eq_xor] at yes no

def escapeWitness (v : Nat) : Bool := v == 1 || v == 3

theorem escape_pinned_sat : AffineClauseVolume.Satisfiable (ShortRepair.fix escape focus) := by
  exact ⟨escapeWitness,(AffineRows.test_exact _ escapeWitness).mp (by decide +kernel),by decide +kernel⟩

theorem close_eq_first (p : Plan) (enough : 1 ≤ p.2.length) (fixed : step p (step p []) = step p []) :
    close p = step p [] := by
  obtain ⟨n,equal⟩ := Nat.exists_eq_add_of_le enough
  have count : p.2.length = n + 1 := by omega
  rw [close,(replay_exact ..).1,rounds,count,Function.iterate_succ_apply,Function.iterate_fixed fixed]

#print axioms escape_relearned
#print axioms escape_fixed_repair
#print axioms escape_pinned_sat
#print axioms stall_joint
#print axioms stall_if_phantom

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls
