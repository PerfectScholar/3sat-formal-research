import ResidualCyclicWindowAffineDirectedUnitExchangeSolver
import ResidualCyclicWindowAffineDirectedUnitExchangeTransfer
import ResidualCyclicWindowAffineDirectedThreatFixedControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open PortSymmetry (translate)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls (stall stallPhantom)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)

set_option maxRecDepth 16500
set_option maxHeartbeats 4100000

def deniedGuard : Clause Nat := [(1,true),(2,false)]
def relayPins : Clause Nat := [(2,false),(4,true),(5,true),(6,true)]

private theorem six_width : ∀ r ∈ stall.2,r.length ≤ 2 := by
  have check : stall.2.all AffineBinaryAbsorption.binary = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp check r hr)

theorem six_denial_in_pool : deniedGuard ∈ threats stall focus := by decide +kernel

private theorem raw_copies : stall.2 ⊆ (base stall focus).2 := fun {_} h =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h))

theorem six_denial_rejected : search (prepare (base stall focus)) deniedGuard = true := by
  let q := base stall focus
  have binary := Fixed.frame_width six_width focus
  have scope : ∀ l ∈ relayPins,l.1 ∈ q.2.vars := by
    intro l used
    have allAppear : relayPins.all (fun l => stall.2.distinctVars.contains l.1) = true := by decide +kernel
    have named := CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp allAppear l used))
    obtain ⟨r,hr,p,inRow⟩ := CNF.mem_vars.mp named
    exact CNF.mem_vars.mpr ⟨r,raw_copies hr,p,inRow⟩
  apply search_of_binary_pins (s := q) (r := deniedGuard) (pins := relayPins) binary
    (threats_covered_by raw_copies six_denial_in_pool) scope
  · intro a known off
    have guard : a 2 = true := by
      have both : a 1 = false ∧ a 2 = true := by
        simpa [deniedGuard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using off
      exact both.2
    have raw := ((source_model stall.2 focus a).mp (Fixed.frame_source known)).2
    have relay : a 3 = true := by
      have read := (CNF.eval_eq_true_iff ..).mp raw [(2,false),(3,true)] (by decide)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,guard] using read
    have forced (v : Nat) (present : [(3,false),(v,false)] ∈ stall.2) : a v = false := by
      have read := (CNF.eval_eq_true_iff ..).mp raw _ present
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,relay] using read
    simp [relayPins,Clause.eval_cons,Clause.eval_nil,Literal.eval,guard,
      forced 4 (by decide),forced 5 (by decide),forced 6 (by decide)]
  · rintro ⟨a,core,off⟩
    have bits : a 2 = true ∧ a 4 = false ∧ a 5 = false ∧ a 6 = false := by
      simpa [relayPins,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using off
    obtain ⟨two,four,five,six⟩ := bits
    have old := core ⟨[2,4,5,6],false⟩
      (List.mem_append_left _ (List.mem_append_left _ (by decide : ⟨[2,4,5,6],false⟩ ∈ stall.1)))
    change ([2,4,5,6].map a).sum = false at old
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,two,four,five,six] at old
    exact Bool.false_ne_true old.symm

theorem six_phantom_removed : (frame stall focus).eval stallPhantom = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  exact Bool.false_ne_true (certified_removed six_denial_in_pool six_denial_rejected live)

theorem six_repair : OnFrame stall focus (frame stall focus) := by
  let flip (v : Nat) := v == 1
  refine ⟨flip,rfl,?_,?_⟩
  · intro e used
    have shape : e = ⟨[2,4,5,6],false⟩ := by
      simpa [stall,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using used
    subst e
    rfl
  · intro a live
    obtain ⟨atPivot,body⟩ := (source_model stall.2 focus a).mp (frame_source live)
    change a 1 = false at atPivot
    have read := certified_removed six_denial_in_pool six_denial_rejected live
    have guard : a 2 = false := by
      simpa [deniedGuard,Clause.eval_cons,Clause.eval_nil,Literal.eval,atPivot] using read
    refine (CNF.eval_eq_true_iff ..).mpr fun r used => ?_
    have prior := (CNF.eval_eq_true_iff ..).mp body r used
    simp only [stall,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,false),by simp,by
        simpa [translate,flip,Bool.add_eq_xor] using guard⟩
    all_goals simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,flip,Bool.add_eq_xor] using prior

def sixWitness (v : Nat) : Bool := v == 1

theorem six_pinned_sat : AffineClauseVolume.Satisfiable (ShortRepair.fix stall focus) := by
  exact ⟨sixWitness,(AffineRows.test_exact _ sixWitness).mp (by decide +kernel),by decide +kernel⟩

def relayChain : State :=
  ([⟨[4,5,6],true⟩,⟨[8,9,10],true⟩],
    [[(1,false),(2,false)],[(2,false),(4,false)],[(2,false),(5,false)],
      [(6,false),(8,false)],[(6,false),(9,false)],[(10,false)]])

private theorem force_if_on {s : State} {a : Nat → Bool} (model : s.2.eval a = true)
    {u v : Nat} (on : a u = true) (used : [(u,false),(v,false)] ∈ s.2) : a v = false := by
  have row := (CNF.eval_eq_true_iff ..).mp model _ used
  simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,on] using row

private theorem odd_finishes {s : State} {a : Nat → Bool} (model : s.1.Holds a)
    {u v w : Nat} (zeroU : a u = false) (zeroV : a v = false) (used : ⟨[u,v,w],true⟩ ∈ s.1) :
    a w = true := by
  have row := model _ used
  change ([u,v,w].map a).sum = true at row
  simpa [zeroU,zeroV,Bool.add_eq_xor] using row

theorem relay_chain_impossible :
    ¬ ∃ a,relayChain.1.Holds a ∧ relayChain.2.eval a = true ∧ deniedGuard.eval a = false := by
  rintro ⟨a,board,model,denial⟩
  have first : a 2 = true := by
    have both : a 1 = false ∧ a 2 = true := by
      simpa [deniedGuard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using denial
    exact both.2
  have middle : a 6 = true := odd_finishes board
    (force_if_on model first (by decide : [(2,false),(4,false)] ∈ relayChain.2))
    (force_if_on model first (by decide : [(2,false),(5,false)] ∈ relayChain.2)) (by decide)
  have last : a 10 = true := odd_finishes board
    (force_if_on model middle (by decide : [(6,false),(8,false)] ∈ relayChain.2))
    (force_if_on model middle (by decide : [(6,false),(9,false)] ∈ relayChain.2)) (by decide)
  have off := (CNF.eval_eq_true_iff ..).mp model [(10,false)] (by decide)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,last] at off

def sideA : List Nat := [4,5,6]
def sideB : List Nat := [7,8,9]

def exclusionFrame : CNF Nat :=
  sideA.flatMap fun a => sideB.map fun b => [(a,false),(b,false)]

def oddPair : State :=
  ([⟨sideA ++ [2],false⟩,⟨sideB ++ [2],false⟩], [(1,false),(2,false)] :: exclusionFrame)

private theorem odd_gate {a : Nat → Bool} {vs : List Nat}
    (eqn : (⟨vs ++ [2],false⟩ : AffineEquation Nat).Holds a) (guard : a 2 = true) :
    ∃ v ∈ vs,a v = true := by
  change ((vs ++ [2]).map a).sum = false at eqn
  by_contra! no
  have zero : vs.map a = vs.map (fun _ => false) := by
    apply List.map_congr_left
    exact fun v hv => Bool.eq_false_iff.mpr (no v hv)
  have neutral (xs : List Nat) : (xs.map (fun _ => false)).sum = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change false + (xs.map (fun _ => false)).sum = false
      rw [ih]
      rfl
  rw [List.map_append,List.sum_append,zero,neutral] at eqn
  change false + (a 2 + 0) = false at eqn
  rw [guard] at eqn
  exact Bool.false_ne_true eqn.symm

theorem odd_pair_impossible :
    ¬ ∃ a,oddPair.1.Holds a ∧ oddPair.2.eval a = true ∧ deniedGuard.eval a = false := by
  rintro ⟨a,board,model,denial⟩
  have first : a 2 = true := by
    have both : a 1 = false ∧ a 2 = true := by
      simpa [deniedGuard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using denial
    exact both.2
  obtain ⟨u,hu,one⟩ := odd_gate (board ⟨sideA ++ [2],false⟩ (by decide)) first
  obtain ⟨v,hv,two⟩ := odd_gate (board ⟨sideB ++ [2],false⟩ (by decide)) first
  have row := (CNF.eval_eq_true_iff ..).mp model [(u,false),(v,false)] (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩))
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,one,two] at row

#print axioms six_denial_rejected
#print axioms six_repair
#print axioms six_pinned_sat
#print axioms relay_chain_impossible
#print axioms odd_pair_impossible

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.Controls
