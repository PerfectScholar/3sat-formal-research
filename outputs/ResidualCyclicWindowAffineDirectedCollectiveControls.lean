import ResidualCyclicWindowAffineDirectedCollectiveSolver
import ResidualCyclicWindowAffineDirectedUnitExchangeControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.UnitExchange.Controls (sideA sideB exclusionFrame oddPair deniedGuard)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)
open PortSymmetry (translate)

set_option maxRecDepth 17100
set_option maxHeartbeats 3600000

private theorem pair_width : ∀ r ∈ oddPair.2,r.length ≤ 2 := by
  have narrow : oddPair.2.all AffineBinaryAbsorption.binary = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr)

def nonzero (vs : List Nat) : Clause Nat := vs.map (fun v => (v,true))

private theorem guard_true {a : Nat → Bool} (off : deniedGuard.eval a = false) : a 2 = true := by
  have bits : a 1 = false ∧ a 2 = true := by
    simpa [deniedGuard,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_false_iff] using off
  exact bits.2

private theorem necessary {a : Nat → Bool} {vs : List Nat}
    (row : (⟨vs ++ [2],false⟩ : AffineEquation Nat).Holds a) (guard : a 2 = true) :
    (nonzero vs).eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  have zero : vs.map a = vs.map (fun _ => false) := by
    apply List.map_congr_left
    intro v hv
    apply Bool.eq_false_iff.mpr
    intro yes
    exact Bool.false_ne_true (no.symm.trans ((Clause.eval_eq_true_iff ..).mpr
      ⟨(v,true),List.mem_map_of_mem hv,yes⟩))
  have neutral (xs : List Nat) : (xs.map (fun _ => false)).sum = false := by
    induction xs with
    | nil => rfl
    | cons v rest ih =>
      change false + (rest.map (fun _ => false)).sum = false
      rw [ih]
      rfl
  change ((vs ++ [2]).map a).sum = false at row
  rw [List.map_append,List.sum_append,zero,neutral] at row
  change false + (a 2 + 0) = false at row
  rw [guard] at row
  exact Bool.false_ne_true row.symm

theorem odd_denial_in_pool : deniedGuard ∈ threats oddPair focus := by decide +kernel

private theorem raw_in_base : oddPair.2 ⊆ (base oddPair focus).2 := fun {_} h =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h))

theorem odd_pair_refuted : search (prepare (base oddPair focus)) deniedGuard = true := by
  let q := base oddPair focus
  have thin := Fixed.frame_width pair_width focus
  have namesInFrame {p : Clause Nat} (seen : p.all (fun l => oddPair.2.distinctVars.contains l.1) = true) :
      ∀ l ∈ p,l.1 ∈ q.2.vars := by
    intro l used
    have named := CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp seen l used))
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp named
    exact CNF.mem_vars.mpr ⟨r,raw_in_base hr,b,hb⟩
  apply search_of_excluded_groups (s := q) (r := deniedGuard) (left := nonzero sideA) (right := nonzero sideB) thin
    (threats_covered_by raw_in_base odd_denial_in_pool)
    (namesInFrame (by decide +kernel)) (namesInFrame (by decide +kernel))
  · intro l hl u hu a body yes
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    have used : [(i,false),(j,false)] ∈ q.2 :=
      raw_in_base (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map_of_mem hj⟩))
    have row := (CNF.eval_eq_true_iff ..).mp body _ used
    have active : a j = true := (Literal.eval_eq_true_iff ..).mp yes
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,Std.Sat.Literal.negate,active] using row
  · intro a board off
    exact necessary (board ⟨sideA ++ [2],false⟩ (by decide)) (guard_true off)
  · intro a board off
    exact necessary (board ⟨sideB ++ [2],false⟩ (by decide)) (guard_true off)

theorem odd_pair_repair : OnFrame oddPair focus (frame oddPair focus) := by
  let flip (v : Nat) := v == 1
  refine ⟨flip,rfl,?_,?_⟩
  · intro e used
    have shape : e = ⟨sideA ++ [2],false⟩ ∨ e = ⟨sideB ++ [2],false⟩ := by
      simpa [oddPair,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using used
    rcases shape with rfl | rfl <;> rfl
  · intro a live
    obtain ⟨off,body⟩ := (source_model oddPair.2 focus a).mp (frame_source live)
    change a 1 = false at off
    have gate : a 2 = false := by
      have found := certified_removed odd_denial_in_pool odd_pair_refuted live
      simpa [deniedGuard,Clause.eval_cons,Clause.eval_nil,Literal.eval,off] using found
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_cons.mp hr with rfl | cross
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,false),by simp,by
        simpa [translate,flip,Bool.add_eq_xor] using gate⟩
    · obtain ⟨i,hi,data⟩ := List.mem_flatMap.mp cross
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp data
      have awayI : i ≠ 1 := fun eq => (by decide : 1 ∉ sideA) (eq ▸ hi)
      have awayJ : j ≠ 1 := fun eq => (by decide : 1 ∉ sideB) (eq ▸ hj)
      have row := (CNF.eval_eq_true_iff ..).mp body _ (List.mem_cons_of_mem _ cross)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,flip,
        beq_eq_false_iff_ne.mpr awayI,beq_eq_false_iff_ne.mpr awayJ,Bool.add_eq_xor] using row

def pinnedModel (v : Nat) : Bool := v == 1

theorem odd_pair_pinned_sat : AffineClauseVolume.Satisfiable (ShortRepair.fix oddPair focus) := by
  exact ⟨pinnedModel,(AffineRows.test_exact _ pinnedModel).mp (by decide +kernel),by decide +kernel⟩

def oneMissing : State := (oddPair.1,oddPair.2.filter (fun r => r != [(4,false),(7,false)]))

def cornerModel (v : Nat) : Bool := v == 2 || v == 4 || v == 7

theorem missing_link_has_witness :
    oneMissing.1.Holds cornerModel ∧ oneMissing.2.eval cornerModel = true ∧ deniedGuard.eval cornerModel = false := by
  exact ⟨(AffineRows.test_exact _ cornerModel).mp (by decide +kernel),by decide +kernel,by decide +kernel⟩

theorem missing_link_kept : search (prepare oneMissing) deniedGuard = false := by
  apply Bool.eq_false_iff.mpr
  intro rejected
  obtain ⟨board,cnf,kept⟩ := missing_link_has_witness
  have all : oneMissing.2.all AffineBinaryAbsorption.binary = true := by decide +kernel
  have width : ∀ r ∈ oneMissing.2,r.length ≤ 2 :=
    fun r used => of_decide_eq_true (List.all_eq_true.mp all r used)
  have coveredNames : deniedGuard.all (fun l => oneMissing.2.distinctVars.contains l.1) = true := by decide +kernel
  have covered := UnitExchange.labels_covered oneMissing (r := deniedGuard) fun l used =>
    CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp coveredNames l used))
  exact Bool.false_ne_true (kept.symm.trans (search_sound width covered rejected board cnf))

def slot (v c : Nat) : Nat := 3 * v + c + 1

def choices (v : Nat) : AffineEquation Nat := ⟨[slot v 0,slot v 1,slot v 2],true⟩

def notBoth (u v : Nat) : Clause Nat := [(u,false),(v,false)]

def withinClauses (v : Nat) : CNF Nat :=
  [notBoth (slot v 0) (slot v 1),notBoth (slot v 0) (slot v 2),notBoth (slot v 1) (slot v 2)]

def betweenClauses (u v : Nat) : CNF Nat :=
  (List.range 3).map fun c => notBoth (slot u c) (slot v c)

def clique : State :=
  let vertices := List.range 4
  (vertices.map choices,vertices.flatMap withinClauses ++
    vertices.flatMap fun u => vertices.flatMap fun v => if u < v then betweenClauses u v else [])

def selectColor (a : Nat → Bool) (v : Fin 4) : Fin 3 :=
  if a (slot v.val 0) then 0 else if a (slot v.val 1) then 1 else 2

private theorem selected_true {a : Nat → Bool} (board : clique.1.Holds a) (v : Fin 4) :
    a (slot v.val (selectColor a v).val) = true := by
  cases one : a (slot v.val 0)
  · cases two : a (slot v.val 1)
    · have eqn := board (choices v.val) (List.mem_map_of_mem (List.mem_range.mpr v.isLt))
      change ([a (slot v.val 0),a (slot v.val 1),a (slot v.val 2)] : List Bool).sum = true at eqn
      have last : a (slot v.val 2) = true := by simpa [one,two,Bool.add_eq_xor] using eqn
      simpa [selectColor,one,two] using last
    · simp [selectColor,one,two]
  · simp [selectColor,one]

theorem clique_impossible : ¬ AffineClauseVolume.Satisfiable clique := by
  rintro ⟨a,board,body⟩
  have distinct (u v : Fin 4) (order : u.val < v.val) (same : selectColor a u = selectColor a v) : False := by
    let c := (selectColor a u).val
    have inBody : notBoth (slot u.val c) (slot v.val c) ∈ clique.2 := by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨u.val,List.mem_range.mpr u.isLt,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨v.val,List.mem_range.mpr v.isLt,?_⟩
      rw [ite_eq_left order]
      exact List.mem_map_of_mem (List.mem_range.mpr (selectColor a u).isLt)
    have yes1 : a (slot u.val c) = true := selected_true board u
    have yes2 : a (slot v.val c) = true := by
      change a (slot v.val (selectColor a u).val) = true
      rw [same]
      exact selected_true board v
    have clause := (CNF.eval_eq_true_iff ..).mp body _ inBody
    simp [notBoth,Clause.eval_cons,Clause.eval_nil,Literal.eval,yes1,yes2] at clause
  have unique : Function.Injective (selectColor a) := by
    intro u v same
    by_contra distinctVertices
    have values : u.val ≠ v.val := fun eq => distinctVertices (Fin.ext eq)
    rcases lt_or_gt_of_ne values with before | after
    · exact distinct u v before same
    · exact distinct v u after same.symm
  have fewer : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective _ unique
  simp at fewer

#print axioms odd_pair_refuted
#print axioms odd_pair_repair
#print axioms odd_pair_pinned_sat
#print axioms missing_link_kept
#print axioms clique_impossible

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Collective.Controls
