import ResidualCyclicWindowAffineDirectedThreatClosureSolver
import ResidualCyclicWindowAffineDirectedSourceEnvelopeControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open PortSymmetry (translate)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus gap phantom)

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

def gapThreat : Clause Nat := [(1,true),(2,true)]

theorem gap_listed : gapThreat ∈ threats gap focus := by
  decide +kernel

theorem gap_refuted : rejects (setup gap focus) gapThreat = true := by
  decide +kernel

theorem gap_phantom_removed : (augmented gap focus).eval phantom = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact Bool.false_ne_true (certified_removed gap_listed gap_refuted accepted)

theorem gap_recovers : OnAugmented gap focus := by
  let d (v : Nat) := v == 1
  refine ⟨d,rfl,?_,?_⟩
  · intro e he
    have h : e = ⟨[2,3,4],false⟩ := by
      simpa [gap,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using he
    subst e
    rfl
  · intro a inside
    have frame : (source gap.2 focus).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp (augmented_original inside) c (List.mem_append_left _ hc)
    have oldOne : a 1 = false := ((source_model gap.2 focus a).mp frame).1
    have guard := certified_removed gap_listed gap_refuted inside
    have two : a 2 = true := by
      simpa [gapThreat,Clause.eval_cons,Clause.eval_nil,Literal.eval,oldOne] using guard
    simp [gap,translate,d,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,oldOne,two,
      Bool.add_eq_xor]

def left : List Nat := [3,4,5]
def right : List Nat := [6,7,8]

def cross : CNF Nat := left.flatMap fun x => right.map fun y => [(x,false),(y,false)]

def escape : State :=
  ([⟨left,true⟩,⟨right ++ [2],false⟩],cross ++ [[(1,false),(2,false)]])

def escapePhantom (v : Nat) : Bool := v == 2

theorem escape_joint : SourceEnvelope.OnJoint escape focus := by
  let d (v : Nat) := v == 1
  refine ⟨d,rfl,?_,?_⟩
  · intro e he
    have h : e = ⟨left,false⟩ ∨ e = ⟨right ++ [2],false⟩ := by
      simpa [escape,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using he
    rcases h with rfl | rfl <;> rfl
  · intro a board frame
    obtain ⟨oldOne,body⟩ := (source_model escape.2 focus a).mp frame
    change a 1 = false at oldOne
    have leftOn : ∃ u ∈ left,a u = true := by
      by_contra empty
      have zero : left.map a = left.map (fun _ => false) := by
        apply List.map_congr_left
        intro u hu
        exact Bool.eq_false_iff.mpr (fun bit => empty ⟨u,hu,bit⟩)
      have row := board ⟨left,true⟩ (by decide)
      change (left.map a).sum = true at row
      rw [zero] at row
      exact Bool.false_ne_true row
    obtain ⟨u,hu,one⟩ := leftOn
    have rightOff (v : Nat) (hv : v ∈ right) : a v = false := by
      have used : [(u,false),(v,false)] ∈ cross := List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩
      have read := (CNF.eval_eq_true_iff ..).mp body [(u,false),(v,false)] (List.mem_append_left _ used)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,one] using read
    have guard : a 2 = false := by
      have row := board ⟨right ++ [2],false⟩ (by decide)
      change ((right ++ [2]).map a).sum = false at row
      have zero : right.map a = right.map (fun _ => false) := List.map_congr_left rightOff
      rw [List.map_append,List.sum_append,zero] at row
      change false + (a 2 + 0) = false at row
      cases bit : a 2
      · rfl
      · rw [bit] at row
        exact row
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_append.mp hr with stays | target
    · obtain ⟨u,hu,read⟩ := List.mem_flatMap.mp stays
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp read
      have different : v ≠ 1 := by
        intro eq
        subst v
        exact (by decide : 1 ∉ right) hv
      have keep : translate d a v = false := by
        change (v == 1) + a v = false
        rw [beq_eq_false_iff_ne.mpr different,rightOff v hv]
        rfl
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),by simp,keep⟩
    · have single : r = [(1,false),(2,false)] := by simpa using target
      subst r
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(2,false),by simp,by simpa [translate,d,Bool.add_eq_xor] using guard⟩

theorem escape_if_phantom (phantomAllowed : (augmented escape focus).eval escapePhantom = true) :
    ¬ OnAugmented escape focus := by
  rintro ⟨d,flip,_,law⟩
  have pivot : d 1 = true := flip
  let real (v : Nat) := v == 3
  have realAllowed : (augmented escape focus).eval real = true := by
    exact augmented_contains ((AffineRows.test_exact _ real).mp (by decide +kernel)) (by decide +kernel)
  have forced (a : Nat → Bool) (inside : (augmented escape focus).eval a = true)
      (oldOne : a 1 = false) : d 2 + a 2 = false := by
    have body := (CNF.eval_eq_true_iff ..).mp (law a inside) [(1,false),(2,false)]
      (List.mem_append_right _ List.mem_cons_self)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,pivot,oldOne] using body
  have p : d 2 + true = false := forced escapePhantom phantomAllowed rfl
  have r : d 2 + false = false := forced real realAllowed rfl
  cases h : d 2 <;> simp [h,Bool.add_eq_xor] at p r

#print axioms gap_refuted
#print axioms gap_phantom_removed
#print axioms gap_recovers
#print axioms escape_joint
#print axioms escape_if_phantom

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls
