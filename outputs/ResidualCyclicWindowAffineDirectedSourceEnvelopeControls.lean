import ResidualCyclicWindowAffineDirectedSourceEnvelopeSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open PortSymmetry (translate)

set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

def focus : Literal Nat := (1,true)

def positive : State :=
  ([⟨[1,2,3],true⟩],[[(1,true),(2,true)],[(1,false),(3,false)]])

def negative : State := (⟨[2],true⟩ :: positive.1, positive.2)

def old (b : Bool) (v : Nat) : Bool := if v = 2 then true else if v = 3 then b else false

theorem binary_sources (b : Bool) : (source positive.2 focus).eval (old b) = true := by
  cases b <;> rfl

theorem old_no_uniform : ¬ Uniform positive focus := by
  rintro ⟨d,flip,_,law⟩
  have bit : d 1 = true := flip
  have output (b : Bool) : d 3 + b = false := by
    have read := (CNF.eval_eq_true_iff ..).mp (law (old b) (binary_sources b))
      [(1,false),(3,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,old,bit] using read
  have one := output true
  have zero := output false
  cases h : d 3 <;> simp [h] at one zero

theorem positive_joint : OnJoint positive focus := by
  let d (v : Nat) := v == 1 || v == 2
  refine ⟨d,rfl,?_,?_⟩
  · intro e he
    have h : e = ⟨[1,2,3],false⟩ := by
      simpa [positive,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using he
    subst e
    rfl
  · intro a board frame
    obtain ⟨oldOne,body⟩ := (source_model positive.2 focus a).mp frame
    change a 1 = false at oldOne
    have two : a 2 = true := by
      have read := (CNF.eval_eq_true_iff ..).mp body [(1,true),(2,true)] (by decide)
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,oldOne] using read
    have three : a 3 = false := by
      have row := board ⟨[1,2,3],true⟩ (by decide)
      change ([a 1,a 2,a 3] : List Bool).sum = true at row
      rw [oldOne,two] at row
      cases h : a 3 with
      | false => rfl
      | true =>
        rw [h] at row
        exact (Bool.false_ne_true row).elim
    simp [positive,translate,d,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,
      oldOne,two,three]
    rfl

theorem positive_envelope : OnEnvelope positive focus := by
  have found : (AffineWidthTwo.replace (background positive focus)).isSome = true := by decide
  obtain ⟨g,checked⟩ := Option.isSome_iff_exists.mp found
  exact envelope_of_joint checked positive_joint

theorem positive_fixed : Satisfiable (ShortRepair.fix positive focus) := by
  apply (fix_joint positive_joint).mpr
  refine ⟨old false,?_,((source_model positive.2 focus _).mp (binary_sources false)).2⟩
  intro e he
  have h : e = ⟨[1,2,3],true⟩ := by simpa [positive] using he
  subst e
  rfl

theorem negative_original : Satisfiable negative := by
  refine ⟨old false,?_,((source_model positive.2 focus _).mp (binary_sources false)).2⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | rest
  · rfl
  · have h : e = ⟨[1,2,3],true⟩ := by simpa [positive] using rest
    subst e
    rfl

theorem negative_fixed : ¬ Satisfiable (ShortRepair.fix negative focus) := by
  intro h
  obtain ⟨a,one,affine,body⟩ := (ShortRepair.fixed_models _ _).mp h
  change a 1 = true at one
  have two : a 2 = true := by
    have row := affine ⟨[2],true⟩ (by decide)
    simpa [AffineEquation.Holds] using row
  have three : a 3 = false := by
    have read := (CNF.eval_eq_true_iff ..).mp body [(1,false),(3,false)] (by decide)
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,one] using read
  have bad := affine ⟨[1,2,3],true⟩ (by decide)
  change ([a 1,a 2,a 3] : List Bool).sum = true at bad
  rw [one,two,three] at bad
  exact Bool.false_ne_true bad

theorem negative_no_joint : ¬ OnJoint negative focus :=
  fun proof => negative_fixed ((fix_joint proof).mpr negative_original)


def gap : State :=
  ([⟨[2,3,4],true⟩],[[(2,true),(3,true)],[(2,true),(4,true)],[(1,false),(2,true)]])

def phantom (v : Nat) : Bool := v == 3 || v == 4

def realSource (v : Nat) : Bool := v == 2 || phantom v

theorem gap_has_joint_repair : OnJoint gap focus := by
  let d (v : Nat) := v == 1
  refine ⟨d,rfl,?_,?_⟩
  · intro e he
    have h : e = ⟨[2,3,4],false⟩ := by
      simpa [gap,PortSymmetry.Repair.Homogeneous.directions,
        GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels.zeroRow] using he
    subst e
    rfl
  · intro a board frame
    obtain ⟨oldOne,body⟩ := (source_model gap.2 focus a).mp frame
    change a 1 = false at oldOne
    have two : a 2 = true := by
      cases h : a 2
      · have three : a 3 = true := by
          have read := (CNF.eval_eq_true_iff ..).mp body [(2,true),(3,true)] (by decide)
          simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,h] using read
        have four : a 4 = true := by
          have read := (CNF.eval_eq_true_iff ..).mp body [(2,true),(4,true)] (by decide)
          simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,h] using read
        have row := board ⟨[2,3,4],true⟩ (by decide)
        change ([a 2,a 3,a 4] : List Bool).sum = true at row
        rw [h,three,four] at row
        exact row
      · rfl
    simp [gap,translate,d,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,oldOne,two,
      Bool.add_eq_xor]

theorem phantom_in_envelope : (envelope gap focus).eval phantom = true := by
  decide

theorem gap_no_envelope_repair : ¬ OnEnvelope gap focus := by
  rintro ⟨d,flip,_,rule⟩
  have bit : d 1 = true := flip
  have realFrame : (envelope gap focus).eval realSource = true := by
    apply envelope_contains
    · intro e he
      have h : e = ⟨[2,3,4],true⟩ := by simpa [gap] using he
      subst e
      rfl
    · rfl
  have query (a : Nat → Bool) (allowed : (envelope gap focus).eval a = true) :
      d 2 + a 2 = true := by
    have read := (CNF.eval_eq_true_iff ..).mp (rule a allowed) [(1,false),(2,true)] (by decide)
    have src : (source gap.2 focus).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp allowed r (List.mem_append_left _ hr)
    have oldOne : a 1 = false := ((source_model gap.2 focus a).mp src).1
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,translate,bit,oldOne] using read
  have p : d 2 + false = true := query phantom phantom_in_envelope
  have r : d 2 + true = true := query realSource realFrame
  cases h : d 2 <;> simp [h,Bool.add_eq_xor] at p r

#print axioms old_no_uniform
#print axioms positive_joint
#print axioms positive_envelope
#print axioms positive_fixed
#print axioms negative_no_joint
#print axioms gap_has_joint_repair
#print axioms gap_no_envelope_repair

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls
