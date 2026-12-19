import ResidualCyclicWindowAffineDirectedPortMask

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable pin_holds)
open CanonicalResidual.PinSummary.ExteriorScope
open PortSymmetry (scope translate get)

set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

def catalogue (s : State) (l : Literal Nat) : List Entry :=
  let o := GuardImplicationTable.build (source s.2 l)
  (PortSymmetry.Repair.retained s.2 l).dedup.map fun r => (scope r,rowTable o r)

def compile (s : State) (l : Literal Nat) : State :=
  let reports := (catalogue s l).map emit
  (AffineClauseLearning.pin (l.1,true) ::
    (PortSymmetry.Repair.Homogeneous.directions s.1 ++ reports.flatMap Prod.fst),
    reports.flatMap Prod.snd)

def Uniform (s : State) (l : Literal Nat) : Prop :=
  ∃ d : Nat → Bool,d l.1 = true ∧
    (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
    ∀ a,(source s.2 l).eval a = true → s.2.eval (translate d a) = true

theorem table_mem {s : State} {l : Literal Nat} {p : Entry} :
    p ∈ catalogue s l ↔
      ∃ r ∈ PortSymmetry.Repair.retained s.2 l,
        p = (scope r,rowTable (GuardImplicationTable.build (source s.2 l)) r) := by
  simp only [catalogue,List.mem_map,List.mem_dedup,eq_comm]

theorem compile_exact {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    Satisfiable (compile s l) ↔ Uniform s l := by
  have flips {d a : Nat → Bool} (change_ : d l.1 = true) (old : a l.1 = !l.2) :
      translate d a l.1 = l.2 := by
    unfold translate
    rw [change_,old]
    cases l.2 <;> rfl
  have ready (d : Nat → Bool) :
      ((compile s l).1.Holds d ∧ (compile s l).2.eval d = true) ↔
        d l.1 = true ∧ (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
          ∀ p ∈ catalogue s l,get p.2 (PortSymmetry.read p.1 d) = true := by
    simp only [compile,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,pin_holds,
      List.forall_mem_flatMap,List.forall_mem_map,CNF.eval_eq_true_iff]
    constructor
    · rintro ⟨⟨bit,kern,rows⟩,clauses⟩
      exact ⟨bit,kern,fun p hp => (emit_exact p d).mp ⟨rows p hp,(CNF.eval_eq_true_iff ..).mpr (clauses p hp)⟩⟩
    · rintro ⟨bit,kern,ok⟩
      exact ⟨⟨bit,kern,fun p hp => ((emit_exact p d).mpr (ok p hp)).1⟩,
        fun p hp => (CNF.eval_eq_true_iff ..).mp ((emit_exact p d).mpr (ok p hp)).2⟩
  constructor
  · rintro ⟨d,affine,ordinary⟩
    obtain ⟨bit,kern,ok⟩ := (ready d).mp ⟨affine,ordinary⟩
    refine ⟨d,bit,kern,fun a model => (CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases contains : l ∈ r
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,contains,flips bit ((source_model s.2 l a).mp model).1⟩
    · have hit := ok _ (table_mem.mpr ⟨r,PortSymmetry.Repair.retained_mem.mpr ⟨hr,contains⟩,rfl⟩)
      exact (rowTable_exact (source_width thin l) (thin r hr) d).mp hit a model
  · rintro ⟨d,bit,kern,rule⟩
    refine ⟨d,(ready d).mpr ⟨bit,kern,fun p hp => ?_⟩⟩
    obtain ⟨r,hr,rfl⟩ := table_mem.mp hp
    have original := (PortSymmetry.Repair.retained_mem.mp hr).1
    exact (rowTable_exact (source_width thin l) (thin r original) d).mpr
      (fun a model => (CNF.eval_eq_true_iff ..).mp (rule a model) r original)

theorem compile_width (s : State) (l : Literal Nat) :
    ∀ r ∈ (compile s l).2,r.length ≤ 2 := by
  intro r hr
  obtain ⟨u,used,use⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  exact residual_binary p r use

theorem nonlinear_mentions_fixed {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    {c : Clause Nat} (used : c ∈ (compile s l).2) {a : Literal Nat} (ha : a ∈ c) :
    ∃ bit : Bool,∀ z,(source s.2 l).eval z = true → z a.1 = bit := by
  obtain ⟨u,used,reads⟩ := List.mem_flatMap.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  obtain ⟨r,_,rfl⟩ := table_mem.mp hp
  let t := rowTable (GuardImplicationTable.build (source s.2 l)) r
  have nonlinear : affineTable t = false := by
    cases h : affineTable t
    · rfl
    · exact (List.not_mem_nil (by simpa only [emit,h,ite_true,t] using reads)).elim
  have rows : c ∈ (PortSymmetry.words.filter fun m => !get t m).map (denyWord (scope r)) := by
    change c ∈ (emit (scope r,t)).2 at reads
    simpa only [emit,nonlinear,Bool.false_eq_true,ite_false] using reads
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp rows
  obtain ⟨w,forced⟩ := nonlinear_source_fixed (source_width thin l) r nonlinear
  simp only [denyWord,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨w.1,fun z model => congrArg Prod.fst (forced z model)⟩
  · exact ⟨w.2,fun z model => congrArg Prod.snd (forced z model)⟩

theorem symmetric_is_uniform {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (yes : PortSymmetry.Repair.movable s l = true) : Uniform s l := by
  obtain ⟨d,kern,stable,flip⟩ := (PortSymmetry.Repair.movable_exact thin l).mp yes
  refine ⟨d,flip,kern,fun a model => ?_⟩
  obtain ⟨bad,old⟩ := (source_model s.2 l a).mp model
  have bit : translate d a l.1 = l.2 := by
    unfold translate
    rw [flip,bad]
    cases l.2 <;> rfl
  have kept : (PortSymmetry.Repair.retained s.2 l).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp old r (PortSymmetry.Repair.retained_mem.mp hr).1
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_cases hit : l ∈ r
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hit,bit⟩
  · exact (CNF.eval_eq_true_iff ..).mp (stable a kept) r (PortSymmetry.Repair.retained_mem.mpr ⟨hr,hit⟩)

theorem pinAt_exact {s : State} {l : Literal Nat} (good : Uniform s l) :
    Satisfiable (PortSymmetry.Repair.pinAt s l) ↔ Satisfiable s := by
  have lift (a : Nat → Bool) (board : s.1.Holds a) (on : a l.1 = l.2)
      (body : s.2.eval a = true) : Satisfiable (PortSymmetry.Repair.pinAt s l) := by
    refine ⟨a,?_,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp body r (PortSymmetry.Repair.retained_mem.mp hr).1⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact (pin_holds ..).mpr on
    · exact board e old
  constructor
  · rintro ⟨a,affine,body⟩
    have on := (pin_holds a l).mp (affine _ List.mem_cons_self)
    refine ⟨a,fun e he => affine e (List.mem_cons_of_mem _ he),(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases appears : l ∈ r
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,appears,on⟩
    · exact (CNF.eval_eq_true_iff ..).mp body r (PortSymmetry.Repair.retained_mem.mpr ⟨hr,appears⟩)
  · rintro ⟨a,affine,body⟩
    by_cases atTarget : a l.1 = l.2
    · exact lift a affine atTarget body
    · obtain ⟨d,flip,kern,ok⟩ := good
      have bad : a l.1 = !l.2 := by
        cases av : a l.1 <;> cases lb : l.2
        · exact (atTarget (av.trans lb.symm)).elim
        · rfl
        · rfl
        · exact (atTarget (av.trans lb.symm)).elim
      let b := translate d a
      have shift : (fun v => b v + a v) = d := by
        funext v
        unfold b translate
        cases d v <;> cases a v <;> rfl
      have law := (PortSymmetry.Repair.Homogeneous.translated s.1 a b affine).mpr
        (by rw [shift]; exact kern)
      have bit : b l.1 = l.2 := by
        change d l.1 + a l.1 = l.2
        rw [flip,bad]
        cases l.2 <;> rfl
      exact lift b law bit (ok a ((source_model s.2 l a).mpr ⟨bad,body⟩))

def inspect (s : State) : Option Bool :=
  if s.2.isEmpty then some (XORSAT.solve s.1) else RegionalFeedback.decideState s

theorem inspect_exact {s : State} {b : Bool} (hit : inspect s = some b) :
    b = true ↔ Satisfiable s := by
  unfold inspect at hit
  split at hit
  · rename_i empty
    injection hit with eq
    rw [← eq,XORSAT.solve_eq_true_iff]
    have no : s.2 = [] := List.isEmpty_iff.mp empty
    simp [Satisfiable,XORSAT.Satisfiable,no]
  · exact RegionalFeedback.decideState_exact hit

def tryMask (s : State) (l : Literal Nat) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then inspect (compile s l) else none

theorem tryMask_exact {s : State} {l : Literal Nat} {b : Bool} (hit : tryMask s l = some b) :
    b = true ↔ Uniform s l := by
  unfold tryMask at hit
  split at hit
  · rename_i h
    have width : ∀ r ∈ s.2,r.length ≤ 2 :=
      fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h r hr)
    exact (inspect_exact hit).trans (compile_exact width l)
  · contradiction

theorem affine_case_complete {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (affine : (compile s l).2 = []) : (tryMask s l).isSome = true := by
  have check : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true_eq.mpr (thin r hr)
  simp [tryMask,check,inspect,affine]

def select (s : State) : Option (Literal Nat) :=
  s.2.flatten.dedup.find? fun l => tryMask s l == some true

def reduce (s : State) : State :=
  (select s).elim s (PortSymmetry.Repair.pinAt s)

theorem reduce_exact (s : State) : Satisfiable (reduce s) ↔ Satisfiable s := by
  cases hit : select s with
  | none => simp [reduce,hit]
  | some l =>
    have yes : (tryMask s l == some true) = true :=
      List.find?_some (p := fun k => tryMask s k == some true) hit
    simpa only [reduce,hit,Option.elim_some] using pinAt_exact ((tryMask_exact (beq_iff_eq.mp yes)).mp rfl)

def decideState (s : State) : Option Bool :=
  PortSymmetry.Repair.decideState (reduce s)

theorem decideState_exact {s : State} {b : Bool} (hit : decideState s = some b) :
    b = true ↔ Satisfiable s :=
  (PortSymmetry.Repair.decideState_exact hit).trans (reduce_exact s)

#print axioms compile_exact
#print axioms nonlinear_mentions_fixed
#print axioms symmetric_is_uniform
#print axioms pinAt_exact
#print axioms tryMask_exact
#print axioms affine_case_complete
#print axioms decideState_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
