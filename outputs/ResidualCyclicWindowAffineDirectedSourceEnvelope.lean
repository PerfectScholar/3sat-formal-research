import ResidualCyclicWindowAffineDirectedShortRepairSolver
import ResidualAffineFrameFeedbackNative

/-! The opposite branch supplies a binary envelope for the sources of a repair.
The original mixed state still governs the direction and the target. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable pin_holds cons_holds)
open CanonicalResidual.PinSummary.ExteriorScope
open PortSymmetry (scope translate get)

set_option maxHeartbeats 3000000
set_option maxRecDepth 17700

def background (s : State) (l : Literal Nat) : XORSAT.System :=
  ShortRepair.project (AffineFrameFeedback.enrich (s.1,source s.2 l))

def envelope (s : State) (l : Literal Nat) : CNF Nat :=
  source s.2 l ++ AffineWidthTwo.asCNF (AffineWidthTwo.consequences (background s l))

theorem envelope_width {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    ∀ r ∈ envelope s l,r.length ≤ 2 := by
  intro r hr
  exact (List.mem_append.mp hr).elim (source_width thin l r) (AffineWidthTwo.asCNF_width _ r)

theorem envelope_contains {s : State} {l : Literal Nat} {a : Nat → Bool}
    (affine : s.1.Holds a) (ordinary : (source s.2 l).eval a = true) :
    (envelope s l).eval a = true := by
  have both := (AffineFrameFeedback.enrich_exact (s.1,source s.2 l) a).mpr ⟨affine,ordinary⟩
  have board : (background s l).Holds a := ShortRepair.project_models both.1
  have links := (AffineWidthTwo.asCNF_exact (AffineWidthTwo.consequences_narrow _) a).mpr
    (AffineWidthTwo.consequences_sound board)
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (List.mem_append.mp hr).elim ((CNF.eval_eq_true_iff ..).mp ordinary r)
      ((CNF.eval_eq_true_iff ..).mp links r)

theorem envelope_lifts {s : State} {l : Literal Nat} {a : Nat → Bool} {g : XORSAT.System}
    (checked : AffineWidthTwo.replace (background s l) = some g)
    (inside : (envelope s l).eval a = true) :
    ∃ b, s.1.Holds b ∧ (source s.2 l).eval b = true ∧ ∀ v ∈ s.2.vars,b v = a v := by
  obtain ⟨repr_,equiv⟩ := (AffineWidthTwo.replace_spec _ _).mp checked
  have frame : (source s.2 l).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp inside r (List.mem_append_left _ hr)
  have links : (AffineWidthTwo.asCNF (AffineWidthTwo.consequences (background s l))).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp inside r (List.mem_append_right _ hr)
  have base : (background s l).Holds a :=
    (equiv a).mpr (repr_.symm ▸ (AffineWidthTwo.asCNF_exact (AffineWidthTwo.consequences_narrow _) a).mp links)
  let q := AffineFrameFeedback.enrich (s.1,source s.2 l)
  obtain ⟨b,agree,board⟩ := (AffineRows.project_exact q.1 (ShortRepair.hidden q) a).mp base
  have onSource (v : Nat) (hv : v ∈ (source s.2 l).vars) : b v = a v :=
    agree v (ShortRepair.visible_outside (s := q) hv)
  have body := (CNF.eval_congr onSource).trans frame
  have old := (AffineFrameFeedback.enrich_exact (s.1,source s.2 l) b).mp ⟨board,body⟩
  refine ⟨b,old.1,old.2,fun v hv => onSource v ?_⟩
  obtain ⟨r,hr,p,hp⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,List.mem_cons_of_mem _ hr,p,hp⟩

def catalogueFor (s : State) (l : Literal Nat) : List Entry :=
  let o := GuardImplicationTable.build (envelope s l)
  (PortSymmetry.Repair.retained s.2 l).dedup.map fun r => (scope r,rowTable o r)

def compileFor (s : State) (l : Literal Nat) : State :=
  let reports := (catalogueFor s l).map emit
  (AffineClauseLearning.pin (l.1,true) ::
    (PortSymmetry.Repair.Homogeneous.directions s.1 ++ reports.flatMap Prod.fst),
    reports.flatMap Prod.snd)

def OnEnvelope (s : State) (l : Literal Nat) : Prop :=
  ∃ d : Nat → Bool,d l.1 = true ∧
    (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
    ∀ a,(envelope s l).eval a = true → s.2.eval (translate d a) = true

def OnJoint (s : State) (l : Literal Nat) : Prop :=
  ∃ d : Nat → Bool,d l.1 = true ∧
    (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
    ∀ a,s.1.Holds a → (source s.2 l).eval a = true → s.2.eval (translate d a) = true

theorem catalogue_for_mem {s : State} {l : Literal Nat} {p : Entry} :
    p ∈ catalogueFor s l ↔
      ∃ r ∈ PortSymmetry.Repair.retained s.2 l,
        p = (scope r,rowTable (GuardImplicationTable.build (envelope s l)) r) := by
  simp only [catalogueFor,List.mem_map,List.mem_dedup,eq_comm]

theorem compile_for_exact {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    Satisfiable (compileFor s l) ↔ OnEnvelope s l := by
  have ready (d : Nat → Bool) :
      ((compileFor s l).1.Holds d ∧ (compileFor s l).2.eval d = true) ↔
        d l.1 = true ∧ (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
          ∀ p ∈ catalogueFor s l,get p.2 (PortSymmetry.read p.1 d) = true := by
    simp only [compileFor,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,pin_holds,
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
    · have inSource : (source s.2 l).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr fun c hc =>
          (CNF.eval_eq_true_iff ..).mp model c (List.mem_append_left _ hc)
      have old := ((source_model s.2 l a).mp inSource).1
      refine (Clause.eval_eq_true_iff ..).mpr ⟨l,contains,?_⟩
      change d l.1 + a l.1 = l.2
      rw [bit,old]
      cases l.2 <;> rfl
    · have hit := ok _ (catalogue_for_mem.mpr ⟨r,PortSymmetry.Repair.retained_mem.mpr ⟨hr,contains⟩,rfl⟩)
      exact (rowTable_exact (envelope_width thin l) (thin r hr) d).mp hit a model
  · rintro ⟨d,bit,kern,rule⟩
    refine ⟨d,(ready d).mpr ⟨bit,kern,fun p hp => ?_⟩⟩
    obtain ⟨r,hr,rfl⟩ := catalogue_for_mem.mp hp
    have original := (PortSymmetry.Repair.retained_mem.mp hr).1
    exact (rowTable_exact (envelope_width thin l) (thin r original) d).mpr
      (fun a model => (CNF.eval_eq_true_iff ..).mp (rule a model) r original)

theorem compile_for_width (s : State) (l : Literal Nat) :
    ∀ r ∈ (compileFor s l).2,r.length ≤ 2 := by
  intro r hr
  obtain ⟨u,used,use⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  exact residual_binary p r use

theorem joint_of_envelope {s : State} {l : Literal Nat} (h : OnEnvelope s l) : OnJoint s l := by
  obtain ⟨d,bit,hom,rule⟩ := h
  exact ⟨d,bit,hom,fun a box frame => rule a (envelope_contains box frame)⟩

theorem envelope_of_joint {s : State} {l : Literal Nat} {g : XORSAT.System}
    (checked : AffineWidthTwo.replace (background s l) = some g)
    (h : OnJoint s l) : OnEnvelope s l := by
  obtain ⟨d,bit,hom,rule⟩ := h
  refine ⟨d,bit,hom,fun a body => ?_⟩
  obtain ⟨b,box,frame,agree⟩ := envelope_lifts checked body
  exact (CNF.eval_congr (fun v hv => congrArg (d v + ·) (agree v hv))).symm.trans (rule b box frame)

theorem joint_exact {s : State} {l : Literal Nat} {g : XORSAT.System}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (checked : AffineWidthTwo.replace (background s l) = some g) :
    Satisfiable (compileFor s l) ↔ OnJoint s l :=
  (compile_for_exact thin l).trans ⟨joint_of_envelope,envelope_of_joint checked⟩

theorem fix_joint {s : State} {l : Literal Nat} (h : OnJoint s l) :
    Satisfiable (ShortRepair.fix s l) ↔ Satisfiable s := by
  constructor
  · intro haveFix
    obtain ⟨a,_,box,body⟩ := (ShortRepair.fixed_models s l).mp haveFix
    exact ⟨a,box,body⟩
  · rintro ⟨a,box,body⟩
    apply (ShortRepair.fixed_models s l).mpr
    by_cases on : a l.1 = l.2
    · exact ⟨a,on,box,body⟩
    have off : a l.1 = !l.2 := by
      cases ha : a l.1 <;> cases hb : l.2 <;> simp_all
    obtain ⟨d,bits,direction,law⟩ := h
    let b := translate d a
    have cancel : (fun v => b v + a v) = d := by
      funext v
      change (d v + a v) + a v = d v
      cases d v <;> cases a v <;> rfl
    have affine := (PortSymmetry.Repair.Homogeneous.translated _ a b box).mpr (cancel.symm ▸ direction)
    have pin : b l.1 = l.2 := by
      change d l.1 + a l.1 = l.2
      rw [bits,off]
      cases l.2 <;> rfl
    exact ⟨b,pin,affine,law a box ((source_model s.2 l a).mpr ⟨off,body⟩)⟩

def mask (s : State) (l : Literal Nat) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then ShortRepair.decideState (compileFor s l) else none

private theorem mask_unwrap {s : State} {l : Literal Nat} {b : Bool} (hit : mask s l = some b) :
    (∀ r ∈ s.2,r.length ≤ 2) ∧ ShortRepair.decideState (compileFor s l) = some b := by
  by_cases narrow : s.2.all AffineBinaryAbsorption.binary = true
  · exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr),by simpa [mask,narrow] using hit⟩
  · simp [mask,narrow] at hit

theorem mask_certifies {s : State} {l : Literal Nat} (hit : mask s l = some true) : OnJoint s l := by
  obtain ⟨thin,found⟩ := mask_unwrap hit
  exact joint_of_envelope ((compile_for_exact thin l).mp ((ShortRepair.decideState_exact found).mp rfl))

theorem mask_exact_of_narrow {s : State} {l : Literal Nat} {g : XORSAT.System} {b : Bool}
    (checked : AffineWidthTwo.replace (background s l) = some g) (hit : mask s l = some b) :
    b = true ↔ OnJoint s l := by
  obtain ⟨thin,found⟩ := mask_unwrap hit
  exact (ShortRepair.decideState_exact found).trans (joint_exact thin checked)

#print axioms envelope_contains
#print axioms compile_for_exact
#print axioms joint_exact
#print axioms fix_joint
#print axioms mask_exact_of_narrow

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope
