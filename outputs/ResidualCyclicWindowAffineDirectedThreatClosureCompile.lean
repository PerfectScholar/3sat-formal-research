import ResidualCyclicWindowAffineDirectedThreatClosure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable pin_holds)
open CanonicalResidual.PinSummary.ExteriorScope
open PortSymmetry (scope translate get moveWord words words_complete)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

private theorem augmented_source {s : State} {l : Literal Nat} {a : Nat → Bool}
    (inside : (augmented s l).eval a = true) : (source s.2 l).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp (augmented_original inside) r (List.mem_append_left _ hr)

def catalogueAgainst (s : State) (l : Literal Nat) (f : CNF Nat) : List Entry :=
  let o := GuardImplicationTable.build f
  (PortSymmetry.Repair.retained s.2 l).dedup.map fun r => (scope r,rowTable o r)

def compileAgainst (s : State) (l : Literal Nat) (f : CNF Nat) : State :=
  let reports := (catalogueAgainst s l f).map emit
  (AffineClauseLearning.pin (l.1,true) ::
    (PortSymmetry.Repair.Homogeneous.directions s.1 ++ reports.flatMap Prod.fst),
    reports.flatMap Prod.snd)

def OnFrame (s : State) (l : Literal Nat) (f : CNF Nat) : Prop :=
  ∃ d : Nat → Bool,d l.1 = true ∧
    (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
    ∀ a,f.eval a = true → s.2.eval (translate d a) = true

theorem catalogue_against_mem {s : State} {l : Literal Nat} {f : CNF Nat} {p : Entry} :
    p ∈ catalogueAgainst s l f ↔
      ∃ r ∈ PortSymmetry.Repair.retained s.2 l,
        p = (scope r,rowTable (GuardImplicationTable.build f) r) := by
  simp only [catalogueAgainst,List.mem_map,List.mem_dedup,eq_comm]

theorem compile_against_exact {s : State} {l : Literal Nat} {f : CNF Nat}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (binary : ∀ r ∈ f,r.length ≤ 2)
    (keeps : ∀ a,f.eval a = true → (source s.2 l).eval a = true) :
    Satisfiable (compileAgainst s l f) ↔ OnFrame s l f := by
  have ready (d : Nat → Bool) :
      ((compileAgainst s l f).1.Holds d ∧ (compileAgainst s l f).2.eval d = true) ↔
        d l.1 = true ∧ (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d ∧
          ∀ p ∈ catalogueAgainst s l f,get p.2 (PortSymmetry.read p.1 d) = true := by
    simp only [compileAgainst,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,pin_holds,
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
    · have old := ((source_model s.2 l a).mp (keeps a model)).1
      refine (Clause.eval_eq_true_iff ..).mpr ⟨l,contains,?_⟩
      change d l.1 + a l.1 = l.2
      rw [bit,old]
      cases l.2 <;> rfl
    · have hit := ok _ (catalogue_against_mem.mpr ⟨r,PortSymmetry.Repair.retained_mem.mpr ⟨hr,contains⟩,rfl⟩)
      exact (rowTable_exact binary (thin r hr) d).mp hit a model
  · rintro ⟨d,bit,kern,rule⟩
    refine ⟨d,(ready d).mpr ⟨bit,kern,fun p hp => ?_⟩⟩
    obtain ⟨r,hr,rfl⟩ := catalogue_against_mem.mp hp
    have original := (PortSymmetry.Repair.retained_mem.mp hr).1
    exact (rowTable_exact binary (thin r original) d).mpr
      (fun a model => (CNF.eval_eq_true_iff ..).mp (rule a model) r original)

theorem compile_against_width (s : State) (l : Literal Nat) (f : CNF Nat) :
    ∀ r ∈ (compileAgainst s l f).2,r.length ≤ 2 := by
  intro r hr
  obtain ⟨u,used,use⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  exact residual_binary p r use

def catalogue (s : State) (l : Literal Nat) : List Entry := catalogueAgainst s l (augmented s l)

def compile (s : State) (l : Literal Nat) : State := compileAgainst s l (augmented s l)

def OnAugmented (s : State) (l : Literal Nat) : Prop := OnFrame s l (augmented s l)

theorem catalogue_mem {s : State} {l : Literal Nat} {p : Entry} :
    p ∈ catalogue s l ↔
      ∃ r ∈ PortSymmetry.Repair.retained s.2 l,
        p = (scope r,rowTable (GuardImplicationTable.build (augmented s l)) r) := catalogue_against_mem

theorem compile_exact {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    Satisfiable (compile s l) ↔ OnAugmented s l :=
  compile_against_exact thin (augmented_width thin l) (fun _ => augmented_source)

theorem compile_width (s : State) (l : Literal Nat) :
    ∀ r ∈ (compile s l).2,r.length ≤ 2 := compile_against_width s l (augmented s l)

theorem on_joint {s : State} {l : Literal Nat} (proof : OnAugmented s l) : SourceEnvelope.OnJoint s l := by
  obtain ⟨d,flip,hom,rule⟩ := proof
  exact ⟨d,flip,hom,fun a board frame => rule a (augmented_contains board frame)⟩

theorem of_old {s : State} {l : Literal Nat} (proof : SourceEnvelope.OnEnvelope s l) : OnAugmented s l := by
  obtain ⟨d,flip,hom,rule⟩ := proof
  exact ⟨d,flip,hom,fun a model => rule a (augmented_original model)⟩

theorem of_local_lifts {s : State} {l : Literal Nat} {f : CNF Nat}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (keeps : ∀ a,f.eval a = true → (source s.2 l).eval a = true)
    (lift : ∀ c ∈ threats s l, ∀ a,f.eval a = true → c.eval a = false →
      ∃ b,s.1.Holds b ∧ (source s.2 l).eval b = true ∧ c.eval b = false)
    (proof : SourceEnvelope.OnJoint s l) : OnFrame s l f := by
  obtain ⟨d,flip,hom,rule⟩ := proof
  refine ⟨d,flip,hom,fun a model => (CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  by_cases carries : l ∈ r
  · refine (Clause.eval_eq_true_iff ..).mpr ⟨l,carries,?_⟩
    have old := ((source_model s.2 l a).mp (keeps a model)).1
    change d l.1 + a l.1 = l.2
    rw [flip,old]
    cases l.2 <;> rfl
  · apply Bool.eq_true_of_not_eq_false
    intro fails
    by_cases empty : r = []
    · subst r
      have inBank : ([] : Clause Nat) ∈ threats s l := threatened hr carries [] (by simp [readings])
      obtain ⟨b,board,body,_⟩ := lift _ inBank a model rfl
      exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp (rule b board body) [] hr)
    · let key := moveWord (forbidden r) (PortSymmetry.read (scope r) d)
      have absent : r.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
      have reads : denyWord (scope r) key ∈ readings r := by
        simp only [readings,absent,Bool.false_eq_true,ite_false]
        exact List.mem_map_of_mem (words_complete key)
      have inBank := threatened hr carries _ reads
      have badIff (b : Nat → Bool) :
          r.eval (translate d b) = false ↔ (denyWord (scope r) key).eval b = false := by
        rw [forbidden_exact (thin r hr) empty,read_translate,denyWord_eval]
        dsimp only [key]
        exact ⟨fun h => by rw [← h,move_cancel],fun h => by rw [h,move_cancel]⟩
      obtain ⟨b,board,body,reading⟩ := lift _ inBank a model ((badIff a).mp fails)
      exact Bool.false_ne_true (((badIff b).mpr reading).symm.trans
        ((CNF.eval_eq_true_iff ..).mp (rule b board body) r hr))

theorem of_complete {s : State} {l : Literal Nat} (thin : ∀ r ∈ s.2,r.length ≤ 2)
    (complete : Complete s l) (proof : SourceEnvelope.OnJoint s l) : OnAugmented s l :=
  of_local_lifts thin (fun _ => augmented_source)
    (fun _ used _ => threatened_lift complete used) proof

theorem of_narrow_source {s : State} {l : Literal Nat} {g : XORSAT.System}
    (checked : AffineWidthTwo.replace (SourceEnvelope.background s l) = some g)
    (proof : SourceEnvelope.OnJoint s l) : OnAugmented s l :=
  of_old (SourceEnvelope.envelope_of_joint checked proof)

theorem joint_exact_of_complete {s : State} {l : Literal Nat}
    (thin : ∀ r ∈ s.2,r.length ≤ 2) (complete : Complete s l) :
    Satisfiable (compile s l) ↔ SourceEnvelope.OnJoint s l :=
  (compile_exact thin l).trans ⟨on_joint,of_complete thin complete⟩

def mask (s : State) (l : Literal Nat) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then ShortRepair.decideState (compile s l) else none

theorem mask_exact {s : State} {l : Literal Nat} {b : Bool} (hit : mask s l = some b) :
    b = true ↔ OnAugmented s l := by
  by_cases narrow : s.2.all AffineBinaryAbsorption.binary = true
  · have yes : ∀ r ∈ s.2,r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr)
    have found : ShortRepair.decideState (compile s l) = some b := by simpa [mask,narrow] using hit
    exact (ShortRepair.decideState_exact found).trans (compile_exact yes l)
  · simp [mask,narrow] at hit

theorem mask_certifies {s : State} {l : Literal Nat} (hit : mask s l = some true) :
    SourceEnvelope.OnJoint s l := on_joint ((mask_exact hit).mp rfl)

#print axioms compile_exact
#print axioms of_old
#print axioms joint_exact_of_complete
#print axioms mask_certifies

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure
