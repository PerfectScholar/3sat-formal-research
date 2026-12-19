import ResidualAffinePhaseMaskGramAlternationGuardedBoundary
import ResidualAffineFrameHullExact
import ResidualJointPhaseCover

/-! Test whether a union of binary boundary relations fills its affine hull. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Equations encSystem)
open AffineClauseVolume (deny deny_exact deny_poly)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1550000

abbrev Phases := List (CNF Nat)
abbrev Four := (CNF Nat × CNF Nat) × (CNF Nat × CNF Nat)

def Members (fs : Phases) (a : Assignment) : Prop := ∃ f ∈ fs, f.eval a = true

def Fills (fs : Phases) (H : Equations) : Prop := ∀ a, H.Holds a → Members fs a

abbrev Query := Equations × (Phases × Clause Nat)

def refutes (H : Equations) (r : Clause Nat) : Bool := !XORSAT.solve (deny r ++ H)

def scan : Nat → Query → Bool
  | 0, (H,_,seen) => refutes H seen
  | n+1, (H,fs,seen) => (fs.headD [[]]).all fun r => scan n (H,fs.tail,seen ++ r)

theorem scan_eq (n : Nat) (H : Equations) (fs : Phases) (seen : Clause Nat) :
    scan n (H,fs,seen) = (JointPhaseCover.disjunction n fs).all (fun r => refutes H (seen ++ r)) := by
  induction n generalizing fs seen with
  | zero => simp [scan,JointPhaseCover.disjunction]
  | succ n ih =>
    rw [scan,JointPhaseCover.disjunction]
    simp only [CrossingProjection.resolve,List.all_flatMap,List.all_map,Function.comp_def,ih,List.append_assoc]

def fills (fs : Phases) (H : Equations) : Bool := scan fs.length (H,fs,[])

theorem fills_exact (fs : Phases) (H : Equations) : fills fs H = true ↔ Fills fs H := by
  have models (a : Assignment) := JointPhaseCover.disjunction_eval fs.length fs le_rfl a
  have result : fills fs H = (JointPhaseCover.disjunction fs.length fs).all (refutes H) := by
    simp only [fills,scan_eq,List.nil_append]
  rw [result]
  constructor
  · intro accepted a base
    apply (models a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r mem
    cases h : r.eval a with
    | true => rfl
    | false =>
      have sat := (XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr ⟨(deny_exact ..).mpr h,base⟩⟩
      have no := List.all_eq_true.mp accepted r mem
      simp [refutes,sat] at no
  · intro yes
    apply List.all_eq_true.mpr
    intro r mem
    have refuse : XORSAT.solve (deny r ++ H) = false := by
      apply Bool.eq_false_iff.mpr
      intro live
      obtain ⟨a,on⟩ := (XORSAT.solve_eq_true_iff _).mp live
      obtain ⟨bad,base⟩ := (holds_append ..).mp on
      have h := (CNF.eval_eq_true_iff ..).mp ((models a).mpr (yes a base)) r mem
      exact Bool.noConfusion (h.symm.trans ((deny_exact ..).mp bad))
    simp [refutes,refuse]

def anchored (ports : List Nat) (f : CNF Nat) : CNF Nat :=
  f ++ ports.map fun v => [(v,false),(v,true)]

theorem anchored_eval (ports : List Nat) (f : CNF Nat) (a : Assignment) :
    (anchored ports f).eval a = true ↔ f.eval a = true := by
  have taut (v : Nat) : Clause.eval a [(v,false),(v,true)] = true := by
    cases h : a v <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
  have all : CNF.eval a (ports.map fun v => [(v,false),(v,true)]) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    exact taut v
  simp [anchored,CNF.eval_append,all]

theorem anchored_ports (ports : List Nat) (f : CNF Nat) : ports ⊆ (anchored ports f).vars := by
  intro v hv
  have row : [(v,false),(v,true)] ∈ anchored ports f :=
    List.mem_append_right _ (List.mem_map_of_mem hv)
  exact CNF.mem_vars.mpr ⟨_,row,false,List.mem_cons_self⟩

theorem anchored_scope {ports : List Nat} {f : CNF Nat} (inside : f.vars ⊆ ports) :
    (anchored ports f).vars ⊆ ports := by
  intro v hv
  obtain ⟨c,used,b,lit⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp used with body | pad
  · exact inside (CNF.mem_vars.mpr ⟨c,body,b,lit⟩)
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp pad
    have same : v = w := by
      rcases List.mem_cons.mp lit with h | h
      · exact congrArg Prod.fst h
      · exact congrArg Prod.fst (List.mem_singleton.mp h)
    exact same ▸ hw

theorem anchored_binary {f : CNF Nat} (thin : ∀ c ∈ f, c.length ≤ 2) (ports : List Nat) :
    ∀ c ∈ anchored ports f, c.length ≤ 2 := by
  intro c mem
  rcases List.mem_append.mp mem with body | pad
  · exact thin c body
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp pad
    rfl

def affinePhases (ports : List Nat) (fs : Phases) : List Equations :=
  fs.map fun f => AffineFrameConsequences.hull (anchored ports f)

def envelope (ports : List Nat) (fs : Phases) : Equations := merge (affinePhases ports fs)

def ScopedBinary (ports : List Nat) (fs : Phases) : Prop :=
  ∀ f ∈ fs, f.vars ⊆ ports ∧ ∀ c ∈ f, c.length ≤ 2

def Represents (ports : List Nat) (fs : Phases) (H : Equations) : Prop :=
  Support.Local ports H ∧ ∀ a, H.Holds a ↔ Members fs a

theorem envelope_contains {ports : List Nat} {fs : Phases} (shape : ScopedBinary ports fs) {a : Assignment}
    (live : Members fs a) : (envelope ports fs).Holds a := by
  obtain ⟨f,used,model⟩ := live
  have on := (anchored_eval ports f a).mpr model
  exact merge_contains (List.mem_map_of_mem used)
    (AffineFrameConsequences.hull_holds (anchored_binary (shape f used).2 ports) on)

theorem envelope_least {ports : List Nat} {fs : Phases} {H : Equations} (shape : ScopedBinary ports fs)
    (scope : Support.Local ports H) (valid : ∀ a, Members fs a → H.Holds a) : Nested H (envelope ports fs) := by
  apply merge_least (frames := affinePhases ports fs)
  intro F member a on e used
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp member
  exact (AffineFrameConsequences.hull_entails_exact (anchored_binary (shape f hf).2 ports) e
    (fun _ h => anchored_ports ports f (scope e used h))).mpr
    (fun w model => valid w ⟨f,hf,(anchored_eval ports f w).mp model⟩ e used) a on

theorem envelope_scope {ports : List Nat} {fs : Phases} (shape : ScopedBinary ports fs) :
    Support.Local ports (envelope ports fs) := by
  let ts := table (affinePhases ports fs)
  change Support.Local ports (Envelope.join ts)
  cases h : Support.hull ts with
  | none => simp [Envelope.join,h,Envelope.impossible,Support.Local]
  | some H =>
    intro e used v hv
    have hE : e ∈ H := by simpa [Envelope.join,h] using used
    have name := ((hull_shape h).1 e hE).subset hv
    obtain ⟨r,mem,rv⟩ := XORSAT.mem_labels.mp name
    obtain ⟨entry,member,hr⟩ := List.mem_flatMap.mp mem
    obtain ⟨F,inHull,rfl⟩ := List.mem_map.mp member
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp inHull
    exact anchored_scope (shape f hf).1 (AffineFrameConsequences.hull_scope _ hr rv)

theorem affine_exactness {ports : List Nat} {fs : Phases} (shape : ScopedBinary ports fs) :
    fills fs (envelope ports fs) = true ↔ ∃ H, Represents ports fs H := by
  rw [fills_exact]
  constructor
  · intro check
    exact ⟨envelope ports fs,envelope_scope shape,fun a => ⟨check a,envelope_contains shape⟩⟩
  · rintro ⟨H,scope,exactly⟩ a on
    have strongest := envelope_least shape scope fun b model => (exactly b).mpr model
    exact (exactly a).mp (strongest a on)

def phases (p : Four) : Phases := [p.1.1,p.1.2,p.2.1,p.2.2]

def check (p : Four × List Nat) : Option Equations :=
  let fs := phases p.1
  let H := envelope p.2 fs
  if fills fs H then some H else none

theorem check_complete {p : Four × List Nat} (shape : ScopedBinary p.2 (phases p.1)) :
    (check p).isSome = true ↔ ∃ H, Represents p.2 (phases p.1) H := by
  rw [← affine_exactness shape]
  change (if fills (phases p.1) (envelope p.2 (phases p.1)) then
    some (envelope p.2 (phases p.1)) else none).isSome = true ↔ _
  cases h : fills (phases p.1) (envelope p.2 (phases p.1)) <;> simp [h]

theorem check_exact {p : Four × List Nat} {H : Equations} (shape : ScopedBinary p.2 (phases p.1))
    (hit : check p = some H) : Represents p.2 (phases p.1) H := by
  change (if fills (phases p.1) (envelope p.2 (phases p.1)) then
    some (envelope p.2 (phases p.1)) else none) = some H at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact ⟨envelope_scope shape,fun _ => ⟨(fills_exact ..).mp (by assumption) _,envelope_contains shape⟩⟩
  · contradiction

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover
