import ResidualImplicationSyndromeGroundedScaffoldNative
import ResidualAffineBoundarySyndromeRepairNative
import ResidualAffineProjectedJointHull

/-! Characterize translations preserving an entire binary CNF from its implied pair relations. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle)
open AffineRelativeBasis (holds_append)
open FlipNormalization (xor Stabilizes)

namespace Repair
export CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair
  (relax relax_exact relax_poly)
end Repair

namespace Joint
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull (attempt attempt_exact attempt_poly)
end Joint

namespace Frame
export CanonicalResidual.BinaryFrameMonomials.SharedProjection (trim trim_sat trim_width trim_poly)
end Frame

abbrev Scope := Nat × Nat
abbrev Bits := Bool × Bool
abbrev Table := Bits × Bits

set_option maxHeartbeats 2000000
set_option maxRecDepth 15500

def scope (r : Clause Nat) : Scope :=
  let l := r.headD (0,false)
  (l.1,(r.tail.headD l).1)

def value (s : Scope) (a : Nat → Bool) : Bits := (a s.1,a s.2)

def read (t : Table) (w : Bits) : Bool :=
  let row := if w.1 then t.2 else t.1
  if w.2 then row.2 else row.1

def viable (o : Oracle) (s : Scope) (w : Bits) : Bool :=
  ProjectedPins.Shared.check o [(s.1,w.1),(s.2,w.2)]

def table (o : Oracle) (s : Scope) : Table :=
  ((viable o s (false,false),viable o s (false,true)),
   (viable o s (true,false),viable o s (true,true)))

theorem table_exact {f : CNF Nat} (thin : ProjectedPins.Binary f) (s : Scope) (w : Bits) :
    read (table (GuardImplicationTable.build f) s) w = true ↔
      ∃ a, f.eval a = true ∧ value s a = w := by
  have lookup : read (table (GuardImplicationTable.build f) s) w =
      viable (GuardImplicationTable.build f) s w := by
    obtain ⟨x,y⟩ := w
    cases x <;> cases y <;> rfl
  rw [lookup,viable,ProjectedPins.Shared.pairwise_extend thin,ProjectedPins.viable_exact thin]
  obtain ⟨x,y⟩ := w
  simp [value]

def shift (p m : Bits) : Bits := (p.1 ^^ m.1,p.2 ^^ m.2)

theorem shift_twice (w m : Bits) : shift (shift w m) m = w := by
  obtain ⟨a,b⟩ := w
  obtain ⟨x,y⟩ := m
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

def horizontal (t : Table) : Bool := (t.1.1 == t.2.1) && (t.1.2 == t.2.2)
def vertical (t : Table) : Bool := (t.1.1 == t.1.2) && (t.2.1 == t.2.2)
def diagonal (t : Table) : Bool := (t.1.1 == t.2.2) && (t.1.2 == t.2.1)

def fixFirst (t : Table) : Bool := !(horizontal t || diagonal t)
def fixSecond (t : Table) : Bool := !(vertical t || diagonal t)
def tie (t : Table) : Bool := !(horizontal t || vertical t)

private theorem local_rigidity : ∀ (t : Table) (m : Bits),
    (∀ w, read t (shift w m) = read t w) ↔
      (fixFirst t = true → m.1 = false) ∧ (fixSecond t = true → m.2 = false) ∧
      (tie t = true → (m.1 ^^ m.2) = false) := by decide +kernel

def rowsAt (s : Scope) (t : Table) : XORSAT.System :=
  (if fixFirst t then [⟨[s.1],false⟩] else []) ++
  (if fixSecond t then [⟨[s.2],false⟩] else []) ++
  (if tie t then [⟨[s.1,s.2],false⟩] else [])

def localRows (o : Oracle) (s : Scope) : XORSAT.System := rowsAt s (table o s)

theorem rowsAt_exact (s : Scope) (t : Table) (m : Nat → Bool) :
    (rowsAt s t).Holds m ↔ ∀ w, read t (shift w (value s m)) = read t w := by
  rw [local_rigidity]
  have addRow (e : AffineEquation Nat) (test : Bool) :
      (AffineSystem.Holds (if test then [e] else []) m) ↔ (test = true → e.Holds m) := by
    cases test <;> simp [AffineSystem.Holds]
  simp only [rowsAt,holds_append,addRow,AffineEquation.Holds,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Bool.add_eq_xor,value,and_assoc]

theorem local_exact (o : Oracle) (s : Scope) (m : Nat → Bool) :
    (localRows o s).Holds m ↔ ∀ w, read (table o s) (shift w (value s m)) = read (table o s) w :=
  rowsAt_exact s (table o s) m

def scopes (f : CNF Nat) : List Scope := (f.map scope).dedup

theorem scopes_length (f : CNF Nat) : (scopes f).length ≤ f.length :=
  (List.dedup_sublist _).length_le.trans (by simp)

def directions (f : CNF Nat) : XORSAT.System :=
  let o := GuardImplicationTable.build f
  (scopes f).flatMap (localRows o)

theorem clause_congr {r : Clause Nat} (thin : r.length ≤ 2)
    {a b : Nat → Bool} (equal : value (scope r) a = value (scope r) b) :
    r.eval a = r.eval b := by
  rcases r with _ | ⟨l,t⟩
  · rfl
  rcases t with _ | ⟨k,rest⟩
  · have h : a l.1 = b l.1 := congrArg Prod.fst equal
    simp [Clause.eval_cons,Literal.eval,h]
  · have er : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at thin; omega)
    subst rest
    have h : a l.1 = b l.1 := congrArg Prod.fst equal
    have j : a k.1 = b k.1 := congrArg Prod.snd equal
    simp [Clause.eval_cons,Literal.eval,h,j]

theorem directions_exact {f : CNF Nat} (thin : ProjectedPins.Binary f) (m : Nat → Bool) :
    (directions f).Holds m ↔ Stabilizes (fun a => f.eval a = true) m := by
  let o := GuardImplicationTable.build f
  have localLaw : (directions f).Holds m ↔ ∀ s ∈ scopes f,
      ∀ w, read (table o s) (shift w (value s m)) = read (table o s) w := by
    simp only [directions,AffineSystem.Holds,List.forall_mem_flatMap]
    exact forall_congr' fun s => forall_congr' fun _ => local_exact o s m
  rw [localLaw]
  constructor
  · intro known
    have forward (a : Nat → Bool) (model : f.eval a = true) : f.eval (xor a m) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      let s := scope r
      have present : s ∈ scopes f := List.mem_dedup.mpr (List.mem_map_of_mem hr)
      have ok := (table_exact thin s (value s a)).mpr ⟨a,model,rfl⟩
      have shifted : read (table o s) (value s (xor a m)) = true :=
        (known s present (value s a)).trans ok
      obtain ⟨w,hw,eq⟩ := (table_exact thin s _).mp shifted
      exact (clause_congr (thin r hr) eq.symm).trans ((CNF.eval_eq_true_iff ..).mp hw r hr)
    intro a
    constructor
    · exact forward a
    · intro model
      have same : xor (xor a m) m = a := by
        funext v
        simp [FlipNormalization.xor]
      exact same ▸ forward (xor a m) model
  · intro symm s _ w
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨a,model,eq⟩ := (table_exact thin s _).mp h
      apply (table_exact thin s _).mpr
      refine ⟨xor a m,(symm a).mp model,?_⟩
      change shift (value s a) (value s m) = w
      rw [eq,shift_twice]
    · intro h
      obtain ⟨a,model,eq⟩ := (table_exact thin s _).mp h
      apply (table_exact thin s _).mpr
      refine ⟨xor a m,(symm a).mp model,?_⟩
      change shift (value s a) (value s m) = shift w (value s m)
      rw [eq]

def quotient (q : Query) : Query := (Repair.relax q.1 (directions q.2),q.2)

theorem quotient_model {q : Query} (thin : ProjectedPins.Binary q.2) (a : Nat → Bool) :
    (quotient q).1.Holds a ↔ ∃ m, Stabilizes (fun w => q.2.eval w = true) m ∧ q.1.Holds (xor a m) := by
  exact (Repair.relax_exact _ _ a).trans (exists_congr fun m =>
    and_congr (directions_exact thin m) Iff.rfl)

private theorem sum_xor (vs : List Nat) (a m : Nat → Bool) :
    ((vs.map (xor a m)).sum : Bool) = (vs.map a).sum + (vs.map m).sum := by
  change ((vs.map (fun v => a v + m v)).sum : Bool) = (vs.map a).sum + (vs.map m).sum
  rw [List.sum_map_add]

private theorem toggle_resolves : ∀ x y : Bool, x ≠ y → x + true = y := by
  decide +kernel

theorem single_equation {f : CNF Nat} (thin : ProjectedPins.Binary f)
    (e : AffineEquation Nat) (a : Nat → Bool) :
    (quotient ([e],f)).1.Holds a ↔ e.Holds a ∨
      ∃ m, Stabilizes (fun w => f.eval w = true) m ∧ ((e.vars.map m).sum : Bool) = true := by
  rw [quotient_model thin a]
  simp only [AffineSystem.Holds,List.forall_mem_singleton]
  constructor
  · rintro ⟨m,preserves,fit⟩
    by_cases odd : ((e.vars.map m).sum : Bool) = true
    · exact Or.inr ⟨m,preserves,odd⟩
    · left
      have even := Bool.eq_false_iff.mpr odd
      simpa [AffineEquation.Holds,sum_xor,even,Bool.add_eq_xor] using fit
  · intro yes
    by_cases fit : e.Holds a
    · refine ⟨fun _ => false,FlipNormalization.zeroStabilizes _,?_⟩
      have same : xor a (fun _ => false) = a := by funext v; simp [FlipNormalization.xor]
      rwa [same]
    · obtain ⟨m,preserves,odd⟩ := yes.resolve_left fit
      refine ⟨m,preserves,?_⟩
      change ((e.vars.map (xor a m)).sum : Bool) = e.rhs
      rw [sum_xor,odd]
      exact toggle_resolves _ _ fit

theorem quotient_exact {q : Query} (thin : ProjectedPins.Binary q.2) :
    Satisfiable (quotient q) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,aff,model⟩
    obtain ⟨m,preserves,fit⟩ := (quotient_model thin a).mp aff
    exact ⟨xor a m,fit,(preserves a).mp model⟩
  · rintro ⟨a,aff,model⟩
    refine ⟨a,(quotient_model thin a).mpr ?_,model⟩
    refine ⟨(fun _ => false),FlipNormalization.zeroStabilizes _,?_⟩
    have same : xor a (fun _ => false) = a := by funext v; simp [FlipNormalization.xor]
    rwa [same]

def framed (q : Query) : Query :=
  let bound := XORSAT.labels q.1
  if q.2.distinctVars.all bound.contains then q else Frame.trim q

theorem framed_exact {q : Query} (thin : ProjectedPins.Binary q.2) :
    ProjectedPins.Binary (framed q).2 ∧ (Satisfiable (framed q) ↔ Satisfiable q) := by
  by_cases covered : q.2.distinctVars.all (XORSAT.labels q.1).contains = true
  · simpa only [framed,covered,ite_true] using And.intro thin (Iff.rfl (a := Satisfiable q))
  · simpa [framed,covered] using And.intro (Frame.trim_width q) (Frame.trim_sat thin)

def reduce (q : Query) : Query := quotient (framed q)

theorem reduce_exact {q : Query} (thin : ProjectedPins.Binary q.2) :
    Satisfiable (reduce q) ↔ Satisfiable q :=
  (quotient_exact (framed_exact thin).1).trans (framed_exact thin).2

def attempt (k : Nat) (q : Query) : Option Bool :=
  if q.2.all AffineBinaryAbsorption.binary then
    let rest := reduce q
    (Joint.attempt rest).orElse fun _ => Partition.solve k rest
  else none

theorem attempt_exact {k : Nat} {q : Query} {b : Bool} (hit : attempt k q = some b) :
    b = true ↔ Satisfiable q := by
  by_cases width : q.2.all AffineBinaryAbsorption.binary = true
  · have thin : ProjectedPins.Binary q.2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp width r hr)
    have localLaw : b = true ↔ Satisfiable (reduce q) := by
      cases h : Joint.attempt (reduce q) with
      | none => exact Partition.solve_exact (by simpa [attempt,width,h] using hit)
      | some c =>
        have same : c = b := by simpa [attempt,width,h] using hit
        subst b
        exact Joint.attempt_exact h
    exact localLaw.trans (reduce_exact thin)
  · simp [attempt,width] at hit

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k (Grounded.prepareCNF f)).orElse fun _ => Grounded.decideCNF k cap f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases current : attempt k (Grounded.prepareCNF f) with
  | none => exact Grounded.decideCNF_exact (by simpa [decideCNF,current] using hit)
  | some c =>
    have same : c = b := by simpa [decideCNF,current] using hit
    subst b
    exact (attempt_exact current).trans (Grounded.prepareCNF_exact f)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Grounded.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases current : attempt k (Grounded.prepareCNF f) with
  | none => simp [decideCNF,current,old]
  | some c =>
    have expects := ((attempt_exact current).trans (Grounded.prepareCNF_exact f)).trans
      (Grounded.decideCNF_exact old).symm
    have same : c = b := by cases c <;> cases b <;> simp_all
    simp [decideCNF,current,same]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
