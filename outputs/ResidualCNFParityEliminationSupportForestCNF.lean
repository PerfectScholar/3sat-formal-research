import ResidualCNFParityEliminationSupportForest
import Mathlib.Data.Nat.Pairing

/-! Use an ordinary Boolean variable for each distinct short parity support. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest

open Cslib.Logic.PL

def edgeOf : List Nat → Option Edge
  | [v] => some (0,v+1)
  | [u,v] => some (min u v+1,max u v+1)
  | _ => none

def edgeId (e : Edge) : Nat := Nat.pair e.1 e.2

def constantTrue (l : ParityLiteral) : Bool := l.1.isEmpty && !l.2

def activeRows (f : ParityCNF) : ParityCNF := f.filter fun r => !(r.any constantTrue)

def supportEdges (f : ParityCNF) : List Edge :=
  ((activeRows f).flatten.flatMap fun l => (edgeOf l.1).toList).dedup

def emitLiteral (l : ParityLiteral) : List (Literal Nat) :=
  match edgeOf l.1 with
  | none => []
  | some e => [(edgeId e,l.2)]

def toTwoCNF (f : ParityCNF) : CNF Nat := (activeRows f).map (List.flatMap emitLiteral)

theorem edgeOf_value {names : List Nat} {e : Edge} (found : edgeOf names = some e) (a : Potential) :
    edgeBit (ground a) e = evalSupport names a := by
  match names with
  | [v] =>
    have key : (0,v+1) = e := Option.some.inj found
    subst e
    simp [edgeBit,ground,evalSupport]
  | [u,v] =>
    have key : (min u v+1,max u v+1) = e := Option.some.inj found
    subst e
    rcases le_total u v with order | order
    · simp [edgeBit,ground,evalSupport,min_eq_left order,max_eq_right order,Bool.add_eq_xor]
    · simp [edgeBit,ground,evalSupport,min_eq_right order,max_eq_left order,Bool.add_eq_xor,Bool.xor_comm]
  | [] | _::_::_::_ => simp [edgeOf] at found

private theorem edgeOf_none {s : List Nat} (small : s.length ≤ 2) (found : edgeOf s = none) : s = [] := by
  match s with
  | [] => rfl
  | [_] | [_,_] => simp [edgeOf] at found
  | _::_::_::_ => simp at small

theorem mem_edges {f : ParityCNF} {r : List ParityLiteral} (incl : r ∈ activeRows f)
    {l : ParityLiteral} (lit : l ∈ r) {e : Edge} (found : edgeOf l.1 = some e) : e ∈ supportEdges f :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨l,List.mem_flatten.mpr ⟨r,incl,lit⟩,by simp [found]⟩)

theorem supportEdges_nodup (f : ParityCNF) : (supportEdges f).Nodup := List.nodup_dedup _

theorem active_eval (f : ParityCNF) (a : Potential) : parityEval (activeRows f) a = parityEval f a := by
  apply Bool.eq_iff_iff.mpr
  simp only [parityEval,List.all_eq_true]
  constructor
  · intro sat r used
    by_cases drop : r.any constantTrue = true
    · obtain ⟨l,seen,yes⟩ := List.any_eq_true.mp drop
      refine List.any_eq_true.mpr ⟨l,seen,?_⟩
      have small : l.1 = [] ∧ l.2 = false := by simpa [constantTrue,Bool.and_eq_true] using yes
      rw [small.1,small.2]
      rfl
    · exact sat r (by simp [activeRows,used,drop])
  · intro sat r used
    exact sat r (List.mem_filter.mp used).1

private theorem row_exact {f : ParityCNF} (shape : Shape f) {r : List ParityLiteral} (hr : r ∈ activeRows f)
    {a b : Potential} (agree : ∀ e ∈ supportEdges f, b (edgeId e) = edgeBit (ground a) e) :
    Clause.eval b (r.flatMap emitLiteral) = true ↔ r.any (fun l => evalSupport l.1 a == l.2) = true := by
  have retain : r.any constantTrue ≠ true := by
    simpa using (List.mem_filter.mp hr).2
  have short : ∀ l ∈ r, l.1.length ≤ 2 := fun l used => ((shape r (List.mem_filter.mp hr).1).2 l used).1
  constructor
  · intro sat
    obtain ⟨k,hk,holds⟩ := (Clause.eval_eq_true_iff ..).mp sat
    obtain ⟨l,used,fromLit⟩ := List.mem_flatMap.mp hk
    cases found : edgeOf l.1 with
    | none => simp [emitLiteral,found] at fromLit
    | some e =>
      have same : k = (edgeId e,l.2) := by simpa [emitLiteral,found] using fromLit
      subst k
      have value := agree e (mem_edges hr used found)
      rw [edgeOf_value found a] at value
      exact List.any_eq_true.mpr ⟨l,used,beq_iff_eq.mpr (value.symm.trans holds)⟩
  · intro sat
    obtain ⟨l,used,holds⟩ := List.any_eq_true.mp sat
    cases found : edgeOf l.1 with
    | none =>
      have empty := edgeOf_none (short l used) found
      have falseEq := beq_iff_eq.mp holds
      rw [empty] at falseEq
      have bit : l.2 = false := falseEq.symm
      exact (retain (List.any_eq_true.mpr ⟨l,used,by simp [constantTrue,empty,bit]⟩)).elim
    | some e =>
      refine (Clause.eval_eq_true_iff ..).mpr ⟨(edgeId e,l.2),?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨l,used,by simp [emitLiteral,found]⟩
      · exact (agree e (mem_edges hr used found)).trans ((edgeOf_value found a).trans (beq_iff_eq.mp holds))

theorem toTwoCNF_eval {f : ParityCNF} (shape : Shape f) {a b : Potential}
    (agree : ∀ e ∈ supportEdges f, b (edgeId e) = edgeBit (ground a) e) :
    (toTwoCNF f).eval b = parityEval f a := by
  rw [← active_eval f a]
  apply Bool.eq_iff_iff.mpr
  simp only [toTwoCNF,CNF.eval_map_eq_true_iff,parityEval,List.all_eq_true]
  constructor
  · intro known r hr
    exact (row_exact shape hr agree).mp (known r hr)
  · intro known r hr
    exact (row_exact shape hr agree).mpr (known r hr)

theorem toTwoCNF_width {f : ParityCNF} (shape : Shape f) : ∀ r ∈ toTwoCNF f, r.length ≤ 2 := by
  have noGrow (r : List ParityLiteral) : (r.flatMap emitLiteral).length ≤ r.length := by
    induction r with
    | nil => rfl
    | cons l ls ih =>
      cases found : edgeOf l.1 <;> simp [emitLiteral,found] at * <;> omega
  intro row used
  obtain ⟨r,active,rfl⟩ := List.mem_map.mp used
  exact (noGrow r).trans (shape r (List.mem_filter.mp active).1).1

def project (a : Potential) : Potential := fun v => edgeBit (ground a) v.unpair

theorem toTwoCNF_forward {f : ParityCNF} (shape : Shape f) (a : Potential) :
    (toTwoCNF f).eval (project a) = parityEval f a := by
  apply toTwoCNF_eval shape
  rintro ⟨u,v⟩ _
  simp [project,edgeId]

theorem toTwoCNF_backward {f : ParityCNF} (shape : Shape f) (forest : Forest (supportEdges f)) (b : Potential) :
    ∃ a, (toTwoCNF f).eval b = parityEval f a ∧
      ∀ e ∈ supportEdges f, b (edgeId e) = edgeBit (ground a) e := by
  obtain ⟨a,labels⟩ := forest_realizes_grounded forest (fun e => b (edgeId e))
  have agree : ∀ e ∈ supportEdges f, b (edgeId e) = edgeBit (ground a) e := fun e used => (labels e used).symm
  exact ⟨a,toTwoCNF_eval shape agree,agree⟩

theorem toTwoCNF_sat {f : ParityCNF} (shape : Shape f) (forest : Forest (supportEdges f)) :
    (toTwoCNF f).Satisfiable ↔ ∃ a, parityEval f a = true := by
  constructor
  · rintro ⟨b,sat⟩
    obtain ⟨a,equal,_⟩ := toTwoCNF_backward shape forest b
    exact ⟨a,equal.symm.trans sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨project a,(toTwoCNF_forward shape a).trans sat⟩

def triangle : ParityCNF := [[([0],false)],[([1],false)],[([0,1],true)]]

theorem triangle_projected_sat : (toTwoCNF triangle).Satisfiable :=
  ⟨fun v => v == edgeId (1,2),by decide⟩

theorem triangle_unsat : ¬ ∃ a, parityEval triangle a = true := by
  rintro ⟨a,yes⟩
  cases u : a 0 <;> cases v : a 1 <;> simp [triangle,parityEval,evalSupport,u,v,Bool.add_eq_xor] at yes

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest

#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.toTwoCNF_sat
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.triangle_projected_sat
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.triangle_unsat
