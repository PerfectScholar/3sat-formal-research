import ResidualMonotoneSynthesisRows
import Std.Tactic.BVDecide.LRAT.Checker

/-! The synthesis formula shares each guard's exterior support across its active phases. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open Cslib.Logic.PL
open MonotoneSynthesis (sides positions phases combinations polarize combinations_iff polarize_iff)

abbrev Pattern := List (Nat × Bool)

def activeAt (g : Pattern) (q : Nat) : Bool := g.all fun l => q.testBit l.1 == l.2

def guards (k : Nat) : List Pattern :=
  (List.range 3).flatMap fun n => (combinations (n+1) (List.range k)).flatMap polarize

theorem guards_iff {k : Nat} {g : Pattern} : g ∈ guards k ↔
    (g.map Prod.fst).Sublist (List.range k) ∧ 0 < g.length ∧ g.length ≤ 3 := by
  constructor
  · intro member
    obtain ⟨n, hn, through⟩ := List.mem_flatMap.mp member
    obtain ⟨xs, hx, hg⟩ := List.mem_flatMap.mp through
    obtain ⟨sub, len⟩ := combinations_iff.mp hx
    have eq := polarize_iff.mp hg
    have size : g.length = n+1 := by simpa using (congrArg List.length eq).trans len
    have nSmall := List.mem_range.mp hn
    exact ⟨eq.symm ▸ sub, by omega, by omega⟩
  · rintro ⟨sub, pos, cap⟩
    refine List.mem_flatMap.mpr ⟨g.length-1, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_flatMap.mpr ⟨g.map Prod.fst, combinations_iff.mpr ⟨sub, by simp; omega⟩,
      polarize_iff.mpr rfl⟩

inductive Atom
  | offer (v q : Nat)
  | witness (v w q : Nat)
  | choose (side : Bool) (g : Pattern)
  | present (side : Bool) (g : Pattern) (v : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def coverClauses (k : Nat) : CNF Atom :=
  (positions false).flatMap fun v => (positions true).flatMap fun w =>
    ((phases k).flatMap fun q =>
      [[(.witness v w q, false), (.offer v q, true)], [(.witness v w q, false), (.offer w q, true)]]) ++
    [(phases k).map fun q => (.witness v w q, true)]

def pinnedClauses (k : Nat) : CNF Atom :=
  [[(.offer 0 0, true)], [(.offer 6 0, true)], [(.offer 1 0, true)]] ++
    ((List.range 4).map (· + 2)).flatMap fun v =>
      ((phases k).filter fun q => !q.testBit 0).map fun q => [(.offer v q, false)]

def capClauses (k : Nat) : CNF Atom :=
  sides.flatMap fun s => (phases k).flatMap fun q =>
    (combinations 3 (positions s)).map fun p => p.map fun v => (.offer v q, false)

def guardClauses (k : Nat) (s : Bool) (g : Pattern) : CNF Atom :=
  ((positions s).flatMap fun v =>
    ((phases k).filter (activeAt g)).map fun q => [(.offer v q, false), (.present s g v, true)]) ++
  ((combinations (4 - g.length) (positions s)).map fun p =>
    (.choose s g, false) :: p.map fun v => (.present s g v, false))

def sideClauses (k : Nat) (s : Bool) : CNF Atom :=
  ((guards k).flatMap (guardClauses k s)) ++
  ((phases k).map fun q => ((guards k).filter (fun g => activeAt g q)).map fun g => (.choose s g, true)) ++
  ((List.range k).map fun x => [(.choose s [(x, false)], false), (.choose s [(x, true)], false)])

def formula (k : Nat) : CNF Atom :=
  coverClauses k ++ pinnedClauses k ++ capClauses k ++ sides.flatMap (sideClauses k)

def atoms (k : Nat) : List Atom :=
  ((positions false ++ positions true).flatMap fun v => (phases k).map fun q => .offer v q) ++
  ((positions false).flatMap fun v => (positions true).flatMap fun w => (phases k).map fun q => .witness v w q) ++
  (sides.flatMap fun s => (guards k).flatMap fun g => .choose s g :: (positions s).map fun v => .present s g v)

def numbered (k : Nat) : CNF Nat :=
  let domain := atoms k
  (formula k).map fun row => row.map fun (a, sign) => (domain.idxOf a, sign)

def checkerFormula (k : Nat) : Std.Sat.CNF Nat :=
  ⟨((numbered k).map Std.Sat.CNF.Clause.ofLiterals).toArray⟩

def dimacs (k : Nat) : String :=
  let rows := numbered k
  let body := rows.map fun row =>
    String.intercalate " " (row.map fun (v, sign) => (if sign then "" else "-") ++ toString (v + 1)) ++ " 0\n"
  s!"p cnf {(atoms k).length} {rows.length}\n" ++ String.join body

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis
