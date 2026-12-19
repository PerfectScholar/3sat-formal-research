import ResidualMonotoneCornerBound
import Mathlib.Data.List.Sublists

/-! Executable CNF for the exterior-positive two-boundary synthesis problem. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

open Cslib.Logic.PL

structure Row where
  exterior : List Nat
  interior : List (Nat × Bool)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

inductive Atom
  | offered (position phase : Nat)
  | witness (left right phase : Nat)
  | take (row : Row)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def sides : List Bool := [false,true]
def positions (side : Bool) : List Nat := if side then (List.range 6).map (· + 6) else List.range 6
def phases (k : Nat) : List Nat := List.range (2^k)

/-- The reversed sublist enumeration lists combinations in lexicographic order. -/
def combinations (n : Nat) (xs : List α) : List (List α) := (xs.sublistsLen n).reverse

def polarize : List Nat → List (List (Nat × Bool))
  | [] => [[]]
  | x :: xs => sides.flatMap fun bit => (polarize xs).map fun tail => (x,bit) :: tail

def rows (k : Nat) (side : Bool) : List Row :=
  (List.range 3).flatMap fun n =>
    (combinations n (positions side)).flatMap fun p =>
      (List.range (3-n)).flatMap fun m =>
        (combinations (m+1) (List.range k)).flatMap fun u =>
          (polarize u).map fun a => ⟨p,a⟩

def Row.activeAt (r : Row) (phase : Nat) : Bool :=
  r.interior.all fun l => phase.testBit l.1 != l.2

def coverClauses (k : Nat) : CNF Atom :=
  (positions false).flatMap fun i =>
    (positions true).flatMap fun j =>
      ((phases k).flatMap fun q =>
        [[(.witness i j q,false),(.offered i q,true)],[(.witness i j q,false),(.offered j q,true)]]) ++
      [(phases k).map fun q => (.witness i j q,true)]

def pinnedClauses : CNF Atom := [[(.offered 0 0,true)],[(.offered 6 0,true)]]

def capClauses (k : Nat) : CNF Atom :=
  sides.flatMap fun side =>
    (phases k).flatMap fun q =>
      (combinations 3 (positions side)).map fun p => p.map fun i => (.offered i q,false)

def gateClauses (k : Nat) : CNF Atom :=
  sides.flatMap fun side =>
    (rows k side).flatMap fun r =>
      ((phases k).filter r.activeAt).flatMap fun q =>
        ((positions side).filter fun i => i ∉ r.exterior).map fun i => [(.take r,false),(.offered i q,false)]

def rejectClauses (k : Nat) : CNF Atom :=
  sides.flatMap fun side =>
    (phases k).map fun q => ((rows k side).filter (·.activeAt q)).map fun r => (.take r,true)

def formula (k : Nat) : CNF Atom :=
  coverClauses k ++ pinnedClauses ++ capClauses k ++ gateClauses k ++ rejectClauses k

def atoms (k : Nat) : List Atom :=
  ((positions false ++ positions true).flatMap fun i => (phases k).map fun q => .offered i q) ++
  (positions false |>.flatMap fun i => (positions true).flatMap fun j => (phases k).map fun q => .witness i j q) ++
  (((rows k false ++ rows k true).eraseDups).map .take)

def number (k : Nat) (a : Atom) : Nat := (atoms k).idxOf a

def numbered (k : Nat) : CNF Nat :=
  let domain := atoms k
  (formula k).map fun c => c.map fun (a,polarity) => (domain.idxOf a,polarity)

def dimacs (k : Nat) : String :=
  let body := (numbered k).map fun row =>
    (String.intercalate " " (row.map fun (v,polarity) =>
      (if polarity then "" else "-") ++ toString (v + 1))) ++ " 0\n"
  s!"p cnf {(atoms k).length} {(numbered k).length}\n" ++ String.join body

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis
