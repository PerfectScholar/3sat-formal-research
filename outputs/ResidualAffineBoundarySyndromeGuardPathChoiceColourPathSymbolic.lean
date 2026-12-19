import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathNative
import ResidualAffineRelativeBasisNative

/-! Eliminate a paired palette path before assigning any exterior signal. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open AffineRows (Eqn Equations)
open Cofactor (Assignment)

set_option maxHeartbeats 1250000

/-- An optional name and its satisfying value. An absent name reads false. -/
abbrev Signal := Option Nat × Bool
abbrev Cell := Signal × Signal
abbrev Track := List Cell
abbrev Bank := List Track

def read (a : Assignment) (s : Signal) : Bool := s.1.elim false a == s.2

def palette (select : Bool) : Mask := (true,!select,select)

def anchor : Mask := (true,false,false)

def live (multiple last : Bool) : Mask := if multiple then palette last else anchor

def masks (a : Assignment) (t : Track) : List Mask :=
  anchor :: (t.flatMap (fun p => [palette (read a p.1),palette (read a p.2)]) ++ [anchor])

def keeps (a : Assignment) (t : Track) : Bool := accepts (masks a t)

def mismatches (a : Assignment) (t : Track) : Bool :=
  t.any (fun p => read a p.1 != read a p.2)

private theorem transfer_pair (multiple last x y : Bool) :
    run (live multiple last) [palette x,palette y] = live (multiple || (x != y)) y := by
  cases multiple <;> cases last <;> cases x <;> cases y <;> decide

private theorem finish (multiple last : Bool) :
    someColour (run (live multiple last) [anchor]) = multiple := by
  cases multiple <;> cases last <;> decide

theorem paired_scan (a : Assignment) (t : Track) (multiple last : Bool) :
    someColour (run (live multiple last)
      (t.flatMap (fun p => [palette (read a p.1),palette (read a p.2)]) ++ [anchor])) =
        (multiple || mismatches a t) := by
  induction t generalizing multiple last with
  | nil => simpa [mismatches] using finish multiple last
  | cons p t ih =>
    have shape :
        ((p::t).flatMap (fun p => [palette (read a p.1),palette (read a p.2)]) ++ [anchor]) =
          [palette (read a p.1),palette (read a p.2)] ++
            (t.flatMap (fun p => [palette (read a p.1),palette (read a p.2)]) ++ [anchor]) := by
      simp
    rw [shape,run_append,transfer_pair,ih]
    simp only [mismatches,List.any_cons,Bool.or_assoc]

theorem keeps_iff_mismatch (a : Assignment) (t : Track) : keeps a t = mismatches a t := by
  change someColour (run (advance allColours anchor) _) = _
  have start : advance allColours anchor = live false false := rfl
  rw [start,paired_scan]
  rfl

def equality (p : Cell) : Eqn :=
  ⟨p.1.1.toList ++ p.2.1.toList,p.1.2 != p.2.2⟩

def denial (t : Track) : Equations := t.map equality

theorem equality_exact (a : Assignment) (p : Cell) :
    (equality p).Holds a ↔ read a p.1 = read a p.2 := by
  obtain ⟨⟨l,b⟩,⟨r,c⟩⟩ := p
  cases l with
  | none =>
    cases r with
    | none => cases b <;> cases c <;> simp [equality,AffineEquation.Holds,read,Bool.zero_eq_false]
    | some r =>
      cases h : a r <;> cases b <;> cases c <;> simp [equality,AffineEquation.Holds,read,h]
  | some l =>
    cases r with
    | none =>
      cases h : a l <;> cases b <;> cases c <;> simp [equality,AffineEquation.Holds,read,h]
    | some r =>
      cases hl : a l <;> cases hr : a r <;> cases b <;> cases c <;>
        simp [equality,AffineEquation.Holds,read,hl,hr] <;> decide

theorem denial_exact (a : Assignment) (t : Track) :
    (denial t).Holds a ↔ keeps a t = false := by
  rw [keeps_iff_mismatch]
  simp only [denial,AffineSystem.Holds,List.forall_mem_map,equality_exact,mismatches,List.any_eq_false,
    bne_iff_ne,not_ne_iff]

theorem keeps_exact (a : Assignment) (t : Track) :
    keeps a t = true ↔ ¬ (denial t).Holds a := by
  rw [denial_exact]
  cases keeps a t <;> decide

theorem minimum_denial_rows (h : Equations) (t : Track) (other : Equations)
    (live : ∃ a : Assignment,h.Holds a ∧ keeps a t = false)
    (same : ∀ a : Assignment,h.Holds a → (other.Holds a ↔ keeps a t = false)) :
    (AffineRelativeBasis.select h (denial t)).length ≤ other.length := by
  obtain ⟨a,ambient,no⟩ := live
  apply AffineRelativeBasis.select_minimal h (denial t) other
  · exact ⟨a,(AffineRelativeBasis.holds_append _ _ _).mpr ⟨(denial_exact a t).mpr no,ambient⟩⟩
  · exact fun a ha => (same a ha).trans (denial_exact a t).symm

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic
