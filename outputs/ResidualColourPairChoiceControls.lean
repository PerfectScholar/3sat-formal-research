import ResidualColourPairChoiceNative
import ResidualColourTerminalPaddingControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Controls

open Erase (inspect erase)
open PairBoundary (Hue allows)

set_option maxHeartbeats 2400000

def bankLinks : List Edge :=
  [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2)]

def pathBank (extra : List Edge) : Graph :=
  (List.range 10,[(6,7),(7,8),(8,9)] ++ extra ++ bankLinks ++
    [(3,6),(3,7),(4,7),(4,8),(5,8),(5,9)])

theorem unforced_path :
    PairBank.attempt (pathBank [],0) = none ∧ attempt (pathBank [],0) = none := by
  decide +kernel

theorem chord_forces_merge :
    PairBank.attempt (pathBank [(6,8)],0) = none ∧
    scan (pathBank [(6,8)]) = some (some (PairQuotient.identify (pathBank [(6,8)]) (7,9))) := by
  decide +kernel

theorem triangle_refuted :
    answerGraph TerminalPadding.Controls.twoLinks = some false := by
  decide +kernel

def indirectTriangle : Graph :=
  (List.range 12,[(6,7),(7,8),(6,8),(9,7),(9,8),(10,6),(10,8),(11,6),(11,7)] ++
    bankLinks ++ [(3,9),(3,10),(4,10),(4,11),(5,9),(5,11)])

theorem indirect_frame_sat :
    (frame (inspect (indirectTriangle,0))).eval (fun _ => false) = true := by
  decide +kernel

theorem indirect_exterior_colourable : Colourable (erase (inspect (indirectTriangle,0))) 3 := by
  let f (x : Nat) : Hue := if x = 6 ∨ x = 9 then 0 else if x = 7 ∨ x = 10 then 1 else 2
  let g := erase (inspect (indirectTriangle,0))
  have edgeColors : g.2.all (fun e => f e.1 != f e.2) = true := by decide +kernel
  refine ⟨f,fun x _ y _ edge => ?_⟩
  rcases adjacent_iff.mp edge with fwd | bwd
  · exact bne_iff_ne.mp (List.all_eq_true.mp edgeColors (x,y) fwd)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp edgeColors (y,x) bwd)).symm

private theorem same_third (x a b c : Hue) :
    a ≠ b → a ≠ c → b ≠ c → x ≠ b → x ≠ c → x = a := by
  revert x a b c
  decide +kernel

private theorem no_common_hue (a b c h : Hue) :
    a ≠ b → b ≠ c → a ≠ c →
      ¬ ((a = b ∨ h = a ∨ h = b) ∧ (b = c ∨ h = b ∨ h = c) ∧ (a = c ∨ h = a ∨ h = c)) := by
  revert a b c h
  decide +kernel

theorem indirect_bank_uncolourable : ¬ Colourable indirectTriangle 3 := by
  rintro ⟨f,proper⟩
  have live : 0 ∈ indirectTriangle.1 := by decide
  have tested : shape (inspect (indirectTriangle,0)) = true := by decide +kernel
  obtain ⟨_,h,allow⟩ := (models_exact live tested f).mp ⟨f,proper,fun _ _ => rfl⟩
  have diff (x y : Nat) (hx : x ∈ indirectTriangle.1) (hy : y ∈ indirectTriangle.1)
      (edge : (x,y) ∈ indirectTriangle.2) : f x ≠ f y :=
    proper x hx y hy (adjacent_iff.mpr (.inl edge))
  have d67 : f 6 ≠ f 7 := diff 6 7 (by decide) (by decide) (by decide)
  have d68 : f 6 ≠ f 8 := diff 6 8 (by decide) (by decide) (by decide)
  have d78 : f 7 ≠ f 8 := diff 7 8 (by decide) (by decide) (by decide)
  have nine : f 9 = f 6 := same_third _ _ _ _ d67 d68 d78
    (diff 9 7 (by decide) (by decide) (by decide)) (diff 9 8 (by decide) (by decide) (by decide))
  have ten : f 10 = f 7 := same_third _ _ _ _ d67.symm d78 d68
    (diff 10 6 (by decide) (by decide) (by decide)) (diff 10 8 (by decide) (by decide) (by decide))
  have eleven : f 11 = f 8 := same_third _ _ _ _ d68.symm d78.symm d67
    (diff 11 6 (by decide) (by decide) (by decide)) (diff 11 7 (by decide) (by decide) (by decide))
  have ab := allow (9,10) (by decide +kernel)
  have bc := allow (10,11) (by decide +kernel)
  have ac := allow (9,11) (by decide +kernel)
  change (f 9 = f 10 ∨ h = f 9 ∨ h = f 10) at ab
  change (f 10 = f 11 ∨ h = f 10 ∨ h = f 11) at bc
  change (f 9 = f 11 ∨ h = f 9 ∨ h = f 11) at ac
  rw [nine,ten] at ab
  rw [ten,eleven] at bc
  rw [nine,eleven] at ac
  exact no_common_hue _ _ _ _ d67 d78 d68 ⟨ab,bc,ac⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Controls
