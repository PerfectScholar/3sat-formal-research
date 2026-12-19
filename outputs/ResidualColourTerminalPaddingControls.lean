import ResidualColourTerminalPaddingRecover

namespace CanonicalResidual.ColourApexFold.TerminalPadding.Controls

open Erase (inspect erase outsideNeighbours)

def twoLinks : Graph :=
  (List.range 9,[(6,7),(7,8),(6,8),
    (3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),
    (3,6),(3,7),(4,7),(4,8),(5,6),(5,8)])

def triangle : Graph := ([6,7,8],[(6,7),(7,8),(6,8)])

theorem two_links_have_width_two :
    (inspect (twoLinks,0)).2.2.all (fun x => decide ((outsideNeighbours (inspect (twoLinks,0)) x).length ≤ 2)) =
      true := by decide +kernel

theorem two_links_other_conditions :
    ((inspect (twoLinks,0)).2.1,(inspect (twoLinks,0)).2.2) = ([0,1,2],[3,4,5]) ∧
      [3,4,5].all (fun a => [3,4,5].all (fun b => !adjacent twoLinks a b)) = true := by decide +kernel

theorem two_links_refused : Erase.attempt (twoLinks,0) = none := by decide +kernel

theorem two_links_loose_erase : erase (inspect (twoLinks,0)) = triangle := by decide +kernel

theorem triangle_colourable : Colourable triangle 3 := by
  let paint (x : Nat) : Fin 3 := if x = 6 then 0 else if x = 7 then 1 else 2
  have good : triangle.2.all (fun e => paint e.1 != paint e.2) = true := by decide +kernel
  refine ⟨paint,fun x _ y _ edge => ?_⟩
  rcases adjacent_iff.mp edge with ahead | back
  · exact bne_iff_ne.mp (List.all_eq_true.mp good (x,y) ahead)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp good (y,x) back)).symm

theorem two_links_uncolourable : ¬ Colourable twoLinks 3 := by
  rintro ⟨f,proper⟩
  have ne (x y : Nat) (hx : x ∈ twoLinks.1) (hy : y ∈ twoLinks.1) (edge : (x,y) ∈ twoLinks.2) :
      f x ≠ f y := proper x hx y hy (adjacent_iff.mpr (.inl edge))
  have a : f 6 ≠ f 7 := ne 6 7 (by decide) (by decide) (by decide)
  have b : f 6 ≠ f 8 := ne 6 8 (by decide) (by decide) (by decide)
  have c : f 7 ≠ f 8 := ne 7 8 (by decide) (by decide) (by decide)
  have allThree : ∀ x a b c : Fin 3,a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by decide +kernel
  rcases allThree (f 0) (f 6) (f 7) (f 8) a b c with h | h | h
  · rcases allThree (f 4) (f 6) (f 7) (f 8) a b c with bad | bad | bad
    · exact ne 4 0 (by decide) (by decide) (by decide) (bad.trans h.symm)
    · exact ne 4 7 (by decide) (by decide) (by decide) bad
    · exact ne 4 8 (by decide) (by decide) (by decide) bad
  · rcases allThree (f 5) (f 6) (f 7) (f 8) a b c with bad | bad | bad
    · exact ne 5 6 (by decide) (by decide) (by decide) bad
    · exact ne 5 0 (by decide) (by decide) (by decide) (bad.trans h.symm)
    · exact ne 5 8 (by decide) (by decide) (by decide) bad
  · rcases allThree (f 3) (f 6) (f 7) (f 8) a b c with bad | bad | bad
    · exact ne 3 6 (by decide) (by decide) (by decide) bad
    · exact ne 3 7 (by decide) (by decide) (by decide) bad
    · exact ne 3 0 (by decide) (by decide) (by decide) (bad.trans h.symm)

end CanonicalResidual.ColourApexFold.TerminalPadding.Controls
