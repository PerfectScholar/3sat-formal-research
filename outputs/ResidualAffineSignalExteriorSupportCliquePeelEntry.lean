import ResidualAffineSignalExteriorSupportCliquePeelNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open CanonicalResidual.ConflictTransversal (Meets)

set_option maxRecDepth 7600
set_option maxHeartbeats 5300000

def short (row : Clause Nat) : Bool := decide (row.length ≤ 2)

def wide (f : CNF Nat) : CNF Nat := f.filter fun row => !short row

def positive (row : Clause Nat) : Bool := row.all Prod.snd

def recognize (f : CNF Nat) : Option Source :=
  let demands := wide f
  if demands.all positive then some (f.filter short,demands.map (List.map Prod.fst)) else none

def solveCNF (f : CNF Nat) : Option Bool := (recognize f).bind solve

theorem recognize_exact {f : CNF Nat} {q : Source} (found : recognize f = some q) (a : Nat → Bool) :
    f.eval a = true ↔ q.1.eval a = true ∧ Meets a q.2 := by
  dsimp only [recognize] at found
  split at found
  · rename_i good
    cases Option.some.inj found
    have lit {r : Clause Nat} (used : r ∈ wide f) {l : Literal Nat} (here : l ∈ r) :
        a l.1 = l.2 ↔ a l.1 = true := by
      have sign := List.all_eq_true.mp (List.all_eq_true.mp good r used) l here
      rw [show l.2 = true from sign]
    constructor
    · intro ok
      constructor
      · exact (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp ok r (List.mem_filter.mp used).1)
      · intro xs here
        obtain ⟨r,used,rfl⟩ := List.mem_map.mp here
        have valid := (CNF.eval_eq_true_iff ..).mp ok r (List.mem_filter.mp used).1
        obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp valid
        exact ⟨l.1,List.mem_map_of_mem hl,(lit used hl).mp yes⟩
    · rintro ⟨small,large⟩
      refine (CNF.eval_eq_true_iff ..).mpr (fun r used => ?_)
      cases isShort : short r with
      | true => exact (CNF.eval_eq_true_iff ..).mp small r (List.mem_filter.mpr ⟨used,isShort⟩)
      | false =>
        have big : r ∈ wide f := List.mem_filter.mpr ⟨used,by simp [isShort]⟩
        obtain ⟨x,inside,yes⟩ := large (r.map Prod.fst) (List.mem_map_of_mem big)
        obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp inside
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,(lit big inRow).mpr yes⟩
  · contradiction

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (found : solveCNF f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨q,ready,result⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_exact result).trans (exists_congr (fun a => (recognize_exact ready a).symm))

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev D := encList V
private abbrev S := encPair C D
private abbrev O := encOption B

theorem short_poly : ComputableInPolyTime short R B := unary_le' (length_list L) (const 2)

private theorem wide_poly : ComputableInPolyTime wide C C :=
  filterWithInput (test := fun (_ : CNF Nat) row => !short row) id' (bool_not.comp (short_poly.comp (snd C R)))

private theorem positive_poly : ComputableInPolyTime positive R B := by
  unfold positive
  exact allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.2) (id' (encIn := R)) (snd R L).snd'

theorem recognize_poly : ComputableInPolyTime recognize C (encOption S) := by
  let preserved := filterWithInput (test := fun (_ : CNF Nat) row => short row) id' (short_poly.comp (snd C R))
  let q := fst C C
  let remaining := snd C C
  let passes := allWithInput (test := fun (_ : CNF Nat × CNF Nat) row => positive row) remaining
    (positive_poly.comp (snd (encPair C C) R))
  let names := ComputableInPolyTime.map (fst N B)
  let demands := (ComputableInPolyTime.map names).comp remaining
  exact (passes.ite ((optionSome S).comp ((preserved.comp q).prod demands)) (const none)).comp (id'.prod wide_poly)

theorem solveCNF_poly : ComputableInPolyTime solveCNF C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) q => solve q) recognize_poly (const none)
    (solve_poly.comp (snd C S))).of_enc_eq (fun f => by cases prepared : recognize f <;> simp [solveCNF,prepared])

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry
