import ResidualSignedSingleSlackProjection
import ResidualSignedKernelAutarkyNative

namespace CanonicalResidual.SignedKernelAutarky.SingleSlack

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5200000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev E := encRat
private abbrev W := encList E
private abbrev Ws := encList W
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C Ns
private abbrev M := RatTable.enc
private abbrev Ix := encPair N U
private abbrev Ixs := encList Ix
private abbrev O := encOption B

theorem transposed_poly : ComputableInPolyTime transposed P M := by
  let H := encPair C Ns
  let z := fst H N
  let k := encPair H N
  have row := mapWithInput (f := fun (p : (CNF Nat × List Nat) × Nat) r => entry r p.2) z.fst'
    (entry_poly.comp ((snd k R).prod (fst k R).snd'))
  have rows := mapWithInput (f := fun (p : CNF Nat × List Nat) v => p.1.map (fun r => entry r v)) (snd C Ns) row
  let nr := (length_list N).comp (snd C Ns)
  let nc := (length_list R).comp (fst C Ns)
  exact (RatTable.enc_mk_polyTime nr nc rows).comp ((fst C Ns).prod columns_poly)

theorem free_poly : ComputableInPolyTime (fun p : List (List ℚ) × Nat => free p.1 p.2)
    (encPair Ws U) B := by
  let T := encPair Ws U
  let index := (fst T W).snd'
  let word := snd T W
  let weight := listGetDWithInput word index (0 : ℚ)
  exact allWithInput (test := fun (p : List (List ℚ) × Nat) (w : List ℚ) => w.getD p.2 0 == 0)
    (fst Ws U) (beq weight (const 0))

theorem maskedWith_poly : ComputableInPolyTime (fun p : RatTable × List (List ℚ) => maskedWith p.1 p.2)
    (encPair M Ws) M := by
  let H := encPair M Ws
  let I := encPair W U
  let z := fst H I
  let row := snd H I
  have matRows := RatTable.enc_rows_polyTime (fst M Ws)
  have rowIndices := (zipIdx W).comp matRows
  let released := free_poly.comp (z.snd'.prod row.snd')
  let keepRow := released.ite (const []) row.fst'
  have rows := mapWithInput (f := fun (p : RatTable × List (List ℚ)) (i : List ℚ × Nat) =>
    if free p.2 i.2 then [] else i.1) rowIndices keepRow
  exact RatTable.enc_mk_polyTime (RatTable.enc_numRows_polyTime (fst M Ws))
    (RatTable.enc_numCols_polyTime (fst M Ws)) rows

theorem leftBasis_poly : ComputableInPolyTime leftBasis P Ws := ratKernelBasis_computableInPolyTime.comp transposed_poly

theorem rightBasis_poly : ComputableInPolyTime rightBasis P Ws :=
  ratKernelBasis_computableInPolyTime.comp (maskedWith_poly.comp (table_poly.prod leftBasis_poly))

theorem marked_poly : ComputableInPolyTime marked P Ns := by
  let H := encPair Ixs Ws
  let take := fst H Ix
  let cell := snd H Ix
  have tests : ComputableInPolyTime (fun p : (List (Nat × Nat) × List (List ℚ)) × (Nat × Nat) =>
      free p.1.2 p.2.2) (encPair H Ix) B := free_poly.comp (take.snd'.prod cell.snd')
  have selected : ComputableInPolyTime (fun p : List (Nat × Nat) × List (List ℚ) =>
      p.1.filter (fun e => p.2.any (fun w => w.getD e.2 0 != 0))) H Ixs := by
    have checks := filterWithInput (test := fun (p : List (Nat × Nat) × List (List ℚ)) (e : Nat × Nat) => !free p.2 e.2)
      (fst Ixs Ws) (bool_not.comp tests)
    apply checks.of_enc_eq
    intro p
    apply congrArg Ixs
    apply List.filter_congr
    intro e _
    rw [free,List.any_eq_not_all_not]
    simp only [bne_eq,Bool.not_not]
  exact ((map (fst N U)).comp selected).comp (((zipIdx N).comp columns_poly).prod rightBasis_poly)

theorem erase_poly : ComputableInPolyTime erase P C := by
  let H := encPair C Ns
  let I := encPair H R
  let state := fst I L
  let v := (snd I L).fst'
  have touches : ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Clause Nat =>
      p.2.any (fun l => p.1.2.contains l.1)) I B :=
    anyWithInput (test := fun (p : (CNF Nat × List Nat) × Clause Nat) (l : Literal Nat) => p.1.2.contains l.1)
      (snd H R) (contains state.fst'.snd' v)
  have keeps := filterWithInput (test := fun (p : CNF Nat × List Nat) (c : Clause Nat) => !(c.any (fun l => p.2.contains l.1)))
    (fst C Ns) (bool_not.comp touches)
  exact keeps.comp ((fst C Ns).prod marked_poly)

def simplify (f : CNF Nat) : CNF Nat := erase (f,[])

def finish (p : CNF Nat × CNF Nat) : Option Bool :=
  (CNFPinHall.AffineHallCore.Deficiency.run p.2).orElse (fun _ => SignedKernelAutarky.run p.1)

def run (f : CNF Nat) : Option Bool := finish (f,simplify f)

theorem run_sound {f : CNF Nat} {ans : Bool} (hit : run f = some ans) : ans = true ↔ f.Satisfiable := by
  cases trial : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) with
  | some a =>
    have solved : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) = some ans := by
      simpa [run,finish,trial] using hit
    exact (CNFPinHall.AffineHallCore.Deficiency.run_exact solved).trans (erase_sat (f,[]))
  | none => exact SignedKernelAutarky.run_sound (by simpa [run,finish,trial] using hit)

theorem run_retains {f : CNF Nat} {ans : Bool} (old : SignedKernelAutarky.run f = some ans) : run f = some ans := by
  cases trial : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) with
  | none => simp [run,finish,trial,old]
  | some a =>
    have same : a = ans := Bool.eq_iff_iff.mpr ((CNFPinHall.AffineHallCore.Deficiency.run_exact trial).trans
      ((erase_sat (f,[])).trans (SignedKernelAutarky.run_sound old).symm))
    simp [run,finish,trial,same]

theorem run_polynomial : ComputableInPolyTime run C O := by
  let I := encPair C C
  let original := fst C C
  let reduced := snd C C
  let prior := SignedKernelAutarky.run_polynomial.comp original
  let trial := CNFPinHall.AffineHallCore.Deficiency.run_poly.comp reduced
  let branch := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b)
    trial prior ((optionSome B).comp (snd I B))
  have finishCode : ComputableInPolyTime finish I O := branch.of_enc_eq
    (fun p => by cases h : CNFPinHall.AffineHallCore.Deficiency.run p.2 <;> simp [finish,h])
  let reduce := erase_poly.comp (id'.prod (const []))
  exact finishCode.comp (id'.prod reduce)

#print axioms marked_poly
#print axioms erase_poly
#print axioms run_sound
#print axioms run_retains
#print axioms run_polynomial

end CanonicalResidual.SignedKernelAutarky.SingleSlack
