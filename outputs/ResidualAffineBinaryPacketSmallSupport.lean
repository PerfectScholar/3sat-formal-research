import ResidualClosedComponentWords
import ResidualAffineParityBoardProjectionNative
import CslibFrontier.Algorithms.Lean.TwoSAT

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Equations labels_poly)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open SameScopeTrim (value value_poly)
open ClosedComponentSqueeze (assignments assignments_poly assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encList B
private abbrev O := encOption B

def readWord (ns : List Nat) (word : List Bool) : Clause Nat :=
  ns.map fun v => (v,value ns word v)

def equalities (r : Clause Nat) : Equations := r.map fun l => ⟨[l.1],l.2⟩

def units (r : Clause Nat) : CNF Nat := r.map fun l => [l]

private def solveBinaryFast (f : CNF Nat) : Bool :=
  (Cslib.Algorithms.Lean.TwoSAT.solveNat f).isSome

private theorem solve_binary_fast_eq (f : CNF Nat) : solveBinaryFast f = TwoSAT.solve f :=
  Bool.eq_iff_iff.mpr
    ((Cslib.Algorithms.Lean.TwoSAT.isSome_solveNat_iff f).trans (TwoSAT.solve_eq_true_iff_mem f).symm)

private theorem solve_binary_fast_poly : ComputableInPolyTime solveBinaryFast C B :=
  TwoSAT.computableInPolyTime_solve.of_enc_eq (fun f => congrArg B (solve_binary_fast_eq f))

def fitsWord (s : State) (word : List Bool) : Bool :=
  let read := readWord (XORSAT.labels s.1) word
  if XORSAT.solve (s.1 ++ equalities read) then solveBinaryFast (s.2 ++ units read) else false

def solveSmall (cap : Nat) (s : State) : Option Bool :=
  let ns := XORSAT.labels s.1
  if ns.length ≤ cap ∧ s.2.all AffineBinaryAbsorption.binary = true then
    some ((assignments cap ns).any (fitsWord s))
  else none

private theorem equality_word (r : Clause Nat) (a : Nat → Bool) :
    (equalities r).Holds a ↔ ∀ l ∈ r, a l.1 = l.2 := by
  simp only [equalities,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]

private theorem units_word (r : Clause Nat) (a : Nat → Bool) :
    (units r).eval a = true ↔ ∀ l ∈ r, a l.1 = l.2 := by
  simp only [units,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Literal.eval,beq_iff_eq]

private theorem fits_exact {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (word : List Bool) :
    fitsWord s word = true ↔ ∃ a, s.1.Holds a ∧ s.2.eval a = true ∧
      ∀ v ∈ XORSAT.labels s.1, a v = value (XORSAT.labels s.1) word v := by
  let r := readWord (XORSAT.labels s.1) word
  have unitsThin (row : Clause Nat) (used : row ∈ s.2 ++ units r) : row.length ≤ 2 := by
    rcases List.mem_append.mp used with source | pin
    · exact thin row source
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pin
      simp
  have both (x y : Bool) : (if x then y else false) = true ↔ x = true ∧ y = true := by
    cases x <;> simp
  have query := (TwoSAT.solve_eq_true_iff_mem _).trans (mem_TwoSAT.trans (and_iff_right unitsThin))
  change (if XORSAT.solve (s.1 ++ equalities r) then solveBinaryFast (s.2 ++ units r) else false) = true ↔ _
  rw [solve_binary_fast_eq,both,XORSAT.solve_eq_true_iff,query]
  simp only [XORSAT.Satisfiable,AffineRelativeBasis.holds_append,
    CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,equality_word,units_word,r,readWord,List.forall_mem_map]
  constructor
  · rintro ⟨⟨a,base,agreesA⟩,⟨b,ordinary,agreesB⟩⟩
    refine ⟨b,?_,ordinary,agreesB⟩
    intro e used
    have same : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv => by
      have seen := XORSAT.mem_labels.mpr ⟨e,used,hv⟩
      exact (agreesB v seen).trans (agreesA v seen).symm
    simp only [AffineEquation.Holds,same]
    exact base e used
  · rintro ⟨a,base,ordinary,agrees⟩
    exact ⟨⟨a,base,agrees⟩,a,ordinary,agrees⟩

theorem solve_small_exact {s : State} {cap : Nat} {b : Bool} (hit : solveSmall cap s = some b) :
    b = true ↔ Satisfiable s := by
  dsimp only [solveSmall] at hit
  split at hit
  · rename_i valid
    obtain rfl := Option.some.inj hit
    let ns := XORSAT.labels s.1
    have thin : ∀ r ∈ s.2,r.length ≤ 2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp valid.2 r used)
    rw [List.any_eq_true]
    constructor
    · rintro ⟨word,_,checked⟩
      obtain ⟨a,base,ordinary,_⟩ := (fits_exact thin word).mp checked
      exact ⟨a,base,ordinary⟩
    · rintro ⟨a,base,ordinary⟩
      refine ⟨ns.map a,?_ ,(fits_exact thin _).mpr ⟨a,base,ordinary,?_⟩⟩
      · rw [assignments_of_fits valid.1,mem_bitWords,List.length_map]
      · intro v used
        change v ∈ ns at used
        change a v = value ns (ns.map a) v
        simp [value,List.getElem?_idxOf used]
  · contradiction

set_option maxHeartbeats 1350000

private theorem read_poly : ComputableInPolyTime (fun p : List Nat × List Bool => readWord p.1 p.2)
    (encPair V W) R := by
  let X := encPair V W
  let new := snd X N
  exact mapWithInput (f := fun (p : List Nat × List Bool) v => (v,value p.1 p.2 v)) (fst V W)
    (new.prod value_poly)

private theorem equalities_poly : ComputableInPolyTime equalities R G :=
  map (encAffineEquation_mk_polyTime N (cons' (fst N B) (const [])) (snd N B))

private theorem units_poly : ComputableInPolyTime units R C :=
  map (cons' (id' (encIn := L)) (const []))

private theorem fits_poly : ComputableInPolyTime (fun p : State × List Bool => fitsWord p.1 p.2)
    (encPair M W) B := by
  let X := encPair M W
  let start := fst M W
  let names := labels_poly.comp start.fst'
  let data := read_poly.comp (names.prod (snd M W))
  let input := (id' (encIn := X)).prod data
  let old := fst X R
  let read := snd X R
  let affine := XORSAT.computableInPolyTime_solve.comp
    (listAppend' old.fst'.fst' (equalities_poly.comp read))
  let ordinary := solve_binary_fast_poly.comp
    (listAppend' old.fst'.snd' (units_poly.comp read))
  exact ((affine.ite ordinary (const false)).comp input).of_enc_eq (fun _ => rfl)

theorem solve_small_poly (cap : Nat) : ComputableInPolyTime (solveSmall cap) M O := by
  let names := labels_poly.comp (fst G C)
  let fit := unary_le' ((length_list N).comp names) (const (encOut := encUnary) cap)
  let width := (computableInPolyTime_all_length_le 2).comp (snd G C)
  have answers : ComputableInPolyTime (fun s : State => (assignments cap (XORSAT.labels s.1)).any (fitsWord s)) M B :=
    anyWithInput (test := fitsWord) ((assignments_poly cap).comp names) fits_poly
  exact ((bool_and' fit width).ite ((optionSome B).comp answers) (const (encOut := O) none)).of_enc_eq
    (fun s => by simp [solveSmall,Function.comp_apply,AffineBinaryAbsorption.binary])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
