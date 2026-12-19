import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open TwoTerminal (Names)
open ClosedComponentSqueeze (assignments assignments_of_fits assignments_poly)
open SameScopeTrim (value value_poly)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxRecDepth 21000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

def smallAccepts (s : Board) (ns : Names) (w : List Bool) : Bool := Joint.evalBoard s (value ns w)

def boundedCore (cap : Nat) (s : Board) : Option Bool :=
  let ns := s.2.distinctVars
  if ns.length ≤ cap then some ((assignments cap ns).any (smallAccepts s ns)) else none

def smallCore (s : Board) : Option Bool := boundedCore 4 s

def boundedVerdict (cap : Nat) (s : Board) : Option Bool := boundedCore cap (Joint.normalize s)

def smallVerdict (s : Board) : Option Bool := smallCore (Joint.normalize s)

theorem boundedCore_exact {cap : Nat} {s : Board} {b : Bool} (hit : boundedCore cap (Joint.normalize s) = some b) :
    b = true ↔ BoardSat (Joint.normalize s) := by
  let t := Joint.normalize s
  let ns := t.2.distinctVars
  by_cases within : ns.length ≤ cap
  · have eq : (assignments cap ns).any (smallAccepts t ns) = b := by simpa [boundedCore,t,ns,within] using hit
    rw [← eq,List.any_eq_true]
    constructor
    · rintro ⟨word,_,valid⟩
      exact ⟨_,(Joint.evalBoard_exact ..).mp valid⟩
    · rintro ⟨a,eqs,raw⟩
      have agrees (v : Nat) (live : v ∈ t.2.vars) : value ns (ns.map a) v = a v := by
        have used : v ∈ ns := CNF.mem_distinctVars.mpr live
        simp [value,List.idxOf_lt_length_iff.mpr used]
      refine ⟨ns.map a,?_,(Joint.evalBoard_exact ..).mpr ⟨?_,?_⟩⟩
      · rw [assignments_of_fits within,mem_bitWords,List.length_map]
      · exact (Joint.eqs_agree (e := t.1) (fun e used v live =>
          agrees v (Joint.normalize_labels (s := s) (XORSAT.mem_labels.mpr ⟨e,used,live⟩)))).mpr eqs
      · exact (CNF.evalNAE_congr agrees).trans raw
  · simp [boundedCore,t,ns,within] at hit

theorem smallCore_exact {s : Board} {b : Bool} (hit : smallCore (Joint.normalize s) = some b) :
    b = true ↔ BoardSat (Joint.normalize s) := boundedCore_exact hit

theorem boundedVerdict_exact {cap : Nat} {s : Board} {b : Bool} (hit : boundedVerdict cap s = some b) :
    b = true ↔ BoardSat s :=
  (boundedCore_exact hit).trans (Joint.normalize_sat s)

theorem smallVerdict_exact {s : Board} {b : Bool} (hit : smallVerdict s = some b) :
    b = true ↔ BoardSat s :=
  (smallCore_exact hit).trans (Joint.normalize_sat s)

def finish (s : Board) : Option Bool := (smallVerdict s).orElse (fun _ => Affine.verdict s)

theorem finish_exact {s : Board} {b : Bool} (hit : finish s = some b) :
    b = true ↔ BoardSat s := by
  cases h : smallVerdict s with
  | none => exact Affine.verdict_exact (by simpa [finish,h] using hit)
  | some a => exact smallVerdict_exact (h.trans (by simpa [finish,h] using hit))

def solveBoard (s : Board) : Option Bool :=
  (finish (close s)).orElse (fun _ => Joint.solveBoard s)

theorem solveBoard_exact {s : Board} {b : Bool} (hit : solveBoard s = some b) :
    b = true ↔ BoardSat s := by
  cases h : finish (close s) with
  | none => exact Joint.solveBoard_exact (by simpa [solveBoard,h] using hit)
  | some a => exact (finish_exact (h.trans (by simpa [solveBoard,h] using hit))).trans (close_sat s)

theorem solves_prior {s : Board} {b : Bool} (old : Joint.solveBoard s = some b) :
    solveBoard s = some b := by
  cases h : finish (close s) with
  | none => simp [solveBoard,h,old]
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((finish_exact h).trans (close_sat s)).trans (Joint.solveBoard_exact old).symm
    cases a <;> cases b <;> simp_all [solveBoard]

def solve (f : Formula) : Option Bool := (solveBoard ([],f)).orElse (fun _ => Joint.solve f)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases h : solveBoard ([],f) with
  | none => exact Joint.solve_exact (by simpa [solve,h] using found)
  | some a =>
    have basic := solveBoard_exact (h.trans (by simpa [solve,h] using found))
    simpa [BoardSat,AffineSystem.Holds,CNF.NAESatisfiable] using basic

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev K := encList N
private abbrev W := encList B
private abbrev F := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption B

private theorem smallAccepts_poly :
    ComputableInPolyTime (fun d : (Board × Names) × List Bool => smallAccepts d.1.1 d.1.2 d.2)
      (encPair (encPair M K) W) B := by
  let input := encPair (encPair M K) W
  let ctx := fst input N
  let σ (d : (Board × Names) × List Bool) := value d.1.2 d.2
  have read : ComputableInPolyTime (fun d : ((Board × Names) × List Bool) × Nat => σ d.1 d.2)
      (encPair input N) B :=
    value_poly.comp ((ctx.fst'.snd'.prod ctx.snd').prod (snd input N))
  let board := (fst (encPair M K) W).fst'
  let eval := Joint.evalEquation_poly (enc := input) (a := σ) read
  let allEq := allWithInput (test := fun d r => decide (r.Holds (σ d))) board.fst' eval
  let yes := CNF.computableInPolyTime_eval (σ := σ) board.snd' read
  let no := CNF.computableInPolyTime_eval (σ := fun d x => !(σ d x)) board.snd' (bool_not.comp read)
  exact bool_and' allEq (bool_and' yes no)

theorem boundedVerdict_poly (cap : Nat) : ComputableInPolyTime (boundedVerdict cap) M O := by
  let ns := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  let bs := snd M K
  let fits := unary_le' ((length_list N).comp bs) (const cap)
  let run := anyWithInput (test := fun (d : Board × Names) w => smallAccepts d.1 d.2 w)
    ((assignments_poly cap).comp bs) smallAccepts_poly
  let machine := (fits.ite ((optionSome B).comp run) (const (encOut := O) none)).comp (id'.prod ns)
  have code : ComputableInPolyTime (boundedCore cap) M O :=
    machine.of_enc_eq (fun s => by simp [boundedCore])
  exact code.comp Joint.normalize_poly

theorem smallVerdict_poly : ComputableInPolyTime smallVerdict M O := boundedVerdict_poly 4

theorem verdictOrElse_poly {α : Type} {enc : α ↪ List Bool} {f g : α → Option Bool}
    (first : ComputableInPolyTime f enc O) (fallback : ComputableInPolyTime g enc O) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) enc O :=
  (optionElimWithInput (body := fun (_ : α) b => some b) first fallback
    ((optionSome B).comp (snd enc B))).of_enc_eq (fun x => by cases f x <;> rfl)

theorem solveBoard_poly : ComputableInPolyTime solveBoard M O := by
  have finishCode : ComputableInPolyTime finish M O := verdictOrElse_poly smallVerdict_poly Affine.verdict_poly
  exact verdictOrElse_poly (finishCode.comp close_poly) Joint.solveBoard_poly

theorem solve_poly : ComputableInPolyTime solve C O :=
  verdictOrElse_poly (solveBoard_poly.comp ((const []).prod id')) Joint.solve_poly

#print axioms smallVerdict_exact
#print axioms solveBoard_exact
#print axioms solves_prior
#print axioms solve_exact
#print axioms smallVerdict_poly
#print axioms solveBoard_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed
