import ResidualCNFParityEliminationSupportCycles
import ResidualFanoRectanglePairForestOptimum
import ResidualFanoRectanglePairForestNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open CanonicalResidual.AffineRelativeBasis (solveGiven_poly)
open CanonicalResidual.AffineFrameConsequences (hull_poly)

set_option maxHeartbeats 2900000
set_option maxRecDepth 8100
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev S := encParityCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := XORSAT.encoding

private theorem node_poly : ComputableInPolyTime node N N :=
  binary_mul' (const 2) id'

private theorem port_poly : ComputableInPolyTime port N N :=
  binary_add' node_poly (const 1)

theorem labelFrame_poly : ComputableInPolyTime labelFrame S C :=
  (CNF.computableInPolyTime_relabel port_poly).comp toTwoCNF_poly

private theorem wire_poly : ComputableInPolyTime wire E AffineRows.encEqn := by
  let x := fst N N
  let y := snd N N
  let label := port_poly.comp (binary_pair' x y)
  let vars := cons' (node_poly.comp x) (cons' (node_poly.comp y) (cons' label (const [])))
  exact encAffineEquation_mk_polyTime N vars (const false)

theorem wireBoard_poly : ComputableInPolyTime wireBoard Es G := map wire_poly

private theorem hidden_poly : ComputableInPolyTime hidden Es (encList N) := by
  have ends := cons' (node_poly.comp (fst N N)) (cons' (node_poly.comp (snd N N)) (const []))
  exact CanonicalResidual.NAE.listFlatMap_poly ends

theorem cycleBoard_poly : ComputableInPolyTime cycleBoard Es G :=
  AffineRows.project_poly.comp (wireBoard_poly.prod hidden_poly)

theorem prepare_poly : ComputableInPolyTime prepare S (encPair G C) :=
  (cycleBoard_poly.comp supportEdges_poly).prod labelFrame_poly

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) S O := by
  let sat := TwoSAT.computableInPolyTime_solve.comp labelFrame_poly
  let known := hull_poly.comp labelFrame_poly
  let solveCut := (solveGiven_poly k).comp (prepare_poly.prod known)
  exact shapeCheck_poly.ite (sat.ite solveCut (const (some false))) (const none)

def runRaw (k : Nat) (f : CNF Nat) : Option Bool := (compileVisible f).bind (run k)

theorem runRaw_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : runRaw k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : compileVisible f with
  | none => simp [runRaw,found] at hit
  | some g =>
    have result : run k g = some b := by simpa [runRaw,found] using hit
    rw [run_exact result]
    constructor
    · rintro ⟨a,fit⟩
      obtain ⟨model,sat,_⟩ := (compileVisible_exact f found a).mp fit
      exact ⟨model,sat⟩
    · rintro ⟨a,sat⟩
      exact ⟨a,(compileVisible_exact f found a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem runRaw_poly (k : Nat) : ComputableInPolyTime (runRaw k) C O := by
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C S))
  exact machine.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

theorem runRaw_retains {f : CNF Nat} {b : Bool} (k : Nat) (old : solveRaw f = some b) :
    runRaw k f = some b := by
  cases found : compileVisible f with
  | none => simp [solveRaw,found] at old
  | some g =>
    have oldData : solveForest g = some b := by simpa [solveRaw,found] using old
    simp [runRaw,found,run_retains k oldData]

namespace SignedNAE

open CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring
open PairForest (deck covers_iff_two)

theorem deck_covers (f : CNF Nat) : PairForest.covers (deck f) f = true := by
  rw [covers_iff_two]
  intro c hc
  have all : ∀ e ∈ PairForest.triangle c, (deck f).contains e = true := fun e used =>
    List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨c,hc,used⟩)
  rw [List.countP_eq_length_filter,List.filter_eq_self.mpr all]
  simp [PairForest.triangle]

def fallback (k : Nat) (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then run k (PairForest.compile (deck f) f) else none

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (PairForest.solve f).orElse (fun _ => fallback k f)

theorem fallback_exact {k : Nat} {f : CNF Nat} {b : Bool} (got : fallback k f = some b) :
    b = true ↔ f ∈ NAEEUThreeSAT := by
  unfold fallback at got
  split at got
  · rename_i passed
    have proper := (EUThreeSAT.syntaxCheck_iff f).mp passed
    rw [run_exact got]
    change (∃ a, parityEval (PairForest.compile (deck f) f) a = true) ↔
      f.IsExactThreeDistinct ∧ ∃ a, f.evalNAE a = true
    simp only [PairForest.compile_eval proper (deck_covers f),proper,true_and]
  · cases got

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (got : solve k f = some b) :
    b = true ↔ f ∈ NAEEUThreeSAT := by
  cases prev : PairForest.solve f with
  | none => exact fallback_exact (by simpa [solve,prev] using got)
  | some old =>
    have equal : old = b := by simpa [solve,prev] using got
    subst old
    exact PairForest.solve_exact prev

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (old : PairForest.solve f = some b) :
    solve k f = some b := by simp [solve,old]

theorem solve_shifted_exact {k : Nat} {f : CNF Nat} {b : Bool}
    (proper : f.IsExactThreeDistinct) (got : solve k f = some b) :
    b = true ↔ (BinaryHeader.shifted f).Satisfiable := by
  rw [solve_exact got,BinaryHeader.shifted_sat,
    CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.encode_exact proper]
  exact ⟨And.right,fun h => ⟨proper,h⟩⟩

theorem fallback_poly (k : Nat) : ComputableInPolyTime (fallback k) C O := by
  have encoded := PairForest.compile_poly.comp (id'.prod PairForest.deck_poly)
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite ((run_poly k).comp encoded) (const none)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O := by
  have takeOld := (optionSome B).comp (snd C B)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    PairForest.solve_poly (fallback_poly k) takeOld
  exact machine.of_enc_eq (fun f => by unfold solve; cases PairForest.solve f <;> rfl)

end SignedNAE
end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles
