import ResidualNAEQuadraticCliqueSymmetricPairMatrixGuard
import ResidualNAEQuadraticCliqueSymmetricPairSupportEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.MatrixGuard

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.LinearAlgebra
open scoped RatTable LinearSystemInput LinearSolveResult
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 2550000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev R := encRat
private abbrev Rs := encList R
private abbrev Rss := encList Rs
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ws := encList encCoupling
private abbrev Data := List Coupling × List Key
private abbrev Stage := List Coupling × (Key × List Key)
private abbrev C := encPair Ws Ks
private abbrev P := encPair K Ks
private abbrev S := encPair Ws P
private abbrev J := encPair U U
private abbrev V := encPair Ws (encPair K K)
private abbrev E := encEnergy

private theorem diagonal_poly : ComputableInPolyTime (fun p : List Coupling × Key => diagonal p.1 p.2)
    (encPair Ws K) R :=
  rat_intCast.comp (intBin_mul' (const (-2)) lock_poly)

private theorem bias_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    (bias p.1 p.2.1 p.2.2 : ℚ)) V R :=
  rat_intCast.comp (intBin_sub' parallel_poly crossed_poly)

private theorem coefficient_poly : ComputableInPolyTime (fun p : Data × (Nat × Nat) =>
    coefficient p.1.1 p.1.2 p.2.1 p.2.2) (encPair C J) R := by
  let src := fst C J
  let ij := snd C J
  let left := listGetDWithInput src.snd' ij.fst' ((0,0) : Key)
  let right := listGetDWithInput src.snd' ij.snd' ((0,0) : Key)
  let diag := diagonal_poly.comp (src.fst'.prod left)
  let before := bias_poly.comp (src.fst'.prod (left.prod right))
  let after := bias_poly.comp (src.fst'.prod (right.prod left))
  exact ((beq ij.fst' ij.snd').ite diag ((unary_lt' ij.fst' ij.snd').ite before after)).of_enc_eq
    (fun p => by simp [coefficient])

private theorem border_entry_poly : ComputableInPolyTime (fun p : Stage × (Nat × Nat) =>
    borderEntry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) (encPair S J) R := by
  let src := fst S J
  let ij := snd S J
  let i := unary_sub' ij.fst' (const 1)
  let j := unary_sub' ij.snd' (const 1)
  let p := src.snd'.fst'
  let ps := src.snd'.snd'
  let q := listGetDWithInput ps j ((0,0) : Key)
  let row := bias_poly.comp (src.fst'.prod (p.prod q))
  let rest := coefficient_poly.comp ((src.fst'.prod ps).prod (i.prod j))
  let iZero := beq ij.fst' (const 0)
  let jZero := beq ij.snd' (const 0)
  exact (iZero.ite (jZero.ite (const (-1)) row) (jZero.ite (const 0) rest)).of_enc_eq
    (fun p => by simp [borderEntry])

theorem system_poly : ComputableInPolyTime
    (fun s : Stage => system s.1 s.2.1 s.2.2) S LinearSystemInput.enc := by
  let ps := (snd Ws P).snd'
  let dim := unary_add' ((length_list K).comp ps) (const 1)
  let outer := unary_range' dim
  let ctx := fst (encPair S U) U
  let j := snd (encPair S U) U
  let cell := border_entry_poly.comp (ctx.fst'.prod (ctx.snd'.prod j))
  have row : ComputableInPolyTime (fun p : Stage × Nat =>
      (List.range (p.1.2.2.length+1)).map (fun j => borderEntry p.1.1 p.1.2.1 p.1.2.2 p.2 j))
      (encPair S U) Rs :=
    mapWithInput (f := fun (p : Stage × Nat) j => borderEntry p.1.1 p.1.2.1 p.1.2.2 p.2 j)
      (outer.comp (fst S U)) cell
  have grid : ComputableInPolyTime (fun p : Stage => (List.range (p.2.2.length+1)).map fun i =>
      (List.range (p.2.2.length+1)).map (fun j => borderEntry p.1 p.2.1 p.2.2 i j)) S Rss :=
    mapWithInput (f := fun (p : Stage) i =>
      (List.range (p.2.2.length+1)).map (fun j => borderEntry p.1 p.2.1 p.2.2 i j)) outer row
  have size : ComputableInPolyTime (fun p : Stage => p.2.2.length+1) S U := dim
  let input := fst S K
  let term := bias_poly.comp (input.fst'.prod (input.snd'.fst'.prod (snd S K)))
  have rhs : ComputableInPolyTime (fun p : Stage => 0 :: p.2.2.map (fun q => (bias p.1 p.2.1 q : ℚ))) S Rs :=
    cons' (const 0) (mapWithInput (f := fun (p : Stage) q => (bias p.1 p.2.1 q : ℚ)) ps term)
  unfold system RowTable.tabulate
  fun_prop

private theorem step_poly : ComputableInPolyTime (fun p : Stage => step p.1 p.2.1 p.2.2) S encBool := by
  have sol : ComputableInPolyTime LinearSolveResult.solution LinearSolveResult.enc (encOption Rs) := by
    fun_prop
  let run := sol.comp (ratSolve_computableInPolyTime.comp system_poly)
  let p := fst S Rs
  let d := diagonal_poly.comp (p.fst'.prod p.snd'.fst')
  let score := listGetDWithInput (snd S Rs) (const (encOut := U) 0) (0 : ℚ)
  have result := optionElimWithInput (body := fun (s : Stage) x =>
    decide (x.getD 0 0 ≤ diagonal s.1 s.2.1)) run (const false) (rat_le' score d)
  exact result.of_enc_eq (fun s => by
    cases h : (ratSolve (system s.1 s.2.1 s.2.2)).solution <;> simp [step,h])

private theorem tails_poly : ComputableInPolyTime (tails (α := Key)) Ks (encList P) := by
  let J := encPair K U
  let src := fst Ks J
  let row := snd Ks J
  let later := listDropWithInput src (unary_add' row.snd' (const 1))
  exact mapWithInput (f := fun (xs : List Key) p => (p.1,xs.drop (p.2+1)))
    (zipIdx K) (row.fst'.prod later)

theorem check_poly : ComputableInPolyTime (fun p : Data => check p.1 p.2) C encBool :=
  allWithInput (test := fun (p : Data) (pt : Key × List Key) => step p.1 pt.1 pt.2)
    (tails_poly.comp (snd Ws Ks)) (step_poly.comp ((fst C P).fst'.prod (snd C P)))

def combinedCheck (es : List Coupling) (ps : List Key) : Bool := check es ps || supportCheck es ps

theorem combined_check_poly : ComputableInPolyTime (fun p : Data => combinedCheck p.1 p.2) C encBool :=
  bool_or' check_poly support_check_poly

def recognizeCombined := recognizeWith combinedCheck

theorem recognize_combined_exact {e q : Energy} (hit : recognizeCombined e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ hit
  intro es ps nd good a
  rcases Bool.or_eq_true_iff.mp good with matrix | support
  · exact check_sound es ps matrix a
  · exact support_check_sound es nd support a

theorem recognize_combined_poly : ComputableInPolyTime recognizeCombined E (encOption E) :=
  recognize_with_poly combined_check_poly

def retractCombined (e : Energy) : Energy := (recognizeCombined e).getD e

theorem retract_combined_exact (e : Energy) : Feasible (retractCombined e) ↔ Feasible e := by
  cases hit : recognizeCombined e with
  | none => simp only [retractCombined,hit,Option.getD_none]
  | some q => simpa only [retractCombined,hit,Option.getD_some] using recognize_combined_exact hit

theorem retract_combined_poly : ComputableInPolyTime retractCombined E E := by
  have route := optionElimWithInput (body := fun (_ : Energy) q => q) recognize_combined_poly
    (id' (encIn := E)) (snd E E)
  exact route.of_enc_eq (fun e => by cases hit : recognizeCombined e <;> simp [retractCombined,hit])

#print axioms check_poly
#print axioms recognize_combined_exact
#print axioms recognize_combined_poly
#print axioms retract_combined_exact
#print axioms retract_combined_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.MatrixGuard
