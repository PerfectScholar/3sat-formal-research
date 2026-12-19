import ResidualAffineCoverAliasContactClosure
import ResidualAffineCoverAliasContactLearningNative
import PvsNPNativeBridge

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 9500
set_option maxHeartbeats 1800000

private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair B C

private theorem subset_check_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains)
      (encPair R R) B := by
  let reading := encPair R R
  exact allWithInput (fst R R) (contains (fst reading L).snd' (snd reading L))

theorem covers_poly : ComputableInPolyTime covers (encPair C R) B := by
  let reading := encPair C R
  have pair := (snd reading R).prod (fst reading R).snd'
  exact anyWithInput (fst C R) (subset_check_poly.comp pair)

theorem fresh_poly : ComputableInPolyTime fresh C C := by
  have unique := AutarkyProfile.uniqueRows_poly.comp learned_poly
  exact filterWithInput (encIn := C) (encA := R)
    (test := fun f r => !covers (f,r)) unique (bool_not.comp covers_poly)

theorem advance_poly : ComputableInPolyTime advance C C :=
  listAppend' id' fresh_poly

theorem quota_poly : ComputableInPolyTime quota C encUnary := by
  have names := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact unary_mul' ((unary_pow 3).comp names) (const 8)

private def looseRows (n : Nat) : Nat := n + n^3 * 8

private def bitBudget (f : CNF Nat) : Nat :=
  let n := (C f).length
  (4*n+2)*((n+3)*looseRows n)+looseRows n

theorem iterate_encoding_bound (f : CNF Nat) (n : Nat) :
    (C (advance^[n] f)).length ≤
      (4*(C f).length+2)*(((C f).length+3)*looseRows (C f).length)+looseRows (C f).length := by
  let g := advance^[n] f
  let bits := (C f).length
  have count : f.distinctVars.length ≤ bits := by
    rw [CNF.length_distinctVars]
    exact (CNF.numVars_le_length_vars _).trans (SAT.length_vars_le f)
  have total : g.length ≤ looseRows bits := by
    have raw : f.length ≤ bits := length_le_length_encList R f
    have raised := Nat.mul_le_mul_right 8 (Nat.pow_le_pow_left count 3)
    exact (iterate_length f n).trans (Nat.add_le_add raw raised)
  have inputWidth (r : Clause Nat) (hr : r ∈ f) : r.length ≤ bits+3 :=
    ((length_le_length_encList L r).trans (length_le_encList_of_mem R hr)).trans (Nat.le_add_right _ _)
  have width := iterate_width f n (bits+3) (by omega) inputWidth
  have literals := (CNF.length_vars_le_mul_length width).trans (Nat.mul_le_mul_left _ total)
  exact (HornPair.formula_encoding_from_names (iterate_names f n)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ literals) total)

private theorem bitBudget_poly : PolyBounded (fun f => (C f).length) bitBudget := by
  let norm (f : CNF Nat) := (C f).length
  have input : PolyBounded norm norm := PolyBounded.self
  have rows : PolyBounded norm (fun f => looseRows (norm f)) :=
    input.add ((input.pow 3).mul (.const 8))
  have tableSize : PolyBounded norm (fun f => (norm f+3)*looseRows (norm f)) :=
    (input.add (.const 3)).mul rows
  have price : PolyBounded norm (fun f => 4*norm f+2) := ((PolyBounded.const 4).mul input).add (.const 2)
  exact (price.mul tableSize).add rows

theorem drive_poly : ComputableInPolyTime drive S S := by
  let old := fst C C
  let extra := snd C C
  have output := ((listIsEmpty' R).comp extra).prod (listAppend' old extra)
  have step := output.comp (id'.prod fresh_poly)
  exact (fst B C).ite id' (step.comp (snd B C))

theorem close_poly : ComputableInPolyTime close C C := by
  have init : ComputableInPolyTime (fun f : CNF Nat => (false,f)) C S := (const false).prod id'
  have storage (f : CNF Nat) (n : Nat) : (S (drive^[n] (false,f))).length ≤ bitBudget f + 3 := by
    have size : (C (drive^[n] (false,f)).2).length ≤ bitBudget f := by
      rw [(drive_iterate f n).1]
      exact iterate_encoding_bound f n
    rw [length_encPair]
    cases flag : (drive^[n] (false,f)).1 <;>
      change 3 + (C (drive^[n] (false,f)).2).length ≤ _ <;>
      omega
  have run := ComputableInPolyTime.iterate quota_poly init drive_poly
    (bitBudget_poly.add (.const 3)) (fun f n _ => storage f n)
  exact (snd B C).comp run

def Terminal (f : CNF Nat) : Prop := (∀ r ∈ f,r.length ≤ 3) ∧ advance f = f

private def widthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthCheck_exact (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

private theorem widthCheck_poly : ComputableInPolyTime widthCheck C B :=
  allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))

theorem close_terminal {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : Terminal (close f) := by
  refine ⟨?_,close_fixed f⟩
  rw [close_iterate]
  exact iterate_width f (quota f) 3 (Nat.le_refl 3) width

theorem P_eq_NP_of_terminal_solver (decideTerminal : CNF Nat → Bool)
    (native : ComputableInPolyTime decideTerminal C B)
    (correct : ∀ g,Terminal g → (decideTerminal g = true ↔ g.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let decideThree (f : CNF Nat) := if widthCheck f then decideTerminal (close f) else false
  have cost : ComputableInPolyTime decideThree C B := widthCheck_poly.ite (native.comp close_poly) (const false)
  refine PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideThree cost (fun f => ?_) enc
  change (if widthCheck f then decideTerminal (close f) else false) = true ↔
    (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_exact]
  by_cases guard : widthCheck f = true
  · have agreement := (correct _ (close_terminal ((widthCheck_exact f).mp guard))).trans
        (exists_congr (fun a => by rw [close_eval]))
    simpa [guard,CNF.Satisfiable] using agreement
  · simp [guard]

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Closure
