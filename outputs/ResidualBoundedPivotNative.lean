import ResidualBoundedPivot
import ResidualPairProjectionNative
import ResidualUniqueAutarky
import PvsNPNativeBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! The pivot search and its whole saturation run on binary-encoded CNF. -/
namespace CanonicalResidual.BoundedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := encPair encCNF encNat
private abbrev encStage := encPair encBool encCNF

private theorem endpoints_poly : ComputableInPolyTime endpoints encInput PairProjection.encInput := by
  let name := snd encCNF encNat
  exact (fst encCNF encNat).prod (name.prod name)

theorem localRows_poly : ComputableInPolyTime localRows encInput encCNF :=
  PairProjection.localRows_poly.comp endpoints_poly

theorem phase_poly (b : Bool) :
    ComputableInPolyTime (fun p : Input => phase p b) encInput encCNF :=
  TwoTerminal.restrict_poly.comp (localRows_poly.prod ((snd encCNF encNat).prod (const b)))

theorem summary_poly : ComputableInPolyTime summary encInput encCNF := by
  have distributed := CrossingProjection.resolve_poly.comp ((phase_poly false).prod (phase_poly true))
  exact (ComputableInPolyTime.map (AutarkyProfile.dedup_poly encLit)).comp distributed

theorem output_poly : ComputableInPolyTime output encInput encCNF :=
  listAppend' (PairProjection.outsideRows_poly.comp endpoints_poly) summary_poly

private def withinThree (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem withinThree_poly : ComputableInPolyTime withinThree encCNF encBool := by
  unfold withinThree
  fun_prop

theorem admissible_poly : ComputableInPolyTime admissible encInput encBool := by
  let length := length_list encRow
  have count := unary_mul' (length.comp (phase_poly false)) (length.comp (phase_poly true))
  exact (unary_lt' count (length.comp localRows_poly)).ite (withinThree_poly.comp summary_poly) (const false)

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f v => admissible (f,v))
    (CNF.computableInPolyTime_vars encNat) admissible_poly

theorem advance_poly : ComputableInPolyTime advance encStage encStage := by
  let formula := snd encBool encCNF
  let read := (fst encStage encNat).snd'.prod (snd encStage encNat)
  have hit : ComputableInPolyTime (fun p : Stage × Nat => (false,output (p.1.2,p.2)))
      (encPair encStage encNat) encStage :=
    (const false).prod (output_poly.comp read)
  have scan := optionElimWithInput (body := fun (s : Stage) v => (false,output (s.2,v)))
    (pick_poly.comp formula) ((const true).prod formula) hit
  exact (fst encBool encCNF).ite id' scan

private def invariant (f : CNF Nat) (_ : Nat) (s : Stage) : Prop :=
  finishedSound s ∧ s.2.length ≤ f.length ∧ s.2.flatten ⊆ f.flatten ∧
    ∀ r ∈ s.2, r ∈ f ∨ r.length ≤ 3

private theorem initial (f : CNF Nat) : invariant f 0 (false,f) :=
  ⟨by simp [finishedSound], le_rfl, (fun _ hl => hl), (fun _ hr => Or.inl hr)⟩

private theorem advance_invariant {f : CNF Nat} {n : Nat} {s : Stage} (h : invariant f n s) :
    invariant f (n+1) (advance s) := by
  obtain ⟨sound, count, literals, rows⟩ := h
  refine ⟨advance_sound sound, ?_, ?_, ?_⟩ <;> rw [advance_formula sound]
  · exact (reduce_length _).trans count
  · exact fun _ hl => literals (reduce_literals _ hl)
  · intro r hr
    exact (reduce_row_cases hr).elim (rows r) Or.inr

private def stageSize (f : CNF Nat) : Nat :=
  let n := (encCNF f).length
  n * (12*n + 7) + 3

private theorem stageSize_poly : PolyBounded (fun f => (encCNF f).length) stageSize :=
  (PolyBounded.self.mul (((PolyBounded.const 12).mul PolyBounded.self).add (.const 7))).add (.const 3)

private theorem stageSize_bound (f : CNF Nat) {n : Nat} {s : Stage} (good : invariant f n s) :
    (encStage s).length ≤ stageSize f := by
  obtain ⟨_, count, literals, rows⟩ := good
  let inputBits := (encCNF f).length
  have litSize (r : Clause Nat) (hr : r ∈ s.2) (l : Literal Nat) (hl : l ∈ r) :
      (encLit l).length ≤ inputBits := by
    obtain ⟨original, originalIn, found⟩ := List.mem_flatten.mp
      (literals (List.mem_flatten.mpr ⟨r,hr,hl⟩))
    exact (length_le_encList_of_mem encLit found).trans (length_le_encList_of_mem encRow originalIn)
  have rowSize (r : Clause Nat) (hr : r ∈ s.2) : (encRow r).length ≤ 6*inputBits + 3 := by
    rcases rows r hr with old | width
    · have bound : (encRow r).length ≤ inputBits := length_le_encList_of_mem encRow old
      omega
    · have bound := length_encList_le encLit r (litSize r hr)
      have cap : (encRow r).length ≤ 3 * (2*inputBits+1) :=
        bound.trans (Nat.mul_le_mul_right (2*inputBits+1) width)
      omega
  have formulaSize : (encCNF s.2).length ≤ s.2.length * (2*(6*inputBits+3)+1) :=
    length_encList_le encRow s.2 rowSize
  have countBits : s.2.length ≤ inputBits := count.trans (length_le_length_encList encRow f)
  have cap := formulaSize.trans (Nat.mul_le_mul_right (2*(6*inputBits+3)+1) countBits)
  rw [show 2*(6*inputBits+3)+1 = 12*inputBits+7 by omega] at cap
  change (encPair encBool encCNF s).length ≤ _
  rw [length_encPair]
  simp only [encBool_apply, List.length_singleton]
  change 2*1+1 + (encCNF s.2).length ≤ inputBits * (12*inputBits+7) + 3
  simpa only [Nat.add_comm 3] using Nat.add_le_add_right cap 3

theorem prepareState_poly : ComputableInPolyTime prepareState encCNF encStage := by
  have rounds := unary_add' (length_list encRow) (const 1)
  have init : ComputableInPolyTime (fun f : CNF Nat => (false,f)) encCNF encStage :=
    (const false).prod id'
  exact (iterate_spec rounds init advance_poly invariant initial
    (fun _ _ _ _ h => advance_invariant h) stageSize_poly
    (fun f _ _ _ h => stageSize_bound f h)).1

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  (snd encBool encCNF).comp prepareState_poly

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, (∀ r ∈ f, r.length ≤ 3) → pick f = none → (ask f = true ↔ f.Satisfiable))
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc := by
  let run (f : CNF Nat) := if withinThree f then ask (prepare f) else false
  have program : ComputableInPolyTime run encCNF encBool :=
    withinThree_poly.ite (native.comp prepare_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider run program _ enc
  intro f
  have test : withinThree f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [withinThree, List.all_eq_true]
  change run f = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← test]
  by_cases yes : withinThree f = true
  · have result := (correct (prepare f) (prepare_width (test.mp yes)) (prepare_fixed f)).trans
      (prepare_sat f)
    simpa [run, yes] using result
  · simp [run, yes]

end CanonicalResidual.BoundedPivot

#print axioms CanonicalResidual.BoundedPivot.summary_poly
#print axioms CanonicalResidual.BoundedPivot.pick_poly
#print axioms CanonicalResidual.BoundedPivot.prepareState_poly
#print axioms CanonicalResidual.BoundedPivot.prepare_poly
#print axioms CanonicalResidual.BoundedPivot.P_eq_NP_of_fixed_solver
