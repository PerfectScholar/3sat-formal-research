import ResidualBinaryPairScanNative
import ResidualBinaryPairBarrier
import ResidualBinaryPairDecomposition

/-! Use pair discovery in the full encoded decision and localize its fallback. -/
namespace CanonicalResidual.BinaryPairScan

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

def prepare (f : CNF Nat) : State := saturate (LocalBinary.saturate f)

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) :
    (LocalBinary.output (prepare f)).eval a = f.eval a := by
  have previous := LocalBinary.saturate_preserves f a
  exact ((saturate_preserves _ previous.1).2.2 a).trans previous.2

private theorem prepare_width (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    ∀ c ∈ LocalBinary.output (prepare f), c.length ≤ 3 := by
  have safe := saturate_preserves (LocalBinary.saturate f) (LocalBinary.saturate_preserves f (fun _ => false)).1
  intro r used
  rcases List.mem_append.mp used with b | todo
  · exact (safe.1 _ b).trans (by decide)
  · exact LocalBinary.saturate_width f width r (List.mem_append_right _ (safe.2.1 todo))

def tryGroups (f : CNF Nat) : Option Bool := (BatchBinary.run (prepare f)).map TwoSAT.solve

theorem tryGroups_poly : ComputableInPolyTime tryGroups encCNF (encOption encBool) :=
  optionMapWithInput (f := fun (_ : CNF Nat) g => TwoSAT.solve g)
    (BatchBinary.run_poly.comp (saturate_poly.comp LocalBinary.saturate_poly))
    (TwoSAT.computableInPolyTime_solve.comp (snd encCNF encCNF))

private theorem binary_answer (f g : CNF Nat) (has : BatchBinary.run (prepare f) = some g) :
    TwoSAT.solve g = true ↔ f.Satisfiable := by
  have found := BatchBinary.run_sound has
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  have equivalent : g.Satisfiable ↔ f.Satisfiable := by
    apply exists_congr
    intro a
    rw [found.2 a]
    change (LocalBinary.output (prepare f)).eval a = true ↔ f.eval a = true
    rw [prepare_eval]
  exact (and_iff_right found.1).trans equivalent

theorem tryGroups_sound (f : CNF Nat) (b : Bool) (answer : tryGroups f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : BatchBinary.run (prepare f) with
  | none => simp [tryGroups,h] at answer
  | some g =>
    have eq : TwoSAT.solve g = b := by simpa [tryGroups,h] using answer
    rw [← eq]
    exact binary_answer f g h

theorem answers_ready (f : CNF Nat)
    (ready : Ready (LocalBinary.saturate f).1 (LocalBinary.saturate f).2) :
    ∃ b, tryGroups f = some b := by
  have before := (LocalBinary.saturate_preserves f (fun _ => false)).1
  have width := (saturate_preserves (LocalBinary.saturate f) before).1
  have empty : (prepare f).2 = [] := clears_ready _ before ready
  have good : BatchBinary.shape (prepare f) = true :=
    (BatchBinary.shape_iff _).mpr ⟨width,by simp [empty]⟩
  have cap : 3^(prepare f).2.length ≤ BatchBinary.capacity (prepare f) := by
    unfold BatchBinary.capacity
    rw [empty]
    exact Nat.one_le_pow _ _ (by simp)
  have closed : BoundaryStates.MajorityClosed
      (fun x => CNF.eval x ((prepare f).1 ++ (prepare f).2) = true) := by
    rw [empty,List.append_nil]
    exact BinaryCoreSummary.widthTwo_majority _ width
  obtain ⟨g,found⟩ := BatchBinary.run_complete good cap ((SemanticBinary.exact_binary_iff _).mpr closed)
  exact ⟨TwoSAT.solve g,by simp [tryGroups,found]⟩

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

def decideWithPairs (k cap : Nat) (f : CNF Nat) : Bool :=
  if widthTest f then
    let s := prepare f
    match BatchBinary.run s with
    | some g => TwoSAT.solve g
    | none => InterfaceRepairs.decideWithRepairs k cap (LocalBinary.output s)
  else false

theorem decideWithPairs_correct (k cap : Nat) (f : CNF Nat) :
    decideWithPairs k cap f = true ↔ f ∈ ThreeSAT := by
  have tested : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [widthTest,List.all_eq_true]
  cases guard : widthTest f with
  | false =>
    have wide : ¬(∀ r ∈ f, r.length ≤ 3) := by rw [← tested,guard]; decide
    simp [decideWithPairs,guard,ThreeSAT,wide]
  | true =>
    have width := tested.mp guard
    have member : f ∈ ThreeSAT ↔ f.Satisfiable := and_iff_right width
    rw [member]
    simp only [decideWithPairs,guard,ite_true]
    cases answer : BatchBinary.run (prepare f) with
    | some g => exact binary_answer f g answer
    | none =>
      change InterfaceRepairs.decideWithRepairs k cap (LocalBinary.output (prepare f)) = true ↔ f.Satisfiable
      rw [InterfaceRepairs.decideWithRepairs_correct]
      have language : LocalBinary.output (prepare f) ∈ ThreeSAT ↔
          (LocalBinary.output (prepare f)).Satisfiable :=
        and_iff_right (prepare_width f width)
      rw [language]
      exact exists_congr fun a => by rw [prepare_eval f a]

private theorem wide_lower (n : Nat) (large : 3 ≤ n) : (n+1)^2 < 3^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      (3+(k+1)+1)^2 ≤ (3+k+1)^2 * 3 := by nlinarith
      _ < 3^(3+k)*3 := Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by decide)
      _ = 3^(3+(k+1)) := by rw [← Nat.add_assoc (3 : Nat) k 1,pow_succ]

private theorem lower_normalization (f : CNF Nat) : 13 ≤ (SupportBlindReduction.reduceThreeSAT f).length := by
  have native (g : CNF Nat) : 13 ≤ (SupportBlindReduction.native g).length := by
    unfold SupportBlindReduction.native CNF.relabel
    simp only [List.length_append,List.length_map,DistinctSupportPins.pins_length]
    omega
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> exact native _

theorem prepared_distinct_fixed (g : CNF Nat) (shape : DistinctSupports.DistinctThree g) :
    prepare g = ([],g) := by
  have local_ := LocalBinary.fixed_of_distinct_rows g shape.1
  change saturate (LocalBinary.saturate g) = ([],g)
  rw [LocalBinary.saturate_of_fixed g local_,saturate_fixed_input (distinct_fixed g shape)]
  exact start_ternary g (fun r used => (shape.1 r used).1)

theorem prepared_native_fixed (f : CNF Nat) :
    prepare (SupportBlindReduction.reduceThreeSAT f) = ([],SupportBlindReduction.reduceThreeSAT f) :=
  prepared_distinct_fixed _ (SupportBlindReduction.reduceThreeSAT_shape f)

theorem distinct_falls_through (g : CNF Nat) (shape : DistinctSupports.DistinctThree g)
    (enough : 3 ≤ g.length) : tryGroups g = none := by
  have over := wide_lower g.length enough
  have fail : BatchBinary.run ([],g) = none :=
    BatchBinary.run_refuses_excess (q := ([],g)) (fun r hr => (shape.1 r hr).1)
      (by simpa [BatchBinary.capacity] using over)
  rw [tryGroups,prepared_distinct_fixed g shape]
  change (BatchBinary.run ([],g)).map TwoSAT.solve = none
  simp only [fail,Option.map_none]

theorem native_falls_through (f : CNF Nat) : tryGroups (SupportBlindReduction.reduceThreeSAT f) = none :=
  distinct_falls_through _ (SupportBlindReduction.reduceThreeSAT_shape f) ((by decide : 3 ≤ 13).trans
    (lower_normalization f))

def FallbackSAT : Set (CNF Nat) := {f | tryGroups f = none ∧ f ∈ ThreeSAT}

theorem fallbackSAT_npHard : NPHard encCNF FallbackSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨SupportBlindReduction.reduceThreeSAT,SupportBlindReduction.reduceThreeSAT_poly,fun f => ?_⟩
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have correct := SupportBlindReduction.reduceThreeSAT_correct f
  change f ∈ ThreeSAT ↔ tryGroups (SupportBlindReduction.reduceThreeSAT f) = none ∧
    SupportBlindReduction.reduceThreeSAT f ∈ ThreeSAT
  exact ⟨fun yes => ⟨native_falls_through f,fun c hc => (shape.1 c hc).1.le,(correct.mp yes).2⟩,
    fun yes => correct.mpr ⟨shape,yes.2.2⟩⟩

end CanonicalResidual.BinaryPairScan

#print axioms CanonicalResidual.BinaryPairScan.tryGroups_poly
#print axioms CanonicalResidual.BinaryPairScan.answers_ready
#print axioms CanonicalResidual.BinaryPairScan.decideWithPairs_correct
#print axioms CanonicalResidual.BinaryPairScan.fallbackSAT_npHard
