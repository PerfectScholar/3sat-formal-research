import AffineConditionalSyndromeForestDense
import AffineConditionalSyndromeOverlapDenseNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev T := encBool
private abbrev I := encInstance
private abbrev J := encPair U U
private abbrev A := encPair B J
private abbrev O := encOption T
private abbrev F := encPair U B

private theorem maxList_poly : ComputableInPolyTime (fun xs : List Nat => xs.foldl max 0) (encList N) N := by
  let E := encList N
  let args := fst (encPair E N) N
  let n := snd (encPair E N) N
  have add : ComputableInPolyTime (fun q : (List Nat × Nat) × Nat => max q.1.2 q.2)
      (encPair (encPair E N) N) N := by
    apply ((binary_le' args.snd' n).ite n args.snd').of_enc_eq
    intro q
    by_cases h : q.1.2 ≤ q.2
    · simp [h]
    · simp [h,max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))]
  refine foldlWithInput_of_bounded_growth (encA := N) (encL := E) (encB := N)
    (list := id) (step := fun (_ : List Nat) acc v => max acc v) (const 0)
    ⟨id',add,inferInstance,inferInstance⟩ (growth := fun xs => (E xs).length) ⟨PolyBounded.self,?_⟩
  intro src acc x used
  have bound : (N x).length ≤ (E src).length := length_le_encList_of_mem N used
  by_cases le : acc ≤ x
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left (Nat.le_of_not_ge le)]
    omega

attribute [local irreducible] bases pairRedundant credit

private theorem edgeCredit_poly : ComputableInPolyTime
    (fun q : Blocks × (Nat × Nat) => edgeCredit q.1 q.2.1 q.2.2) A N := by
  let args := (bases_poly.comp (fst B J)).prod (snd B J)
  exact (pairRedundant_poly.comp args).ite credit_poly (const 0)

attribute [local irreducible] edgeCredit

theorem incoming_poly : ComputableInPolyTime (fun q : Blocks × Nat => incoming q.1 q.2)
    (encPair B U) N := by
  let args := fst (encPair B U) U
  let earlier := snd (encPair B U) U
  let credits := mapWithInput (f := fun (q : Blocks × Nat) i => edgeCredit q.1 i q.2)
    (range.comp (snd B U)) (edgeCredit_poly.comp (args.fst'.prod (earlier.prod args.snd')))
  exact maxList_poly.comp credits

attribute [local irreducible] incoming

theorem forestCredit_poly : ComputableInPolyTime forestCredit B N := by
  let js := range.comp ((length_list S).comp bases_poly)
  exact binary_sum.comp (mapWithInput (f := incoming) js incoming_poly)

attribute [local irreducible] forestCredit normalized redundant expense rankTotal

theorem recognizesForest_poly :
    ComputableInPolyTime (fun q : Nat × Blocks => recognizesForest q.1 q.2) F T := by
  let total := binary_two_pow.comp rankTotal_poly
  let good := bool_and' (redundant_poly.comp bases_poly)
    (binary_lt' expense_poly (binary_add' total forestCredit_poly))
  exact good.comp normalized_poly

attribute [local irreducible] recognizesForest checkSpan

theorem askForest_poly : ComputableInPolyTime askForest I O := by
  let yes := recognizesForest_poly.comp ((length_bits.comp (fst W B)).prod (snd W B))
  exact yes.ite ((optionSome T).comp checkSpan_poly) (const none)

private def forestVia (f : CNF Nat) : Option Bool := askForest (RePair.close (RePair.staged f))

private theorem forestVia_poly : ComputableInPolyTime forestVia encCNF O :=
  askForest_poly.comp (RePair.close_poly.comp RePair.staged_poly)

private theorem forestVia_exact {f : CNF Nat} {b : Bool} (out : forestVia f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (askForest_exact out).trans ((RePair.close_exact _).trans (RePair.staged_exact f))

def probeForestCap (cap : Nat) (f : CNF Nat) : Option Bool :=
  (forestVia f).orElse (fun _ => RePair.probeCap cap f)

def probeForest (f : CNF Nat) : Option Bool :=
  (forestVia f).orElse (fun _ => RePair.probe f)

private theorem forest_fallback_exact {f : CNF Nat} {backup : Option Bool} {b : Bool}
    (sound : ∀ {a}, backup = some a → (a = true ↔ f ∈ ThreeSAT))
    (out : (forestVia f).orElse (fun _ => backup) = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases hit : forestVia f with
  | some v =>
    have same : v = b := by simpa [hit] using out
    subst b
    exact forestVia_exact hit
  | none => exact sound (by simpa [hit] using out)

theorem probeForestCap_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : probeForestCap cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := forest_fallback_exact (RePair.probeCap_exact (cap := cap) (f := f)) out

theorem probeForest_exact {f : CNF Nat} {b : Bool} (out : probeForest f = some b) :
    b = true ↔ f ∈ ThreeSAT := forest_fallback_exact (RePair.probe_exact (f := f)) out

private theorem probe_fallback_poly {α : Type} {E : α ↪ List Bool} {f : α → CNF Nat} {old : α → Option Bool}
    (source : ComputableInPolyTime f E encCNF) (backup : ComputableInPolyTime old E O) :
    ComputableInPolyTime (fun x => (forestVia (f x)).orElse (fun _ => old x)) E O :=
  (optionElimWithInput (body := fun (_ : α) b => some b) (forestVia_poly.comp source) backup
    ((optionSome T).comp (snd E T))).of_enc_eq
    (fun x => by simp only [Function.comp_apply]; cases forestVia (f x) <;> rfl)

theorem probeForest_poly : ComputableInPolyTime probeForest encCNF O :=
  probe_fallback_poly id' RePair.probe_poly

theorem probeForestCap_poly : ComputableInPolyTime (fun q : Nat × CNF Nat => probeForestCap q.1 q.2)
    (encPair U encCNF) O :=
  probe_fallback_poly (snd U encCNF) RePair.probeCap_poly

theorem P_eq_NP_if_forest_total (total : ∀ f, ∃ b, probeForest f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probeForest f).getD false)
    (optionGetDWithInput probeForest_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out,Option.getD_some] using (probeForest_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
