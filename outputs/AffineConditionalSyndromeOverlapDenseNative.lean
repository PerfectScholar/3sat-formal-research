import AffineConditionalSyndromeOverlapDense
import AffineConditionalSyndromeJointDenseNative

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
private abbrev Tagged := encPair S U

private theorem outsidePair_poly :
    ComputableInPolyTime (fun q : Blocks × (Nat × Nat) => outsidePair q.1 q.2) A S := by
  let q := fst A Tagged
  let row := snd A Tagged
  let first := bne row.snd' q.snd'.fst'
  let second := bne row.snd' q.snd'.snd'
  let sorted := (zipIdx S).comp (fst B J)
  let kept := filterWithInput (test := fun (p : Blocks × (Nat × Nat)) (r : Options × Nat) =>
    r.2 != p.2.1 && r.2 != p.2.2) sorted (bool_and' first second)
  exact (flatten W).comp ((map (fst S U)).comp kept)

attribute [local irreducible] outsidePair inSpan

set_option maxHeartbeats 650000 in
theorem pairRedundant_poly :
    ComputableInPolyTime (fun q : Blocks × (Nat × Nat) => pairRedundant q.1 q.2) A T := by
  let gs := fst B J
  let pos := snd B J
  let rows := listAppend' (listGetDWithInput gs pos.fst' []) (listGetDWithInput gs pos.snd' [])
  let check : ComputableInPolyTime (fun q : (Blocks × (Nat × Nat)) × Bits => inSpan (outsidePair q.1.1 q.1.2) q.2)
      (encPair A W) T := inSpan_poly.comp ((outsidePair_poly.comp (fst A W)).prod (snd A W))
  exact allWithInput (test := fun (q : Blocks × (Nat × Nat)) r => inSpan (outsidePair q.1 q.2) r)
    rows check

private abbrev BudgetValues := Nat × Nat × Nat × Nat × Nat
private abbrev EncBudgetValues := encPair U (encPair U (encPair U (encPair U U)))

private theorem rebate_poly : ComputableInPolyTime (fun q : BudgetValues =>
    rebate q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) EncBudgetValues N := by
  let R := fst U (encPair U (encPair U (encPair U U)))
  let data := snd U (encPair U (encPair U (encPair U U)))
  let r := data.snd'.fst'
  let s := data.snd'.snd'.snd'
  let gapOne := binary_sub' (binary_two_pow.comp r) (unary_to_binary.comp data.fst')
  let gapTwo := binary_sub' (binary_two_pow.comp s) (unary_to_binary.comp data.snd'.snd'.fst')
  let scale := binary_two_pow.comp (unary_sub' R (unary_add' r s))
  exact binary_mul' (binary_mul' gapOne gapTwo) scale

attribute [local irreducible] bases normalized rankTotal rebate expense pairRedundant

theorem credit_poly : ComputableInPolyTime (fun q : Blocks × (Nat × Nat) => credit q.1 q.2) A N := by
  let src := fst B J
  let idx := snd B J
  let gs := bases_poly.comp src
  let len := length_list W
  let l := len.comp (listGetDWithInput src idx.fst' [])
  let r := len.comp (listGetDWithInput src idx.snd' [])
  let lr := len.comp (listGetDWithInput gs idx.fst' [])
  let rr := len.comp (listGetDWithInput gs idx.snd' [])
  exact rebate_poly.comp ((rankTotal_poly.comp src).prod (l.prod (lr.prod (r.prod rr))))

attribute [local irreducible] credit

set_option maxHeartbeats 650000 in
private theorem creditEligible_poly :
    ComputableInPolyTime (fun q : Blocks × (Nat × Nat) => creditEligible q.1 q.2) A T := by
  let src := fst B J
  let ij := snd B J
  let joint := pairRedundant_poly.comp ((bases_poly.comp src).prod ij)
  let total := binary_two_pow.comp (rankTotal_poly.comp src)
  let room := binary_lt' (expense_poly.comp src) (binary_add' total credit_poly)
  exact bool_and' (bool_and' (unary_lt' ij.fst' ij.snd') joint) room

attribute [local irreducible] creditEligible RePair.candidates redundant

theorem recognizesOverlap_poly :
    ComputableInPolyTime (fun q : Nat × Blocks => recognizesOverlap q.1 q.2) F T := by
  let positions := RePair.candidates_poly.comp ((length_list S).comp bases_poly)
  let found := anyWithInput (test := creditEligible) positions creditEligible_poly
  exact (bool_and' (redundant_poly.comp bases_poly) found).comp normalized_poly

attribute [local irreducible] recognizesOverlap checkSpan

theorem askOverlap_poly : ComputableInPolyTime askOverlap I O := by
  let yes := recognizesOverlap_poly.comp ((length_bits.comp (fst W B)).prod (snd W B))
  exact yes.ite ((optionSome T).comp checkSpan_poly) (const none)

private def overlapVia (f : CNF Nat) : Option Bool := askOverlap (RePair.close (RePair.staged f))

private theorem overlapVia_poly : ComputableInPolyTime overlapVia encCNF O :=
  askOverlap_poly.comp (RePair.close_poly.comp RePair.staged_poly)

private theorem overlapVia_exact {f : CNF Nat} {b : Bool} (out : overlapVia f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (askOverlap_exact out).trans ((RePair.close_exact _).trans (RePair.staged_exact f))

def probeOverlapCap (cap : Nat) (f : CNF Nat) : Option Bool :=
  (overlapVia f).orElse (fun _ => probeCap cap f)

def probeOverlap (f : CNF Nat) : Option Bool :=
  (overlapVia f).orElse (fun _ => probe f)

private theorem orElse_exact {f : CNF Nat} {backup : Option Bool} {b : Bool}
    (sound : ∀ {bit}, backup = some bit → (bit = true ↔ f ∈ ThreeSAT))
    (out : (overlapVia f).orElse (fun _ => backup) = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases hit : overlapVia f with
  | some v =>
    have equal : v = b := by simpa [hit] using out
    subst b
    exact overlapVia_exact hit
  | none => exact sound (by simpa [hit] using out)

theorem probeOverlapCap_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : probeOverlapCap cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := orElse_exact (probeCap_exact (cap := cap) (f := f)) out

theorem probeOverlap_exact {f : CNF Nat} {b : Bool} (out : probeOverlap f = some b) :
    b = true ↔ f ∈ ThreeSAT := orElse_exact (probe_exact (f := f)) out

private theorem probeFallback_poly {α : Type} {E : α ↪ List Bool} {f : α → CNF Nat} {old : α → Option Bool}
    (source : ComputableInPolyTime f E encCNF) (backup : ComputableInPolyTime old E O) :
    ComputableInPolyTime (fun x => (overlapVia (f x)).orElse (fun _ => old x)) E O :=
  (optionElimWithInput (body := fun (_ : α) b => some b) (overlapVia_poly.comp source) backup
    ((optionSome T).comp (snd E T))).of_enc_eq
    (fun x => by simp only [Function.comp_apply]; cases overlapVia (f x) <;> rfl)

theorem probeOverlap_poly : ComputableInPolyTime probeOverlap encCNF O :=
  probeFallback_poly id' probe_poly

theorem probeOverlapCap_poly : ComputableInPolyTime (fun q : Nat × CNF Nat => probeOverlapCap q.1 q.2)
    (encPair U encCNF) O :=
  probeFallback_poly (snd U encCNF) probeCap_poly

theorem P_eq_NP_if_overlap_total (total : ∀ f, ∃ b, probeOverlap f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probeOverlap f).getD false)
    (optionGetDWithInput probeOverlap_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out,Option.getD_some] using (probeOverlap_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
