import AffineConditionalSyndromeJointDense

namespace BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev I := encInstance
private abbrev O := encOption encBool
private abbrev F := encPair U B
private abbrev T := encPair S U

private theorem without_poly : ComputableInPolyTime (fun p : Blocks × Nat => without p.1 p.2)
    (encPair B U) S := by
  let prior := fst (encPair B U) T
  let item := snd (encPair B U) T
  let valid := bne item.snd' prior.snd'
  let list := (zipIdx S).comp (fst B U)
  let kept := filterWithInput (test := fun (p : Blocks × Nat) (x : Options × Nat) => x.2 != p.2) list valid
  exact (flatten W).comp ((map (fst S U)).comp kept)

attribute [local irreducible] without inSpan DensePair.normalize

set_option maxHeartbeats 650000 in
theorem redundant_poly : ComputableInPolyTime redundant B encBool := by
  let args := fst B T
  let item := snd B T
  let outside := without_poly.comp (args.prod item.snd')
  let arg := fst (encPair B T) W
  let row := snd (encPair B T) W
  let test : ComputableInPolyTime (fun p : (Blocks × (Options × Nat)) × Bits =>
      inSpan (without p.1.1 p.1.2.2) p.2) (encPair (encPair B T) W) encBool :=
    inSpan_poly.comp ((outside.comp arg).prod row)
  let one := allWithInput (test := fun (q : Blocks × (Options × Nat)) v =>
    inSpan (without q.1 q.2.2) v) item.fst' test
  exact allWithInput (test := fun (q : Blocks) p => p.1.all (inSpan (without q p.2))) (zipIdx S) one

theorem normalized_poly : ComputableInPolyTime
    (fun p : Nat × Blocks => normalized p.1 p.2) F B := by
  let arg := fst F S
  let row := snd F S
  exact mapWithInput (f := fun (q : Nat × Blocks) b => DensePair.normalize q.1 b)
    (snd U B) (DensePair.normalize_poly.comp (arg.fst'.prod row))

theorem bases_poly : ComputableInPolyTime bases B B := map DensePair.hull_poly

private theorem sumUnary_poly : ComputableInPolyTime (List.sum : List Nat → Nat) (encList U) U := by
  let inp := encList U
  let args := fst (encPair inp U) U
  let row := snd (encPair inp U) U
  have add : ComputableInPolyTime (fun q : (List Nat × Nat) × Nat => q.1.2 + q.2)
      (encPair (encPair inp U) U) U := unary_add' args.snd' row
  have loop : ComputableInPolyTime (fun q : List Nat => q.foldl (· + ·) 0) inp U := by
    refine foldlWithInput_of_bounded_growth (encA := U) (encL := inp) (encB := U)
      (list := id) (step := fun (_ : List Nat) acc x => acc+x) (const 0)
      ⟨id',add,inferInstance,inferInstance⟩
      (growth := fun q => (inp q).length) ⟨PolyBounded.self,?_⟩
    intro src acc n used
    have h : (U n).length ≤ (inp src).length := length_le_encList_of_mem U used
    simpa only [encUnary_apply,List.length_replicate, Nat.add_le_add_iff_left] using h
  exact loop.of_enc_eq fun q => by rw [List.sum_eq_foldl]

theorem rankTotal_poly : ComputableInPolyTime rankTotal B U :=
  sumUnary_poly.comp ((map (length_list W)).comp bases_poly)

private theorem missing_poly : ComputableInPolyTime
    (fun q : Nat × Nat × Nat => missing q.1 q.2.1 q.2.2) (encPair U (encPair U U)) N := by
  let R := fst U (encPair U U)
  let args := snd U (encPair U U)
  let rank := args.snd'
  let bad := binary_sub' (binary_two_pow.comp rank) (unary_to_binary.comp args.fst')
  exact binary_mul' bad (binary_two_pow.comp (unary_sub' R rank))

attribute [local irreducible] rankTotal missing DensePair.hull

theorem expense_poly : ComputableInPolyTime expense B N := by
  let args := fst B S
  let row := snd B S
  let width := length_list W
  let rank := width.comp (DensePair.hull_poly.comp row)
  let count := width.comp row
  let loss : ComputableInPolyTime (fun q : Blocks × Options =>
      missing (rankTotal q.1) q.2.length (DensePair.hull q.2).length) (encPair B S) N :=
    missing_poly.comp ((rankTotal_poly.comp args).prod (count.prod rank))
  exact binary_sum.comp (mapWithInput
    (f := fun (bs : Blocks) (b : Options) => missing (rankTotal bs) b.length (DensePair.hull b).length)
    (id' (encIn := B)) loss)

attribute [local irreducible] normalized bases redundant expense

theorem recognizes_poly : ComputableInPolyTime (fun q : Nat × Blocks => recognizes q.1 q.2) F encBool := by
  let run := bool_and' (redundant_poly.comp bases_poly)
    (binary_lt' expense_poly (binary_two_pow.comp rankTotal_poly))
  exact run.comp normalized_poly

attribute [local irreducible] recognizes

theorem checkSpan_poly : ComputableInPolyTime checkSpan I encBool := by
  let target := fst W B
  let blocks := snd W B
  let width := length_bits.comp target
  let args := width.prod blocks
  let gen := (flatten W).comp (bases_poly.comp (normalized_poly.comp args))
  let anchor : ComputableInPolyTime DensePair.anchor S W := headD (encA := W) []
  let delta := bitsXorWithInput width (cons' target ((map anchor).comp blocks))
  exact inSpan_poly.comp (gen.prod delta)

attribute [local irreducible] checkSpan

theorem ask_poly : ComputableInPolyTime ask I O := by
  let good := recognizes_poly.comp (((length_bits.comp (fst W B)).prod (snd W B)))
  exact good.ite ((optionSome encBool).comp checkSpan_poly) (const none)

private def via (f : CNF Nat) : Option Bool := ask (RePair.close (RePair.staged f))

private theorem via_poly : ComputableInPolyTime via encCNF O :=
  ask_poly.comp (RePair.close_poly.comp RePair.staged_poly)

private theorem via_exact {f : CNF Nat} {b : Bool} (found : via f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (ask_exact found).trans ((RePair.close_exact _).trans (RePair.staged_exact f))

def probeCap (cap : Nat) (f : CNF Nat) : Option Bool :=
  (via f).orElse (fun _ => RePair.probeCap cap f)

def probe (f : CNF Nat) : Option Bool :=
  (via f).orElse (fun _ => RePair.probe f)

private theorem retain_exact {α : Type} {P : α → Prop} {r s : α → Option Bool}
    (rExact : ∀ {x b}, r x = some b → (b = true ↔ P x))
    (sExact : ∀ {x b}, s x = some b → (b = true ↔ P x))
    {x : α} {b : Bool} (out : (r x).orElse (fun _ => s x) = some b) : b = true ↔ P x := by
  cases h : r x with
  | some bit =>
    have same : bit = b := by simpa [h] using out
    subst b
    exact rExact h
  | none => exact sExact (by simpa [h] using out)

theorem probeCap_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : probeCap cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  retain_exact (P := fun f : CNF Nat => f ∈ ThreeSAT) (r := via) (s := RePair.probeCap cap)
    via_exact RePair.probeCap_exact out

theorem probe_exact {f : CNF Nat} {b : Bool} (out : probe f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  retain_exact (P := fun f : CNF Nat => f ∈ ThreeSAT) (r := via) (s := RePair.probe)
    via_exact RePair.probe_exact out

private theorem fallback_poly {α : Type} {E : α ↪ List Bool} {f : α → CNF Nat} {old : α → Option Bool}
    (source : ComputableInPolyTime f E encCNF) (backup : ComputableInPolyTime old E O) :
    ComputableInPolyTime (fun x => (via (f x)).orElse (fun _ => old x)) E O :=
  (optionElimWithInput (body := fun (_ : α) b => some b) (via_poly.comp source) backup
    ((optionSome encBool).comp (snd E encBool))).of_enc_eq
    (fun x => by simp only [Function.comp_apply]; cases via (f x) <;> rfl)

theorem probe_poly : ComputableInPolyTime probe encCNF O :=
  fallback_poly id' RePair.probe_poly

theorem probeCap_poly : ComputableInPolyTime (fun q : Nat × CNF Nat => probeCap q.1 q.2)
    (encPair U encCNF) O :=
  fallback_poly (snd U encCNF) RePair.probeCap_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, probe f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probe f).getD false)
    (optionGetDWithInput probe_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out,Option.getD_some] using (probe_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.FiberMass
