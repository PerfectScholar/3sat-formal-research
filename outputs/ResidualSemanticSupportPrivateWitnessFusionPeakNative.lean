import ResidualSemanticSupportPrivateWitnessFusionPeak

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Join (Board encBoard encFactor encNames)
open Sparse (Pair)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev F := encFactor
private abbrev B := encBoard
private abbrev P := encPair F F
private abbrev Q := encPair B B
private abbrev O := encOption B
private abbrev U := encUnary
private abbrev D := encPair U B
private abbrev C := encCNF

theorem bits_poly : ComputableInPolyTime bits B U := encoding_length B

private theorem cheaper_poly_of_compare {α : Type} {e : α ↪ List Bool} {cost : α → Nat}
    (compare : ComputableInPolyTime (fun p : α × α => decide (cost p.1 < cost p.2)) (encPair e e) encBool) :
    ComputableInPolyTime (fun p : Option α × α => cheaper cost p.1 p.2)
      (encPair (encOption e) e) (encOption e) := by
  let q := encPair (encOption e) e
  let old := snd q e
  let item := (fst q e).snd'
  let below := compare.comp (item.prod old)
  let selected := (optionSome e).comp (snd (encOption e) e)
  let choose := ((optionSome e).comp item)
  let prior := (optionSome e).comp old
  let runner := optionElimWithInput
    (body := fun (p : Option α × α) best => if decide (cost p.2 < cost best) then some p.2 else some best)
    (fst (encOption e) e) selected (below.ite choose prior)
  apply runner.of_enc_eq
  intro p
  cases h : p.1 with
  | none => simp [cheaper]
  | some best => by_cases smaller : cost p.2 < cost best <;> simp [cheaper,smaller]

theorem cheaper_poly {α : Type} {e : α ↪ List Bool} {cost : α → Nat}
    (compute : ComputableInPolyTime cost e U) :
    ComputableInPolyTime (fun p : Option α × α => cheaper cost p.1 p.2)
      (encPair (encOption e) e) (encOption e) :=
  cheaper_poly_of_compare (unary_lt' (compute.comp (fst e e)) (compute.comp (snd e e)))

attribute [local irreducible] cheaper in
private theorem least_poly_of_cheaper {α : Type} {e : α ↪ List Bool} {cost : α → Nat}
    (choose : ComputableInPolyTime (fun p : Option α × α => cheaper cost p.1 p.2)
      (encPair (encOption e) e) (encOption e)) :
    ComputableInPolyTime (least cost) (encList e) (encOption e) := by
  let input := encList e
  let result := encOption e
  let source := encPair (encPair encBool result) e
  have move : ComputableInPolyTime
      (fun p : (Bool × Option α) × α => cheaper cost p.1.2 p.2) source result :=
    choose.comp ((fst (encPair encBool result) e).snd'.prod (snd (encPair encBool result) e))
  unfold least
  apply foldlWith_of_bounded_growth (step := fun (_ : Bool) => cheaper cost)
    (const false) (id' (encIn := input)) (const none) move
    (PolyBounded.self.add (PolyBounded.const 1) :
      PolyBounded (fun xs => (input xs).length) (fun xs => (input xs).length + 1))
  intro xs old value occurs
  have elem := length_le_encList_of_mem e occurs
  have size : (result (some value)).length ≤ (input xs).length + 1 := by
    change (encOption e (some value)).length ≤ (encList e xs).length + 1
    simp only [encOption_some,List.length_cons]
    omega
  cases old with
  | none =>
    simpa only [cheaper] using (size.trans (Nat.le_add_left ((input xs).length + 1) (result none).length))
  | some b =>
    by_cases smaller : cost value < cost b
    · simpa only [cheaper,ite_eq_left smaller] using
        size.trans (Nat.le_add_left ((input xs).length + 1) (result (some b)).length)
    · simp [cheaper,smaller]

theorem least_poly {α : Type} {e : α ↪ List Bool} {cost : α → Nat}
    (compute : ComputableInPolyTime cost e U) :
    ComputableInPolyTime (least cost) (encList e) (encOption e) :=
  least_poly_of_cheaper (cheaper_poly compute)

theorem least_binary_poly {α : Type} {e : α ↪ List Bool} {cost : α → Nat}
    (compute : ComputableInPolyTime cost e encNat) :
    ComputableInPolyTime (least cost) (encList e) (encOption e) :=
  least_poly_of_cheaper (cheaper_poly_of_compare
    (binary_lt' (compute.comp (fst e e)) (compute.comp (snd e e))))

theorem eligible_poly : ComputableInPolyTime eligible P encBool := by
  let disjoint := (listIsEmpty' encNat).comp Sparse.shared_poly
  let eq := beq (fst F F) (snd F F)
  unfold eligible
  exact bool_and' (bool_not.comp eq) (bool_not.comp disjoint)

attribute [local irreducible] eligible Sparse.replace in
theorem fusions_poly : ComputableInPolyTime fusions B (encList B) := by
  let keep := filterWithInput (test := fun (_ : Board) p => eligible p) Join.pairs_poly
    (eligible_poly.comp (snd B P))
  unfold fusions
  exact mapWithInput (f := Sparse.replace) keep Sparse.replace_poly

theorem option_list_poly {α γ : Type} {e : α ↪ List Bool} {d : γ ↪ List Bool}
    {f : γ → Option α} (compute : ComputableInPolyTime f d (encOption e)) :
    ComputableInPolyTime (fun c => (f c).toList) d (encList e) := by
  let single := cons' (snd d e) (const [])
  have machine := optionElimWithInput (body := fun (_ : γ) a => [a]) compute (const []) single
  apply machine.of_enc_eq
  intro p
  cases f p <;> rfl

attribute [local irreducible] Join.trial in
theorem direct_poly : ComputableInPolyTime direct B (encList B) := by
  unfold direct
  exact flatMapWithInput (f := fun ts p => (Join.trial ts p).toList)
    Join.pairs_poly (option_list_poly Join.trial_poly)

attribute [local irreducible] direct fusions in
theorem legal_poly : ComputableInPolyTime legal B (encList B) := by
  unfold legal
  exact listAppend' direct_poly fusions_poly

attribute [local irreducible] Join.step least in
theorem preferred_poly : ComputableInPolyTime preferred B O := by
  let fallback := (least_poly bits_poly).comp fusions_poly
  have machine := optionElimWithInput (body := fun (_ : Board) t => some t)
    Join.step_poly fallback ((optionSome B).comp (snd B B))
  apply machine.of_enc_eq
  intro t
  cases h : Join.step t <;> simp [preferred,h,Function.comp_apply]

attribute [local irreducible] Join.finish preferred in
theorem extend_poly : ComputableInPolyTime extend B (encOption Q) := by
  let decided := optionIsSome Join.finish_poly
  let same := (optionSome Q).comp ((id' (encIn := B)).prod id')
  let later := optionMapWithInput (f := fun (t u : Board) => (t,u)) preferred_poly
    ((fst B B).prod (snd B B))
  unfold extend
  exact decided.ite same later

attribute [local irreducible] extend legal in
theorem prefixes_poly : ComputableInPolyTime prefixes B (encList Q) := by
  have entries := option_list_poly (extend_poly.comp (snd B B))
  have machine := flatMapWithInput (f := fun (_ : Board) t => (extend t).toList) legal_poly entries
  apply machine.of_enc_eq
  intro ts
  unfold prefixes
  induction legal ts with
  | nil => rfl
  | cons t rest ih => cases h : extend t <;> simp [h,ih]

theorem price_poly : ComputableInPolyTime price Q U := by
  let left := bits_poly.comp (fst B B)
  let right := bits_poly.comp (snd B B)
  exact ((unary_le' left right).ite right left).of_enc_eq (fun p => by
    by_cases h : bits p.1 ≤ bits p.2
    · simp [price,h,Function.comp_apply]
    · simp [price,h,max_eq_left (Nat.le_of_not_ge h),Function.comp_apply])

theorem start_poly : ComputableInPolyTime start B (encOption Q) :=
  (least_poly price_poly).comp prefixes_poly

attribute [local irreducible] Join.finish preferred in
theorem advance_poly : ComputableInPolyTime (fun p : Nat × Board => advance p.1 p.2) D B := by
  let t := snd U B
  let done := optionIsSome (Join.finish_poly.comp t)
  let next := preferred_poly.comp t
  let input := fst D B
  let cand := snd D B
  let fit := unary_le' (bits_poly.comp cand) input.fst'
  let update := fit.ite cand input.snd'
  let offer := optionElimWithInput
    (body := fun (p : Nat × Board) next => if decide (bits next ≤ p.1) then next else p.2)
    next t update
  have machine := done.ite t offer
  apply machine.of_enc_eq
  intro p
  by_cases h : (Join.finish p.2).isSome = true
  · simp [advance,h]
  · cases a : preferred p.2 with
    | none => simp [advance,h,a]
    | some u =>
      by_cases small : bits u ≤ p.1 <;> simp [advance,h,a,Option.filter,small,Function.comp_apply]

attribute [local irreducible] advance in
theorem run_within_poly : ComputableInPolyTime (fun p : Nat × Board => runWithin p.1 p.2) D B := by
  let par := fst U B
  let st := snd U B
  let count := (length_list F).comp st
  let bound (p : Nat × Board) := p.1 + bits p.2
  have boundPoly : PolyBounded (fun p : Nat × Board => (D p).length) bound := by
    apply PolyBounded.self.mono
    intro p
    change p.1 + (B p.2).length ≤ (D p).length
    rw [length_encPair]
    change p.1 + (B p.2).length ≤ 2 * (encUnary p.1).length + 1 + (B p.2).length
    simp only [encUnary_apply,List.length_replicate]
    omega
  unfold runWithin
  exact iterateWith (step := advance) par count st advance_poly boundPoly
    (fun p n _ => (iterates_size ..).trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))

attribute [local irreducible] Join.finish start price bits in
theorem enter_poly : ComputableInPolyTime (fun p : Nat × Board => enter p.1 p.2) D O := by
  let original := snd U B
  let budget := fst U B
  let fits := unary_le' (bits_poly.comp original) budget
  let complete := optionIsSome (Join.finish_poly.comp original)
  let plan := start_poly.comp original
  let args := fst D Q
  let data := snd D Q
  let size := price_poly.comp data
  let good := unary_le' size args.fst'
  let accepted := (optionSome B).comp data.snd'
  let eval := good.ite accepted (const none)
  have branch := optionElimWithInput (body := fun (p : Nat × Board) q =>
      if decide (price q ≤ p.1) then some q.2 else none)
    plan (const none) eval
  have machine := fits.ite (complete.ite ((optionSome B).comp original) branch) (const none)
  apply machine.of_enc_eq
  intro p
  by_cases h : bits p.2 ≤ p.1
  · by_cases done : (Join.finish p.2).isSome = true
    · simp [enter,h,done,Function.comp_apply]
    · cases inx : start p.2 with
      | none => simp [enter,h,done,inx,Function.comp_apply]
      | some q => by_cases fits : price q ≤ p.1 <;> simp [enter,h,done,inx,fits,Function.comp_apply]
  · simp [enter,h,Function.comp_apply]

attribute [local irreducible] Join.finish enter runWithin in
theorem solve_within_poly :
    ComputableInPolyTime (fun p : Nat × Board => solveWithin p.1 p.2) D (encOption encBool) := by
  let proper := (fst D B).fst'.prod (snd D B)
  let applyRun := Join.finish_poly.comp (run_within_poly.comp proper)
  have machine := optionElimWithInput (body := fun (p : Nat × Board) ts => Join.finish (runWithin p.1 ts))
    enter_poly (const none) applyRun
  apply machine.of_enc_eq
  intro p
  cases h : enter p.1 p.2 <;> simp [solveWithin,h]

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff _).mp narrow
    have done : solveWithin (2 * bits (Sparse.run (Join.fromCNF f))) (Sparse.run (Join.fromCNF f)) = some b :=
      by simpa [raw,narrow] using hit
    exact (solve_within_exact done).trans ((Sparse.run_exact _).trans
      ((exists_congr (Join.from_cnf_exact width)).trans (and_iff_right width).symm))
  · rw [raw,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun h => Bool.noConfusion h,fun h => (narrow ((width_iff _).mpr h.1)).elim⟩

attribute [local irreducible] solveWithin Sparse.run Join.fromCNF bits in
theorem raw_poly : ComputableInPolyTime raw C (encOption encBool) := by
  let budget := unary_mul' (const 2) bits_poly
  let compute := solve_within_poly.comp (budget.prod (id' (encIn := B)))
  unfold raw
  exact width_poly.ite (compute.comp (Sparse.run_poly.comp Join.from_cnf_poly)) (const (some false))

def attempt (s k : Nat) (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => Sparse.attempt s k f)

theorem attempt_exact {s k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : raw f with
  | none => exact Sparse.attempt_exact (by simpa [attempt,h] using hit)
  | some r => exact raw_exact (h.trans (by simpa [attempt,h] using hit))

theorem attempt_preserves {s k : Nat} {f : CNF Nat} {b : Bool} (old : Sparse.attempt s k f = some b) :
    attempt s k f = some b := by
  cases fresh : raw f with
  | none => simp [attempt,fresh,old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact fresh).trans (Sparse.attempt_exact old).symm)
    simp [attempt,fresh,same]

attribute [local irreducible] raw Sparse.attempt in
theorem attempt_poly (s k : Nat) : ComputableInPolyTime (attempt s k) C (encOption encBool) := by
  let sure := (optionSome encBool).comp (snd C encBool)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    raw_poly (Sparse.attempt_poly s k) sure
  apply machine.of_enc_eq
  intro f
  cases h : raw f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak
