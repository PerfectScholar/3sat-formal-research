import ResidualSemanticSupportPrivateWitnessFusionLookahead

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Lookahead

open Join (Satisfiable)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev S := encState
private abbrev J := encJob
private abbrev D := encPair U S
private abbrev P := encPair J U
private abbrev R := encPair P S
private abbrev W := encPair D P
private abbrev C := encCNF
private abbrev O := encOption encBool

theorem terminal_poly : ComputableInPolyTime terminal S O :=
  Join.solve_poly.comp erase_keys_poly

theorem continues_poly :
    ComputableInPolyTime (fun p : Nat × State => continues p.1 p.2) D encBool :=
  bool_or' (optionIsSome (terminal_poly.comp (snd U S))) (optionIsSome affordable_poly)

theorem admitted_poly :
    ComputableInPolyTime (fun p : Nat × State => admitted p.1 p.2) D (encList P) := by
  let scored := prices_poly.comp (snd U S)
  let candidate := snd D P
  let cap := (fst D P).fst'
  exact filterWithInput (test := fun (p : Nat × State) w => decide (w.2 ≤ p.1))
    scored (unary_le' candidate.snd' cap)

attribute [local irreducible] Tagged.attempt continues in
theorem check_poly :
    ComputableInPolyTime (fun p : (Nat × State) × Priced => check p.1.1 p.1.2 p.2)
      W (encOption R) := by
  let root := (fst D P).snd'
  let job := (snd D P).fst'
  let jobs := cons' job (const [])
  let attempted := Tagged.attempt_poly.comp (root.prod jobs)
  let ctx := fst W S
  let out := snd W S
  let live := continues_poly.comp (ctx.fst'.fst'.prod out)
  let result := (optionSome R).comp (ctx.snd'.prod out)
  let test := optionElimWithInput (body := fun (p : (Nat × State) × Priced) out =>
      if decide (continues p.1.1 out = true) then some (p.2,out) else none)
    attempted (const none) (live.ite result (const none))
  apply test.of_enc_eq
  intro p
  cases reduced : Tagged.attempt p.1.2 [p.2.1] with
  | none => simp [check,reduced,Function.comp_apply]
  | some out =>
    by_cases more : continues p.1.1 out = true <;> simp [check,reduced,more,Function.comp_apply]

private theorem check_list_poly :
    ComputableInPolyTime (fun p : (Nat × State) × Priced => (check p.1.1 p.1.2 p.2).toList)
      W (encList R) := by
  let one := cons' (snd W R) (const [])
  have machine := optionElimWithInput (body := fun (_ : (Nat × State) × Priced) r => [r])
    check_poly (const []) one
  apply machine.of_enc_eq
  intro p
  cases check p.1.1 p.1.2 p.2 <;> rfl

attribute [local irreducible] admitted check in
theorem survivors_poly :
    ComputableInPolyTime (fun p : Nat × State => survivors p.1 p.2) D (encList R) := by
  have machine := flatMapWithInput (f := fun (p : Nat × State) q => (check p.1 p.2 q).toList)
    admitted_poly check_list_poly
  apply machine.of_enc_eq
  intro p
  unfold survivors
  induction admitted p.1 p.2 with
  | nil => rfl
  | cons x xs ih => cases h : check p.1 p.2 x <;> simp [h,ih]

theorem select_poly :
    ComputableInPolyTime (fun p : Nat × State => select p.1 p.2) D (encOption R) :=
  (Peak.least_poly (fst P S).snd').comp survivors_poly

attribute [local irreducible] terminal select in
theorem advance_poly :
    ComputableInPolyTime (fun p : Nat × State => advance p.1 p.2) D S := by
  let root := snd U S
  let done := optionIsSome (terminal_poly.comp root)
  let move := optionElimWithInput (body := fun (_ : Nat × State) x => x.2)
    select_poly root (snd D R).snd'
  have machine := done.ite root move
  apply machine.of_enc_eq
  intro p
  by_cases stopped : (terminal p.2).isSome = true
  · simp [advance,stopped,Function.comp_apply]
  · cases hit : select p.1 p.2 <;> simp [advance,stopped,hit,Function.comp_apply]

attribute [local irreducible] advance in
theorem run_within_poly :
    ComputableInPolyTime (fun p : Nat × State => runWithin p.1 p.2) D S := by
  let count := (length_list encCell).comp (snd U S)
  have budget : PolyBounded (fun p => (D p).length) (fun p => p.1 + bits p.2) := by
    apply PolyBounded.self.mono
    intro p
    change p.1 + (S p.2).length ≤ (D p).length
    rw [length_encPair]
    change p.1 + (S p.2).length ≤ 2 * (encUnary p.1).length + 1 + (S p.2).length
    simp only [encUnary_apply,List.length_replicate]
    omega
  unfold runWithin
  exact iterateWith (step := advance) (fst U S) count (snd U S) advance_poly budget
    (fun p n _ => (iterates_bound ..).trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))

def finishFrom (ts : State) : Option Bool :=
  terminal (runWithin (2 * bits ts) ts)

theorem finish_from_exact {ts : State} {b : Bool} (hit : finishFrom ts = some b) :
    b = true ↔ Satisfiable (eraseKeys ts) :=
  (Join.solve_exact hit).trans (run_within_exact _ _)

attribute [local irreducible] terminal runWithin bits in
theorem finish_from_poly : ComputableInPolyTime finishFrom S O := by
  let room := unary_mul' (const 2) bits_poly
  unfold finishFrom
  exact terminal_poly.comp (run_within_poly.comp (room.prod id'))

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then finishFrom (initial (Sparse.run (Join.fromCNF f)))
  else some false

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff _).mp narrow
    have known : finishFrom (initial (Sparse.run (Join.fromCNF f))) = some b :=
      by simpa [raw,narrow] using hit
    have reduced := finish_from_exact known
    rw [initial_erase] at reduced
    exact reduced.trans ((Sparse.run_exact _).trans
      ((exists_congr (Join.from_cnf_exact width)).trans (and_iff_right width).symm))
  · rw [raw,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun h => Bool.noConfusion h,fun h => (narrow ((width_iff _).mpr h.1)).elim⟩

attribute [local irreducible] finishFrom initial Sparse.run Join.fromCNF in
theorem raw_poly : ComputableInPolyTime raw C O := by
  let reduce := initial_poly.comp (Sparse.run_poly.comp Join.from_cnf_poly)
  exact width_poly.ite (finish_from_poly.comp reduce) (const (some false))

def solve (s k : Nat) (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => Forecast.solve s k f)

theorem solve_exact {s k : Nat} {f : CNF Nat} {b : Bool} (hit : solve s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : raw f with
  | none => exact Forecast.solve_exact (by simpa [solve,h] using hit)
  | some r => exact raw_exact (h.trans (by simpa [solve,h] using hit))

theorem solve_preserves {s k : Nat} {f : CNF Nat} {b : Bool} (old : Forecast.solve s k f = some b) :
    solve s k f = some b := by
  cases h : raw f with
  | none => simp [solve,h,old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact h).trans (Forecast.solve_exact old).symm)
    simp [solve,h,same]

attribute [local irreducible] raw Forecast.solve in
theorem solve_poly (s k : Nat) : ComputableInPolyTime (solve s k) C O := by
  let choose := (optionSome encBool).comp (snd C encBool)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    raw_poly (Forecast.solve_poly s k) choose
  apply machine.of_enc_eq
  intro f
  cases h : raw f <;> simp [solve,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Lookahead
