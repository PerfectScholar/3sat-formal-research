import ResidualSemanticSupportPrivateWitnessFusionForecastSelect

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast

open Join (Satisfiable encBoard)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev S := encState
private abbrev J := encJob
private abbrev JL := encList J
private abbrev D := encPair U S
private abbrev P := encPair J U
private abbrev C := encCNF
private abbrev O := encOption encBool

theorem offers_poly : ComputableInPolyTime offers S JL :=
  (filter candidate_poly).comp proposals_poly

theorem prices_poly : ComputableInPolyTime prices S (encList P) := by
  let job := snd S J
  exact mapWithInput (f := fun ts p => (p,scoredBits ts p)) offers_poly (job.prod scored_bits_poly)

theorem cheapest_poly : ComputableInPolyTime cheapest S (encOption P) :=
  (Peak.least_poly (snd J U)).comp prices_poly

attribute [local irreducible] cheapest in
theorem affordable_poly :
    ComputableInPolyTime (fun p : Nat × State => affordable p.1 p.2) D (encOption J) := by
  let priced := cheapest_poly.comp (snd U S)
  let data := snd D P
  let room := unary_le' data.snd' (fst D P).fst'
  let yes := (optionSome J).comp data.fst'
  let machine := optionElimWithInput (body := fun (p : Nat × State) x =>
      if decide (x.2 ≤ p.1) then some x.1 else none)
    priced (const none) (room.ite yes (const none))
  apply machine.of_enc_eq
  intro p
  cases h : cheapest p.2 with
  | none => simp [affordable,h,Function.comp_apply]
  | some x => by_cases fits : x.2 ≤ p.1 <;> simp [affordable,h,Option.filter,fits,Function.comp_apply]

attribute [local irreducible] greedy batchScore affordable in
theorem plan_poly :
    ComputableInPolyTime (fun p : Nat × State => plan p.1 p.2) D (encOption JL) := by
  let source := snd U S
  let ps := greedy_poly.comp source
  let present := bool_not.comp ((listIsEmpty' J).comp ps)
  let size := batch_score_poly.comp (source.prod ps)
  let available := unary_le' size (fst U S)
  let chosen := (optionSome JL).comp ps
  let single := optionMapWithInput (f := fun (_ : Nat × State) p => [p]) affordable_poly
    (cons' (snd D J) (const []))
  exact (bool_and' present available).ite chosen single

attribute [local irreducible] plan Tagged.attempt in
theorem advance_poly : ComputableInPolyTime (fun p : Nat × State => advance p.1 p.2) D S := by
  let state := snd U S
  let proposed := plan_poly
  let ctx := fst D JL
  let prepared := Tagged.attempt_poly.comp (ctx.snd'.prod (snd D JL))
  let actual := optionElimWithInput (body := fun (p : Nat × State) ps => Tagged.attempt p.2 ps)
    proposed (const none) prepared
  let step := optionElimWithInput (body := fun (_ : Nat × State) out => out) actual state (snd D S)
  apply step.of_enc_eq
  intro p
  cases offered : plan p.1 p.2 with
  | none => simp [advance,offered]
  | some ps => cases returned : Tagged.attempt p.2 ps <;> simp [advance,offered,returned]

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
  Join.solve (eraseKeys (runWithin (2 * bits ts) ts))

theorem finish_from_exact {ts : State} {b : Bool} (hit : finishFrom ts = some b) :
    b = true ↔ Satisfiable (eraseKeys ts) :=
  (Join.solve_exact hit).trans (run_within_exact _ _)

theorem finish_from_poly : ComputableInPolyTime finishFrom S O := by
  let room := unary_mul' (const 2) bits_poly
  exact Join.solve_poly.comp (erase_keys_poly.comp (run_within_poly.comp (room.prod id')))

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
  (raw f).orElse (fun _ => Tagged.solve s k f)

theorem solve_exact {s k : Nat} {f : CNF Nat} {b : Bool} (hit : solve s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : raw f with
  | none => exact Tagged.solve_exact (by simpa [solve,h] using hit)
  | some r => exact raw_exact (h.trans (by simpa [solve,h] using hit))

theorem solve_preserves {s k : Nat} {f : CNF Nat} {b : Bool} (old : Tagged.solve s k f = some b) :
    solve s k f = some b := by
  cases h : raw f with
  | none => simp [solve,h,old]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact h).trans (Tagged.solve_exact old).symm)
    simp [solve,h,same]

attribute [local irreducible] raw Tagged.solve in
theorem solve_poly (s k : Nat) : ComputableInPolyTime (solve s k) C O := by
  let choose := (optionSome encBool).comp (snd C encBool)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    raw_poly (Tagged.solve_poly s k) choose
  apply machine.of_enc_eq
  intro f
  cases h : raw f <;> simp [solve,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast
