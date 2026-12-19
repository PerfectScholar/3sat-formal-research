import ResidualContextGroundSeparatorClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open PhaseJoin

private abbrev M := encoding
private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev OM := encOption M
private abbrev Q := encPair M N
private abbrev S := encPair B M

set_option maxHeartbeats 1000000
attribute [local irreducible] trial step tick run Feedback.solveDecoded Split.solveCNF Raw.decode
  Factor.ground compressAt

theorem bits_poly : ComputableInPolyTime bits M encUnary := encoding_length M

theorem smaller_poly :
    ComputableInPolyTime (fun p : Mixed × Mixed => smaller p.1 p.2) (encPair M M) OM := by
  let s := fst M M
  let t := snd M M
  let shorter := unary_lt' (bits_poly.comp t) (bits_poly.comp s)
  exact (shorter.ite ((optionSome M).comp t) (const none)).of_enc_eq
    (fun p => by by_cases h : bits p.2 < bits p.1 <;> simp [smaller,h])

private theorem first_poly {A : Type} {E : A ↪ List Bool} {f g : A → Option Mixed}
    (start : ComputableInPolyTime f E OM) (finish : ComputableInPolyTime g E OM) :
    ComputableInPolyTime (fun a => (f a).orElse fun _ => g a) E OM := by
  have keep := (optionSome M).comp (snd E M)
  exact (optionElimWithInput (body := fun (_ : A) s => some s) start finish keep).of_enc_eq
    (fun a => by cases f a <;> rfl)

theorem trial_poly (rank cap held width : Nat) :
    ComputableInPolyTime (trial rank cap held width) Q OM := by
  let first := fst M N
  let second := compress_at_poly rank cap held width
  have found := first_poly (smaller_poly.comp ((fst M M).prod (Factor.ground_poly.comp (snd M M))))
    smaller_poly
  exact (found.comp (first.prod second)).of_enc_eq (fun _ => by rw [trial]; rfl)

theorem step_poly (rank cap held width : Nat) :
    ComputableInPolyTime (step rank cap held width) M OM := by
  have scan : ComputableInPolyTime (fun s : Mixed => (Split.candidates s).findSome?
      fun v => trial rank cap held width (s,v)) M OM :=
    CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
      (offer := fun s v => trial rank cap held width (s,v)) Split.candidates_poly (trial_poly rank cap held width)
  have direct := smaller_poly.comp ((id' (encIn := M)).prod Factor.ground_poly)
  exact (first_poly direct scan).of_enc_eq (fun _ => by rw [step]; rfl)

private theorem state_bits (b : Bool) (s : Mixed) : (S (b,s)).length = 3 + bits s := by
  change (encPair B M (b,s)).length = _
  rw [length_encPair]
  rfl

theorem tick_bits (rank cap held width : Nat) (s : State) :
    (S (tick rank cap held width s)).length ≤ (S s).length := by
  rcases s with ⟨b,s⟩
  cases b
  · cases h : step rank cap held width s with
    | none => simp only [tick,h,Bool.false_eq_true,ite_false,state_bits,Nat.le_refl]
    | some t =>
      have budget := Nat.le_of_lt (step_exact h).1
      simpa only [tick,h,Bool.false_eq_true,ite_false,state_bits] using Nat.add_le_add_left budget 3
  · rw [tick]
    rfl

theorem tick_poly (rank cap held width : Nat) :
    ComputableInPolyTime (tick rank cap held width) S S := by
  let current := snd B M
  let absent := (const (encIn := S) (encOut := B) true).prod current
  let present := (const (encIn := encPair S M) (encOut := B) false).prod (snd S M)
  let update := optionElimWithInput (body := fun (_ : State) t => (false,t))
    ((step_poly rank cap held width).comp current) absent present
  apply ((fst B M).ite id' update).of_enc_eq
  intro s
  change S (tick rank cap held width s) = S
    (if s.1 then s else (step rank cap held width s.2).elim (true,s.2) (fun t => (false,t)))
  rw [tick]
  cases s.1 <;> cases step rank cap held width s.2 <;> rfl

theorem run_poly (rank cap held width : Nat) :
    ComputableInPolyTime (run rank cap held width) M M := by
  have iterate := iterate_of_bounded_growth (encIn := M) (encState := S) bits_poly
    ((const (encIn := M) (encOut := B) false).prod (id' (encIn := M))) (tick_poly rank cap held width)
    (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits rank cap held width s)
  exact iterate.snd'.of_enc_eq (fun _ => by rw [run])

theorem solve_decoded_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveDecoded rank cap held width) M (encOption B) := by
  have old := Feedback.solve_decoded_poly rank cap held width
  exact (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly old (old.comp (run_poly rank cap held width))).of_enc_eq
    (fun _ => by rw [solveDecoded]; rfl)

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C (encOption B) :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    ((solve_decoded_poly rank cap held width).comp Raw.decode_poly) (Split.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Closure
