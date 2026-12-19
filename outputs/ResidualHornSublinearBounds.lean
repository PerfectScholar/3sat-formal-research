import ResidualHornSublinearExponent

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Sublinear

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PositiveDefects.OrientedHorn (extract)
open RawParity (rawParameter fromClique fromClique_poly fromClique_parameter fromClique_width
  fromClique_horn fromClique_exact)

set_option maxHeartbeats 1500000
set_option maxRecDepth 15500

/-- The solver's correctness and time requirements can both be restricted to
the Horn promise. The charged machine is defined on every binary input. -/
def TimedOn {α : Type} (enc : α ↪ List Bool) (promise : α → Prop) (A : Set α)
    (param : α → Nat) (f g : Nat → ℝ) : Prop :=
  ∃ (solve : α → Bool) (time space : α → Nat),
    ComputableInO solve enc encBool time space ∧
    ∀ a, promise a → (a ∈ A ↔ solve a = true) ∧
      (time a : ℝ) ≤ f (param a) * (((enc a).length : ℝ)+1) ^ g (param a)

def HornPromise (f : CNF Nat) : Prop :=
  (∀ c ∈ f,c.length ≤ 3) ∧ (extract f).2.IsHorn

theorem no_promised_sublinear_under_eth (eth : ETH) {f g : Nat → ℝ}
    (small : IsSublinear g) :
    ¬ TimedOn encCNF HornPromise ThreeSAT rawParameter f g := by
  rintro ⟨solve,time,space,machine,yes⟩
  have promised (q : CliqueInstance) := yes (fromClique q) ⟨fromClique_width q,fromClique_horn q⟩
  obtain ⟨F,G,hG,fast⟩ := pullback fromClique_poly fromClique_parameter machine
    (fun q => (fromClique_exact q).trans (promised q).1) small (fun q => (promised q).2)
  exact eth.not_clique_subexpEnc F G hG fast

theorem no_mixed_sublinear_under_eth (eth : ETH) {f g : Nat → ℝ}
    (small : IsSublinear g) :
    ¬ TimedOn CliqueRows.encoding (fun p => CliqueRows.NegativeBinary p.2)
      CliqueRows.Language CliqueRows.projectedRows f g := by
  rintro ⟨solve,time,space,machine,yes⟩
  have promised (q : CliqueInstance) :=
    yes (CliqueRows.encode q) (CliqueRows.conflicts_negative q)
  obtain ⟨F,G,hG,fast⟩ := pullback CliqueRows.encode_poly CliqueRows.prepared_parameter machine
    (fun q => (CliqueRows.encode_exact q).trans (promised q).1) small (fun q => (promised q).2)
  exact eth.not_clique_subexpEnc F G hG fast

theorem no_threeSAT_sublinear_under_eth (eth : ETH) {f g : Nat → ℝ}
    (small : IsSublinear g) :
    ¬ DecidableInTimeO ThreeSAT encCNF
      (fun p => f (rawParameter p) * (((encCNF p).length : ℝ)+1) ^ g (rawParameter p)) := by
  intro fast
  obtain ⟨solve,t,c,machine,correct,bound⟩ := fast.exists_computableInO
  have clamp : IsSublinear (fun r => max (g r) 0) := by
    intro ε positive
    obtain ⟨cutoff,good⟩ := prefixMax_sublinear small ε positive
    exact ⟨cutoff,fun k hk => (le_prefixMax g le_rfl).trans (good k hk)⟩
  apply no_promised_sublinear_under_eth (f := fun r => (c : ℝ) * (|f r|+1)) eth clamp
  refine ⟨solve,t,t,machine,fun p _ => ⟨correct p,?_⟩⟩
  let n : ℝ := ((encCNF p).length : ℝ)+1
  let r := rawParameter p
  let e := max (g r) 0
  have hn : 1 ≤ n := by simp [n]
  have lift : f r * n ^ g r ≤ |f r| * n ^ e :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (le_max_left _ _)) (abs_nonneg _))
  have one : 1 ≤ n ^ e := (Real.rpow_zero n).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hn (le_max_right _ _))
  calc
    (t p : ℝ) ≤ c * (f r * n ^ g r) + c := bound p
    _ ≤ c * (|f r| * n ^ e) + c * n ^ e := add_le_add
      (mul_le_mul_of_nonneg_left lift (by positivity)) (le_mul_of_one_le_right (by positivity) one)
    _ = _ := by change _ = (c : ℝ) * (|f r|+1) * n ^ e; ring

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Sublinear
