import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationBeforePhases
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawPhaseBarrier

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.BeforePhases

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 550000
attribute [local irreducible] AffineBinaryAbsorption.solveBinary AffineWidthTwo.replace TwoSAT.solve

private theorem parity_bit (a : Nat → Bool) (i n : Nat) :
    (⟨[i,n,n+1],false⟩ : AffineEquation Nat).Holds a ↔ a i = (a n ^^ a (n+1)) := by
  cases hi : a i <;> cases hn : a n <;> cases hp : a (n+1) <;>
    simp [AffineEquation.Holds,Bool.add_eq_xor,hi,hn,hp]

private theorem frame_public {n v : Nat} (small : v < n) : v ∈ (PhaseBarrier.scaffold n).vars := by
  unfold PhaseBarrier.scaffold
  exact CNF.mem_vars.mpr ⟨_,List.mem_map_of_mem (List.mem_range.mpr small),true,by simp⟩

private theorem frame_names {n v : Nat} (used : v ∈ (PhaseBarrier.scaffold n).vars) :
    v < n ∨ v = PhaseBarrier.guard n := by
  obtain ⟨row,hr,b,hit⟩ := CNF.mem_vars.mp used
  obtain ⟨i,small,rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl (List.mem_range.mp small)
  · exact Or.inr rfl

private theorem extracted_holds (n : Nat) (a : Nat → Bool) :
    (PhaseBarrier.extracted n).1.Holds a ↔ ∀ i < n, a i = (a n ^^ a (n+1)) := by
  have dedup : (PhaseBarrier.extracted n).1.Holds a ↔ (AffineScopedImage.repeated (PhaseBarrier.gates n)).Holds a := by
    simp only [PhaseBarrier.extracted,AffineSystem.Holds,List.mem_dedup]
  rw [dedup,AffineScopedImage.repeated_holds]
  simp only [PhaseBarrier.gates,AffineSystem.Holds,List.map_map,List.forall_mem_map,List.mem_range,Function.comp_def]
  exact forall_congr' fun i => forall_congr' fun _ => parity_bit a i n

private def starBoard (n : Nat) : XORSAT.System := (List.range n).map fun i => ⟨[i,0],false⟩

private theorem star_narrow (n : Nat) : AffineWidthTwo.Narrow (starBoard n) := by
  intro e used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl _

private theorem star_exact (n : Nat) (a : Nat → Bool) :
    (starBoard n).Holds a ↔ ∀ i < n, a i = a 0 := by
  simp only [AffineSystem.Holds,starBoard,List.forall_mem_map,List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases x : a i <;> cases y : a 0 <;> simp [AffineEquation.Holds,Bool.add_eq_xor,x,y]

/-- These two pins share the opposite or equal demanded value on the all-equal public names. -/
def pins (different : Bool) : CNF Nat := [[(0,false)],[(1,different)]]

def pinnedFormula (n : Nat) (different : Bool) : CNF Nat :=
  AffineScopedImage.reify (PhaseBarrier.gates n) (PhaseBarrier.scaffold n ++ pins different)

private theorem thin_scaffold (n : Nat) : ProjectedPins.Binary (PhaseBarrier.scaffold n) := by
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl _

private theorem thin_pins (different : Bool) : ProjectedPins.Binary (pins different) := by
  intro r used
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact Nat.le_succ _

private def mixedWith (n : Nat) (extra : CNF Nat) : Mixed :=
  ((PhaseBarrier.extracted n).1,PhaseBarrier.scaffold n ++ extra)

private theorem summary {n : Nat} (positive : 0 < n) {extra : CNF Nat}
    (extraNames : ∀ v ∈ extra.vars, v < n) :
    AffineWidthTwo.Equivalent (LocalRank.project (mixedWith n extra) []).1 (starBoard n) := by
  intro a
  rw [project_visible,star_exact]
  constructor
  · rintro ⟨w,holds,agrees⟩ i small
    have h := (extracted_holds n w).mp holds
    have name {v : Nat} (lt : v < n) : v ∈ (mixedWith n extra).2.vars := by
      change v ∈ (PhaseBarrier.scaffold n ++ extra).vars
      rw [CNF.vars_append]
      exact List.mem_append_left _ (frame_public lt)
    have i_agree : w i = a i := agrees i (.inl (name small))
    have zero_agree : w 0 = a 0 := agrees 0 (.inl (name positive))
    exact i_agree.symm.trans ((h i small).trans ((h 0 positive).symm.trans zero_agree))
  · intro uniform
    let w (v : Nat) := if v = n then a 0 else if v = n+1 then false else a v
    refine ⟨w,(extracted_holds n w).mpr ?_,?_⟩
    · intro i small
      have away₁ : i ≠ n := by omega
      have away₂ : i ≠ n+1 := by omega
      have different : n+1 ≠ n := by omega
      simpa [w,away₁,away₂,different] using uniform i small
    · intro v hv
      have old : v ∈ (PhaseBarrier.scaffold n ++ extra).vars := hv.resolve_right List.not_mem_nil
      rw [CNF.vars_append] at old
      rcases List.mem_append.mp old with main | additional
      · rcases frame_names main with small | rfl
        · have away₁ : v ≠ n := by omega
          have away₂ : v ≠ n+1 := by omega
          simp [w,away₁,away₂]
        · have away₁ : PhaseBarrier.guard n ≠ n := by unfold PhaseBarrier.guard; omega
          have away₂ : PhaseBarrier.guard n ≠ n+1 := by unfold PhaseBarrier.guard; omega
          simp [w,away₁,away₂]
      · have small := extraNames v additional
        have away₁ : v ≠ n := by omega
        have away₂ : v ≠ n+1 := by omega
        simp [w,away₁,away₂]

private theorem thin_mixed (n : Nat) {extra : CNF Nat} (thin : ProjectedPins.Binary extra) :
    ProjectedPins.Binary (mixedWith n extra).2 :=
  fun r seen => (List.mem_append.mp seen).elim (thin_scaffold n r) (thin r)

private theorem recognized {n : Nat} (positive : 0 < n) {extra : CNF Nat}
    (thin : ProjectedPins.Binary extra) (extraNames : ∀ v ∈ extra.vars, v < n) :
    (AffineBinaryAbsorption.solveBinary (mixedWith n extra)).isSome = true :=
  (binary_recognizes (thin_mixed n thin)).mpr ⟨_,star_narrow n,summary positive extraNames⟩

theorem phase_family_accepts {n : Nat} (positive : 0 < n) :
    attempt (PhaseBarrier.formula n) = some true := by
  have noNames : ∀ v ∈ CNF.vars ([] : CNF Nat), v < n := by simp [CNF.mem_vars]
  obtain ⟨b,decision⟩ := Option.isSome_iff_exists.mp
    (recognized (extra := []) positive (by simp [ProjectedPins.Binary]) noNames)
  have original : mixedWith n [] = PhaseBarrier.extracted n := by
    simp [mixedWith,PhaseBarrier.extracted]
  rw [original,← PhaseBarrier.decoded] at decision
  have seen : attempt (PhaseBarrier.formula n) = some b := decision
  exact seen.trans (congrArg some ((attempt_exact seen).mpr (PhaseBarrier.formula_satisfiable n)))

theorem phase_family_strict_gain {n cap : Nat} (positive : 0 < n) (short : cap < 2^n)
    (rank held width : Nat) :
    Raw.attempt rank cap held width (PhaseBarrier.formula n) = none ∧
      solveCNF rank cap held width (PhaseBarrier.formula n) = some true := by
  refine ⟨PhaseBarrier.raw_phase_cap_declines positive short rank held width,?_⟩
  exact solve_cnf_from_early (phase_family_accepts positive)

private theorem pin_names {n : Nat} (size : 2 ≤ n) (different : Bool) :
    ∀ v ∈ (pins different).vars, v < n := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp at hl <;> omega

private theorem decoded_pins (n : Nat) (different : Bool) :
    Raw.decode (pinnedFormula n different) = mixedWith n (pins different) :=
  Raw.decode_reify _ _ (thin_mixed n (thin_pins different))

theorem pinned_width (n : Nat) (different : Bool) :
    ∀ r ∈ pinnedFormula n different, r.length ≤ 3 := by
  intro r used
  change r ∈ (PhaseBarrier.gates n).flatMap AffineCertificate.rows ++
    (PhaseBarrier.scaffold n ++ pins different) at used
  rw [←List.append_assoc] at used
  rcases List.mem_append.mp used with original | pin
  · exact PhaseBarrier.formula_width n r original
  · exact (thin_pins different r pin).trans (Nat.le_succ _)

private theorem pinned_sat {n : Nat} (size : 2 ≤ n) (different : Bool) :
    (pinnedFormula n different).Satisfiable ↔ different = false := by
  rw [←Raw.decode_sat,decoded_pins,←project_sat (mixedWith n (pins different)) []]
  change (∃ a, (LocalRank.project (mixedWith n (pins different)) []).1.Holds a ∧
    (PhaseBarrier.scaffold n ++ pins different).eval a = true) ↔ different = false
  have equiv := summary (n := n) (extra := pins different) (by omega) (pin_names size different)
  have view (a : Nat → Bool) := (equiv a).trans (star_exact n a)
  simp only [view,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨a,values,_,given⟩
    have pair : a 0 = false ∧ a 1 = different := by
      simpa [pins,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using given
    exact pair.2.symm.trans ((values 1 (by omega)).trans pair.1)
  · rintro rfl
    let a (i : Nat) := if i = PhaseBarrier.guard n then true else false
    have uniform (i : Nat) (small : i < n) : a i = false := by
      have away : i ≠ PhaseBarrier.guard n := by unfold PhaseBarrier.guard; omega
      simp [a,away]
    refine ⟨a,fun i small => (uniform i small).trans (uniform 0 (by omega)).symm,?_,?_⟩
    · apply (CNF.eval_eq_true_iff _ _).mpr
      intro r used
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨(PhaseBarrier.guard n,true),by simp,by simp [a]⟩
    · simp [pins,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,
        uniform 0 (by omega),uniform 1 (by omega)]

theorem pinned_verdict {n : Nat} (size : 2 ≤ n) (different : Bool) :
    attempt (pinnedFormula n different) = some (!different) := by
  obtain ⟨b,decision⟩ := Option.isSome_iff_exists.mp
    (recognized (n := n) (extra := pins different) (by omega) (thin_pins different) (pin_names size different))
  rw [← decoded_pins] at decision
  have early : attempt (pinnedFormula n different) = some b := decision
  have outcome := (attempt_exact early).trans (pinned_sat size different)
  have same : b = !different := Bool.eq_iff_iff.mpr (by simpa using outcome)
  exact early.trans (congrArg some same)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.BeforePhases
