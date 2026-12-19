import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationTrajectory
import Mathlib.Data.List.Nodup

/-! Distinguish both values and both possible signs of an alias using model signatures. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open SourceBackdoor (Names)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 850000
attribute [local irreducible] learn Alias.find

def signature (witnesses : List Names) (v : Nat) : List Bool :=
  witnesses.map fun a => a.contains v

def normalized (values : List Bool) : List Bool :=
  values.map fun x => signedValue x (values.headD false)

private theorem normalize_signed (values : List Bool) (sign : Bool) :
    normalized (values.map (signedValue · sign)) = normalized values := by
  cases sign
  · simp [signedValue]
  · cases values with
    | nil => rfl
    | cons h rest => cases h <;> simp [normalized,signedValue,List.map_map,Function.comp_def]

private theorem normalized_of_holds {witnesses : List Names} {p : Link}
    (h : ∀ a ∈ witnesses, Holds p a.contains) :
    normalized (signature witnesses p.1) = normalized (signature witnesses p.2.1) := by
  have raw : signature witnesses p.1 = (signature witnesses p.2.1).map (signedValue · p.2.2) := by
    simp only [signature,List.map_map,Function.comp_def]
    exact List.map_congr_left h
  rw [raw,normalize_signed]

theorem fixed_of_signatures {b : Batch} {ws : List Names} (ready : Ready b)
    (valid : ws.all (checks b) = true)
    (both : (Closure.names b).dedup.all (fun v => (signature ws v).contains false &&
      (signature ws v).contains true) = true)
    (distinct : ((Closure.names b).dedup.map (normalized ∘ signature ws)).Nodup) :
    next b = none := by
  apply (next_none b).mpr
  constructor
  · by_contra nonempty
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
    have live := List.mem_dedup.mpr (Closure.learned_names ready hl)
    have values := List.all_eq_true.mp both l.1 live
    have opposite : (signature ws l.1).contains (!l.2) = true := by
      cases h : l.2
      · simpa only [h,Bool.not_false] using (Bool.and_eq_true_iff.mp values).2
      · simpa only [h,Bool.not_true] using (Bool.and_eq_true_iff.mp values).1
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp opposite)
    have model := model_of_check (List.all_eq_true.mp valid a ha)
    have pinned := learns_only_fixed model hl
    have clash := pinned.symm.trans eq
    have differs (bit : Bool) : bit ≠ !bit := by cases bit <;> decide
    exact differs l.2 clash
  · cases found : Alias.find b with
    | none => rfl
    | some p =>
      obtain ⟨u,v⟩ := find_names found
      obtain ⟨order,sound⟩ := find_sound ready.1 found
      have sameTrace := normalized_of_holds fun a ha => sound a.contains
        (model_of_check (List.all_eq_true.mp valid a ha))
      have same := List.inj_on_of_nodup_map distinct (List.mem_dedup.mpr u) (List.mem_dedup.mpr v) sameTrace
      exact (Nat.ne_of_lt order same.symm).elim

def signatureRows (b : Batch) (ws : List Names) : List (List Bool) :=
  (Closure.names b).dedup.map (signature ws)

/-- A supplied list of models can certify that neither recognizer has a legal next step. -/
def checksFixed (b : Batch) (ws : List Names) : Bool :=
  let rows := signatureRows b ws
  let norm := rows.map normalized
  (ws.all (checks b) && rows.all (fun row => row.contains false && row.contains true)) &&
    (norm.dedup.length == norm.length)

theorem checksFixed_sound {b : Batch} {ws : List Names} (ready : Ready b)
    (cert : checksFixed b ws = true) : next b = none := by
  let rows := signatureRows b ws
  let norm := rows.map normalized
  change ((ws.all (checks b) && rows.all (fun row => row.contains false && row.contains true)) &&
    (norm.dedup.length == norm.length)) = true at cert
  obtain ⟨ahead,count⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨valid,both⟩ := Bool.and_eq_true_iff.mp ahead
  have equal : norm.dedup = norm := (List.dedup_sublist norm).eq_of_length (beq_iff_eq.mp count)
  have distinct : norm.Nodup := equal ▸ List.nodup_dedup norm
  apply fixed_of_signatures ready valid
  · simpa only [rows,signatureRows,List.all_map,Function.comp_def] using both
  · simpa only [norm,rows,signatureRows,List.map_map] using distinct

theorem stop_released : next (merged true) = none := by
  exact checksFixed_sound (ws := stopWords) (mid_ready true) (by decide +kernel)

theorem stop_resolved : next resolved = none := by
  have ready : Ready resolved := next_resolves ▸ (compact_spec (mid_ready false)).1
  exact checksFixed_sound (ws := finalWords) ready (by decide +kernel)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

