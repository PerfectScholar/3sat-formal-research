import ResidualGuardedParityDelayedSyndromeImagePeriods
import ResidualGuardedParityDelayedSyndromeCNFCopyStable
import ResidualGuardedParityDelayedSyndromeOptionSupport

/-! The signature-image alternative cannot reduce a clause-copy guard below copy rank. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL
open SignatureImage (complete coordinatesOf)

private theorem free_scope_empty (f : CNF Nat) : (free (encode f).1 (encode f).2).1 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro v hv
  simpa using every_link_claimed f hv

private theorem free_rigid (f : CNF Nat) : Rigid (encode f).1 (free (encode f).1 (encode f).2) := by
  intro s moves q hq
  have sat : Local (free (encode f).1 (encode f).2) (fun _ => 0) :=
    ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
  obtain ⟨b,_,values⟩ := moves _ sat
  have eq := values q hq
  simp [value,restrict,free_scope_empty f] at eq
  exact eq.symm

private theorem compiled_recovers (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (render : Factor → Factor)
    (scopes : ∀ g ∈ (SignatureImage.compile (encode f).1 (encode f).2).2, (render g).1 = g.1)
    (models : ∀ g ∈ (SignatureImage.compile (encode f).1 (encode f).2).2, ∀ a, Local (render g) a ↔ Local g a)
    (a : Assignment)
    (model : (Periods.saturate (SignatureImage.compile (encode f).1 (encode f).2).1
      ((SignatureImage.compile (encode f).1 (encode f).2).2.map render)).Holds
        (coordinatesOf (encode f).1 (complete (encode f).1 (encode f).2) a)) :
    CopyConsistent f a := by
  let G := (encode f).1
  let fs := (encode f).2
  obtain ⟨s,shifted,moves⟩ :=
    SignatureImage.compiled_saturate_pullback G fs (encode_valid f) render scopes models a model
  have placed : (free G fs,fs.length) ∈ (complete G fs).zipIdx := by
    rw [complete,List.zipIdx_append,Nat.zero_add]
    exact List.mem_append_right _ List.mem_cons_self
  have lastZero (q : Eqn × Nat) (hq : q ∈ G.zipIdx) : s fs.length q.2 = 0 :=
    free_rigid f _ (moves _ placed) q hq
  apply encoded_semantic_recovers f shape a s
  · intro q hq
    have row := shifted q hq
    have total : Periods.shiftSum (complete G fs) 0 q.2 s = Periods.shiftSum fs 0 q.2 s := by
      simp only [Periods.shiftSum,complete,List.zipIdx_append,List.map_append,List.sum_append,
        List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero_add,
        lastZero q hq,add_zero]
    rw [total] at row
    exact row
  · intro p hp
    exact moves p (by rw [complete,List.zipIdx_append]; exact List.mem_append_left _ hp)

private theorem compiled_within_recovers (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (render : Factor → Factor)
    (scopes : ∀ g ∈ (SignatureImage.compile (encode f).1 (encode f).2).2, (render g).1 = g.1)
    (models : ∀ g ∈ (SignatureImage.compile (encode f).1 (encode f).2).2, ∀ a, Local (render g) a ↔ Local g a)
    (a : Assignment)
    (model : (checkRowsWithinAlternatives (SignatureImage.compile (encode f).1 (encode f).2).1
      ((SignatureImage.compile (encode f).1 (encode f).2).2.map render)).Holds
        (coordinatesOf (encode f).1 (complete (encode f).1 (encode f).2) a)) :
    CopyConsistent f a := by
  unfold checkRowsWithinAlternatives at model
  dsimp only at model
  split at model
  · exact compiled_recovers f shape render scopes models a ((GuardBasis.compact_exact ..).mp model)
  · exact copyConsistent_of_guard ((SignatureImage.guard_exact _ _ (encode_valid f) _ a
      (SignatureImage.coordinates_describe _ _ a)).mp ((GuardBasis.compact_exact ..).mp model))

theorem encoded_image_recovers (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (a : Assignment) (model : (imageBlock (encode f).1 (encode f).2).1.Holds
      (coordinatesOf (encode f).1 (complete (encode f).1 (encode f).2) a)) : CopyConsistent f a := by
  let block := SignatureImage.compile (encode f).1 (encode f).2
  have valid : Valid block.2 := SignatureImage.compile_valid ..
  let rewriteFactor := Quotient.improve ∘ Parallels.shorten
  have simple : ∀ g ∈ block.2, (Parallels.shorten g).1 = g.1 := fun _ _ => rfl
  have simpleModels : ∀ g ∈ block.2, ∀ w, Local (Parallels.shorten g) w ↔ Local g w :=
    fun _ _ _ => Parallels.shorten_exact ..
  have scopes : ∀ g ∈ block.2, (rewriteFactor g).1 = g.1 :=
    fun g _ => Quotient.improve_names (Parallels.shorten g)
  have models (g : Factor) (hg : g ∈ block.2) (w : Assignment) : Local (rewriteFactor g) w ↔ Local g w :=
    (Quotient.improve_exact _ w (Parallels.shorten_scoped g (valid.1 g hg))).trans (Parallels.shorten_exact g w)
  change (checkRows block.1 block.2).Holds _ at model
  unfold checkRows at model
  dsimp only at model
  simp only [Parallels.simplify,Quotient.improveBody,List.map_map] at model
  split at model
  · exact compiled_within_recovers f shape _ simple simpleModels a model
  · split at model
    · exact compiled_within_recovers f shape rewriteFactor scopes models a model
    · exact compiled_within_recovers f shape _ simple simpleModels a model

theorem encoded_image_copy_rank_lower (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f) :
    (copyRows f).length ≤ (imageBlock (encode f).1 (encode f).2).1.length := by
  let G := (encode f).1
  let fs := (encode f).2
  let chart := coordinatesOf G (complete G fs)
  have referenceZero : (copyRows f).Holds (fun _ => 0) :=
    (copyRows_exact ..).mpr ⟨fun _ => 0,fun _ _ _ _ => rfl⟩
  have rawZero : G.Holds (fun _ => 0) := by
    intro e he
    obtain ⟨_,_,_,_,rfl⟩ := encoded_link f he
    exact (link_exact ..).mpr rfl
  have imageZero : (imageBlock G fs).1.Holds (fun _ => 0) := by
    have compiledZero := (SignatureImage.guard_exact G fs (encode_valid f) (chart (fun _ => 0)) _
      (SignatureImage.coordinates_describe G (complete G fs) (fun _ => 0))).mpr rawZero
    rw [show chart (fun _ => 0) = (fun _ => 0) from SignatureImage.coordinates_zero ..] at compiledZero
    exact checkRows_relaxes (SignatureImage.compile G fs).1 (SignatureImage.compile G fs).2 _ compiledZero
  exact GuardBasis.minimal_rows_ge_of_linear_pullback (copyRows_minimal f) referenceZero imageZero
    chart (SignatureImage.coordinates_shift G (complete G fs))
    (fun a ok => (copyRows_exact f a).mpr (encoded_image_recovers f shape a ok))

theorem encoded_selectBlock_rows (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (nonempty : 0 < f.length) :
    selectBlock (encode f).1 (encode f).2 = (checkRows (encode f).1 (encode f).2,(encode f).2) := by
  have limit := encoded_image_copy_rank_lower f shape
  rw [← (encoded_checkRows_copy_rank f shape nonempty).1] at limit
  unfold selectBlock
  dsimp only
  split
  · rfl
  · rw [ite_eq_right (Nat.not_lt_of_ge limit)]

theorem encoded_settle_rows (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f)
    (repeats : RepeatsOutside f) (nonempty : 0 < f.length) :
    settle (encode f) = (checkRows (encode f).1 (encode f).2,(encode f).2) := by
  have rawPositive : 0 < (encode f).1.length := by
    rw [(ternary_encode_counts f (fun c hc => (shape c hc).1)).1]
    omega
  have occPositive : 0 < (occurrences f).card := by rw [occurrences_count f shape]; exact rawPositive
  obtain ⟨q,hq⟩ := Finset.card_pos.mp occPositive
  have sourcePositive : 0 < (sourceNames f).card :=
    Finset.card_pos.mpr ⟨q.2,Finset.mem_image_of_mem Prod.snd hq⟩
  have descends : (selectBlock (encode f).1 (encode f).2).1.length < (encode f).1.length := by
    rw [encoded_selectBlock_rows f shape nonempty,(encoded_checkRows_copy_rank f shape nonempty).1,
      copyRows_length,← occurrences_count f shape]
    omega
  rw [settle,dite_eq_left descends,encoded_selectBlock_rows f shape nonempty]
  exact settle_encoded_row_candidate f shape repeats nonempty

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encoded_image_copy_rank_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.encoded_settle_rows
