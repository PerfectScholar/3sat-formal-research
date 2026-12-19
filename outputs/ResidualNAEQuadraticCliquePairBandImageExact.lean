import ResidualNAEQuadraticCliquePairBandImageScore
import ResidualNAEQuadraticCliquePairBandImagePivot
import ResidualNAEQuadraticCliquePairBandFrameExact

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

set_option maxHeartbeats 1900000

private theorem pad_clean (e : Energy) : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _

attribute [local irreducible] pad

theorem validate_outside_relabel {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) :
    ∃ q, validate (relabel f (pad e)) (frameFor f e r) = some q ∧ SameEnergy q (payload f e) := by
  let frame := frameFor f e r
  let image := relabel f (pad e)
  have clean := relabel_canonical inj (pad_clean e)
  have target : image.1 + 9*frame.1*(frame.2.1.length : Int) = (payload f e).1 := by
    change (pad e).1 + 9*frame.1*(frame.2.1.length : Int) = (Budget.normalize e).1
    rw [pad_target,frame_scale,(frame_pairs_perm inj e hr outside).length_eq,List.length_map,strength]
    ring
  obtain ⟨q,hit,same⟩ := validate_recovers_frame
    (e := image) (f := frame) (rows := (payload f e).2) clean (payload_canonical inj e)
    (frame_check_relabel inj e hr outside) (payload_carried inj e hr outside)
    (relabelled_image_score inj e hr outside)
  exact ⟨q,hit,same.1.trans target,same.2⟩

theorem recover_relabelled_pad {f : Nat → Nat} (inj : Function.Injective f) (e : Energy) :
    ∃ q, recover (relabel f (pad e)) = some q ∧ SameEnergy q (payload f e) := by
  let image := relabel f (pad e)
  let k := scale image.2
  let ps := lockCandidates k image.2
  let offer := fun p => validate image (proposal k image.2 ps p)
  have run : recover image = ps.findSome? offer := by
    unfold recover
    rw [Fixed.normalize_id (relabel_canonical inj (pad_clean e))]
  have outside0 : signBand 0 = false := by decide
  have inOwners : (0 : Nat) ∈ owners (Budget.normalize e).2 :=
    List.mem_append_left _ (List.mem_range.mpr (by decide))
  cases found : recover image with
  | none =>
    rw [run] at found
    have used : edge (f (anchor 0)) (f (mate 0)) ∈ ps :=
      (lock_candidates_relabel f e).mpr ⟨0,inOwners,rfl⟩
    have refused := List.findSome?_eq_none_iff.mp found _ used
    obtain ⟨q,hit,_⟩ := validate_outside_relabel inj e inOwners outside0
    change validate image (frameFor f e 0) = none at refused
    rw [hit] at refused
    cases refused
  | some q =>
    have route := found
    rw [run] at route
    obtain ⟨p,seen,hit⟩ := List.exists_of_findSome?_eq_some route
    obtain ⟨r,hr,rfl⟩ := (lock_candidates_relabel f e).mp seen
    change validate image (frameFor f e r) = some q at hit
    cases band : signBand r with
    | false =>
      obtain ⟨v,witness,exactRows⟩ := validate_outside_relabel inj e hr band
      have same : v = q := Option.some.inj (witness.symm.trans hit)
      exact ⟨q,rfl,same ▸ exactRows⟩
    | true =>
      simp only [validate,frame_rejects_inside inj e hr band,Bool.false_eq_true,ite_false] at hit
      cases hit

theorem precondition_relabelled_pad {f : Nat → Nat} (inj : Function.Injective f) (e : Energy) :
    SameEnergy (precondition (relabel f (pad e))) (payload f e) := by
  obtain ⟨q,hit,correct⟩ := recover_relabelled_pad inj e
  simpa only [precondition,hit,Option.getD_some] using correct

#print axioms validate_outside_relabel
#print axioms recover_relabelled_pad
#print axioms precondition_relabelled_pad

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
