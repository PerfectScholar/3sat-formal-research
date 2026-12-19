import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixed
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev O := encOption B

set_option maxHeartbeats 850000
attribute [local irreducible] plan

private theorem advance_poly : ComputableInPolyTime advance (encPair M R) M := by
  let empty := (listIsEmpty' L).comp (snd M R)
  exact empty.ite (fst M R) rewrite_poly

theorem step_poly : ComputableInPolyTime step M M := by
  unfold step
  have input : ComputableInPolyTime (fun s : Mixed => (s,plan s)) M (encPair M R) :=
    (id' (encIn := M)).prod plan_poly
  exact advance_poly.comp input

theorem fuel_poly : ComputableInPolyTime fuel M encUnary :=
  (length_list N).comp (AffineRows.labels_poly.comp (fst G C))

private theorem selected_sublist (ps : Clause Nat) (bs : List Bool) : (selected (ps,bs)).Sublist ps := by
  induction ps generalizing bs with
  | nil => simp [selected]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selected]
    | cons b bs =>
      cases b
      · simpa [selected] using List.Sublist.cons p (ih bs)
      · simpa [selected] using List.Sublist.cons_cons p (ih bs)

theorem plan_sublist (s : Mixed) : (plan s).Sublist (candidates s) := by
  unfold plan
  exact selected_sublist _ _

private theorem units_poly : ComputableInPolyTime ProjectedPins.units R C :=
  map (cons' (id' (encIn := L)) (const (encOut := R) []))

private theorem candidates_units_poly :
    ComputableInPolyTime (fun g : XORSAT.System => ProjectedPins.units (candidates (g,[]))) G C := by
  have input : ComputableInPolyTime (fun g : XORSAT.System => (g,([] : CNF Nat))) G M :=
    (id' (encIn := G)).prod (const (encOut := C) [])
  exact units_poly.comp (candidates_poly.comp input)

private theorem row_bits (ps : Clause Nat) (e : AffineEquation Nat) :
    (E (reduceRow ps e)).length ≤ (E e).length := by
  have kept : ((encList N) (reduceRow ps e).vars).length ≤ ((encList N) e.vars).length :=
    length_encList_sublist N List.filter_sublist
  change (encAffineEquation N (reduceRow ps e)).length ≤ (encAffineEquation N e).length
  enc_len [encAffineEquation_apply,encAffineEquationFields,List.length_singleton]

private theorem restrict_bits (f : CNF Nat) (ps : Clause Nat) :
    (C (f.restrictList ps)).length ≤ (C f).length := by
  induction ps generalizing f with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (f.restrict p.1 p.2)).trans (ProjectionWidth.RelativeBorder.ForcedBatch.restrict_one_bits f p)

private theorem cnf_append (f g : CNF Nat) : (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList R (f ++ g)).length = (encList R f).length + (encList R g).length
  simp only [length_encList,List.map_append,List.sum_append]

theorem step_size (s : Mixed) :
    (G (step s).1).length ≤ (G s.1).length ∧
      (C (step s).2).length ≤ (C s.2).length + (C (ProjectedPins.units (candidates s))).length := by
  by_cases done : plan s = []
  · rw [(step_fixed s).mpr done]
    exact ⟨le_rfl,Nat.le_add_right _ _⟩
  · have actual : step s = rewrite s (plan s) := by
      unfold step advance
      cases h : plan s with
      | nil => exact (done h).elim
      | cons p ps => rfl
    rw [actual]
    refine ⟨length_encList_map_le E E (fun e _ => row_bits (plan s) e),?_⟩
    change (C (ProjectedPins.units (plan s) ++ s.2.restrictList (plan s))).length ≤ _
    have paid : (C (ProjectedPins.units (plan s))).length ≤ (C (ProjectedPins.units (candidates s))).length :=
      length_encList_sublist R ((plan_sublist s).map (fun l => [l]))
    rw [cnf_append]
    exact (Nat.add_le_add paid (restrict_bits s.2 (plan s))).trans_eq (Nat.add_comm _ _)

private def charge (c d : Nat) (s : Mixed) : Nat := c * ((M s).length+1)^d

private def space (c d : Nat) (s : Mixed) : Nat := (M s).length + fuel s * charge c d s

private def invariant (c d : Nat) (input : Mixed) (i : Nat) (current : Mixed) : Prop :=
  (G current.1).length ≤ (G input.1).length ∧
    (C current.2).length ≤ (C input.2).length + i * charge c d input

theorem close_poly : ComputableInPolyTime close M M := by
  obtain ⟨c,d,bounds⟩ := candidates_units_poly.polyBounded_length.exists_le
  have pay : PolyBounded (fun s : Mixed => (M s).length) (charge c d) :=
    PolyBounded.of_forall_le c d (fun _ => le_rfl)
  have size : PolyBounded (fun s : Mixed => (M s).length) (space c d) :=
    PolyBounded.self.add (fuel_poly.polyBounded.mul pay)
  have run := iterate_spec fuel_poly (id' (encIn := M)) step_poly (invariant c d)
    (fun s => ⟨le_rfl,by simp⟩) ?_ size ?_
  · exact run.1
  · intro input i current _ prior
    obtain ⟨a,b⟩ := step_size current
    have aff : (G current.1).length ≤ (M input).length := by
      rw [length_encPair]
      have h := prior.1
      omega
    have cost : (C (ProjectedPins.units (candidates current))).length ≤ charge c d input :=
      (bounds current.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right aff 1) _))
    refine ⟨a.trans prior.1,?_⟩
    calc
      (C (step current).2).length ≤ (C current.2).length + charge c d input :=
        b.trans (Nat.add_le_add_left cost _)
      _ ≤ (C input.2).length + (i+1) * charge c d input := by
        rw [Nat.add_mul,Nat.one_mul,←Nat.add_assoc]
        exact Nat.add_le_add_right prior.2 _
  · intro input i current within prior
    have used := Nat.mul_le_mul_right (charge c d input) within
    unfold space
    simp only [length_encPair]
    have left := prior.1
    have right := prior.2
    omega

theorem prepare_poly : ComputableInPolyTime prepare M M := by
  have hidden : ComputableInPolyTime (fun s : Mixed => AffineAbsorption.hidden (s,[])) M Ns :=
    AffineAbsorption.hidden_poly.comp ((id' (encIn := M)).prod (const (encOut := Ns) []))
  have project : ComputableInPolyTime (fun s : Mixed => LocalRank.project s []) M M :=
    (AffineRows.project_poly.comp ((fst G C).prod hidden)).prod (snd G C)
  exact close_poly.comp project

theorem attempt_mixed_poly (rank cap held width : Nat) :
    ComputableInPolyTime (attemptMixed rank cap held width) M O :=
  (Saturation.attempt_poly rank cap held width).comp prepare_poly

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) C O :=
  (attempt_mixed_poly rank cap held width).comp Raw.decode_poly

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    (attempt_poly rank cap held width) (ContextGround.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed
