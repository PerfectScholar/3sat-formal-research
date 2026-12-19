import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThresholdScope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime rawModelDecide rawBooleanDecide

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ds := encList (encPair N I)
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev H := encPair M I
private abbrev O := encOption B
private abbrev P := encPair H N

theorem zero_projection_poly : ComputableInPolyTime zeroProjection P H := by
  let p := fst H N
  let singleton := cons' (snd H N) (const (encOut:=Ns) [])
  exact (clear_model_poly.comp (p.fst'.prod singleton)).prod p.snd'

theorem threshold_scope_seed_poly : ComputableInPolyTime thresholdScopeSeed H Ns := by
  let query := raw_model_decide_poly.comp zero_projection_poly
  let test := beq query (const (encOut:=O) (some false))
  exact filterWithInput (test:=fun (p : ThresholdModel) u=>rawModelDecide (zeroProjection (p,u))==some false)
    (model_names_poly.comp (fst M I)) test

private def thresholdScopeListBound (p : ThresholdModel) : Nat :=
  let n := (Ns (modelNames p.1)).length
  n*(2*n+1)

private theorem threshold_scope_list_bound_poly :
    PolyBounded (fun p : ThresholdModel=>(H p).length) thresholdScopeListBound := by
  unfold thresholdScopeListBound
  have h := (model_names_poly.comp (fst M I)).polyBounded_length
  exact h.mul (((PolyBounded.const 2).mul h).add (.const 1))

theorem threshold_scope_iterate_encoded_bound (p : ThresholdModel) (i : Nat) :
    (Ns ((scopeAdvance p.1)^[i] (thresholdScopeSeed p))).length ≤ thresholdScopeListBound p := by
  let ns := (scopeAdvance p.1)^[i] (thresholdScopeSeed p)
  let n := (Ns (modelNames p.1)).length
  obtain ⟨nd,sub⟩ := scope_iterate_support p.1 (thresholdScopeSeed p) i
    (threshold_seed_support p).1 (threshold_seed_support p).2
  have len : ns.length≤n := (nd.length_le_of_subset sub).trans (length_le_length_encList N _)
  have bits : ∀ v∈ns,(N v).length≤n := fun v vm=>length_le_encList_of_mem N (sub vm)
  exact (length_encList_le N ns bits).trans (Nat.mul_le_mul_right _ len)

theorem threshold_scope_poly : ComputableInPolyTime thresholdScope H Ns :=
  iterateWith (step:=scopeAdvance) (fst M I) ((length_list N).comp (model_names_poly.comp (fst M I)))
    threshold_scope_seed_poly scope_advance_poly threshold_scope_list_bound_poly
    (fun p i _=>threshold_scope_iterate_encoded_bound p i)

theorem threshold_scope_complete_poly : ComputableInPolyTime thresholdScopeComplete H B := by
  let names := model_names_poly.comp (fst M I)
  let signed := contains (threshold_scope_poly.comp (fst H N)) (snd H N)
  exact allWithInput (test:=fun (p : ThresholdModel) u=>(thresholdScope p).contains u) names signed

theorem threshold_scope_energy_poly : ComputableInPolyTime thresholdScopeEnergy H encEnergy :=
  threshold_scope_complete_poly.ite sign_domain_energy_poly (mixed_energy_poly.comp (threshold_scope_poly.prod id'))

theorem seeded_model_decide_poly : ComputableInPolyTime seededModelDecide H O :=
  Recover.FourBoundary.or_else_poly raw_model_decide_poly
    (raw_boolean_decide_poly.comp (threshold_scope_energy_poly.comp sign_pair_normalize_poly))

#print axioms zero_projection_poly
#print axioms threshold_scope_seed_poly
#print axioms threshold_scope_poly
#print axioms threshold_scope_energy_poly
#print axioms seeded_model_decide_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
