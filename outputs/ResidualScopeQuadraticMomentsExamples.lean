import ResidualScopeQuadraticMomentsNative

/-! Three sign changes on a tetrahedral family leave one uncancelled constant. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity
open ScopeAffineSamples (AffineReads affineReads_congr affineReads_triple row_affine xorTriple)
open SameScopeTrim (Table value)

def signedFaces : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(0,true),(2,true),(3,false)],
   [(0,true),(1,false),(3,true)],[(1,true),(2,true),(3,true)]]

def asCNF (faces : CNF Nat) : CNF Nat := faces.flatMap fun r => [r,GlobalCut.opposite r]

theorem faces_odd : AffineCertificate.charge (equations signedFaces) = true := by decide +kernel

theorem faces_balanced : AffineCertificate.balanced (equations signedFaces) := by
  apply AffineCertificate.balanced_of_pairs (es :=
    [pair 0 1,pair 0 2,pair 0 3,pair 1 2,pair 1 3,pair 2 3,atom 1,atom 2,atom 3])
  decide +kernel

theorem signed_faces_no_coloring : ¬ signedFaces.NAESatisfiable := by
  rintro ⟨a,model⟩
  have width : ∀ r ∈ signedFaces, r.length = 3 := by decide +kernel
  exact AffineCertificate.odd_balanced_unsat faces_balanced faces_odd
    ⟨interpret a,(equations_exact width a).mpr model⟩

theorem signed_faces_entry : run (asCNF signedFaces) = some false := by
  have hit : attempt (asCNF signedFaces) = some false := by decide +kernel
  simp [run,hit]

theorem deleted_face_sat : (asCNF (signedFaces.drop 1)).Satisfiable :=
  ⟨fun x => x == 2,by decide +kernel⟩

private def affineZero (t : Table) : Prop :=
  (∃ w ∈ t.2, ∀ v ∈ t.1, value t.1 w v = false) ∨
  (∃ w ∈ t.2, ∃ z ∈ t.2, ∃ k ∈ t.2,
    ∀ v ∈ t.1, xorTriple (value t.1 w) (value t.1 z) (value t.1 k) v = false)

private instance (t : Table) : Decidable (affineZero t) := by unfold affineZero; infer_instance

private theorem affine_zero_ok {t : Table} (h : affineZero t) : AffineReads t (fun _ => false) := by
  rcases h with ⟨w,used,eq⟩ | ⟨w,hw,z,hz,k,hk,eq⟩
  · exact (affineReads_congr eq).mp (row_affine used)
  · exact (affineReads_congr (t := t) eq).mp
      (affineReads_triple t _ _ _ (row_affine hw) (row_affine hz) (row_affine hk))

theorem signed_faces_misses_first_moments : ScopeAffineSamples.attempt (asCNF signedFaces) = none := by
  let ts := ScopeConsistency.tables (asCNF signedFaces)
  have cert : ∀ t ∈ ScopePairLift.lift ts, affineZero t := by decide +kernel
  obtain ⟨b,model,_⟩ := (ScopeAffineSamples.board_joint_hull ts (fun _ => false)).mpr
    (fun t used => affine_zero_ok (cert t used))
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨b,model⟩
  simp [ScopeAffineSamples.attempt,ScopeAffineSamples.refutes,ts] at yes ⊢
  simp [yes]

theorem signed_faces_preceding_feedback : ScopeAffineFeedback.attempt (asCNF signedFaces) = some false := by
  let ts := ScopeConsistency.tables (asCNF signedFaces)
  let cover := ScopePairLift.lift ts
  -- The pairs (0,1) and (2,3) both see all four names.
  let blocks := [cover.getD 4 ([],[]),cover.getD 9 ([],[])]
  have chosen : blocks ⊆ cover := by decide +kernel
  have dead : ScopeConsistency.emptyTable ((ScopePairLift.pass^[1]) blocks) = true := by decide +kernel
  have joint := ScopeAffineFeedback.rejects_overlap (ScopePairLift.sparse_rejects chosen dead)
  have width : SharedSelectors.widthCheck (asCNF signedFaces) = true := by decide +kernel
  simp only [ScopeAffineFeedback.attempt,width,ScopeAffineFeedback.rejectEarly_exact,joint,
    Bool.and_self,ite_true,ts]

end CanonicalResidual.NAE.QuadraticMoments
