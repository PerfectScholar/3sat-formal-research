import ResidualNAEQuadraticCliqueBridge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Edge Labels Linked edgeBit linked_zero)

set_option maxHeartbeats 2150000

private def retainedKeys (keys : List Edge) : List Edge := keys.filter (fun k => detachable keys k == false)

private theorem retained_read {keys : List Edge} {k : Edge} :
    k ∈ retainedKeys keys ↔ k ∈ keys ∧ detachable keys k = false := by
  rw [retainedKeys,List.mem_filter]
  exact and_congr_right (fun _ => beq_iff_eq)

private theorem retained_no_bridge {keys : List Edge} {e : Edge} (seen : e ∈ retainedKeys keys) :
    detachable (retainedKeys keys) e = false := by
  apply Bool.eq_false_iff.mpr
  intro new
  let free := keys.filter (fun d => detachable keys d == true)
  have freeRead (d : Edge) : d ∈ free ↔ d ∈ keys ∧ detachable keys d = true := by
    rw [List.mem_filter]
    exact and_congr_right (fun _ => beq_iff_eq)
  have old : IndependentlySettable keys free := (independent_iff_bridges
    (fun d hd => ((freeRead d).mp hd).1)).mpr (fun d hd => ((freeRead d).mp hd).2)
  have single : IndependentlySettable (retainedKeys keys) [e] :=
    (independent_iff_bridges (fun k hk => (List.mem_singleton.mp hk).symm ▸ seen)).mpr
      (fun k hk => (List.mem_singleton.mp hk).symm ▸ new)
  let target : Labels := fun d => d == e
  obtain ⟨a,chosen,rest⟩ := single (fun _ => false) target
  obtain ⟨b,repair,keep⟩ := old a (fun _ => false)
  obtain ⟨eKey,eCold⟩ := retained_read.mp seen
  have notFree : e ∉ free := by simp [freeRead,eCold]
  have yes : edgeBit b e = true := by
    rw [keep e eKey notFree]
    simpa [target] using chosen e seen List.mem_cons_self
  have zero : ∀ d ∈ without keys e, edgeBit b d = false := by
    intro d hd
    obtain ⟨original,ne⟩ := List.mem_filter.mp hd
    by_cases active : d ∈ free
    · exact repair d original active
    · have neutral : detachable keys d = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        exact active ((freeRead d).mpr ⟨original,hit⟩)
      rw [keep d original active]
      exact (rest d (retained_read.mpr ⟨original,neutral⟩) (by simpa using bne_iff_ne.mp ne)).trans (by rfl)
  have originally : detachable keys e = true := by
    apply (detachable_exact keys e).mpr
    intro path
    have equal := linked_zero zero path
    simp [edgeBit,equal] at yes
  simp [eCold] at originally

private theorem remaining_keys (es : List Coupling) : (remaining es).map Prod.fst = retainedKeys (es.map Prod.fst) := by
  rw [remaining,selected_eq]
  simp [retainedKeys,List.filter_map,Function.comp_def]

theorem retained_row_stable {es : List Coupling} {r : Coupling} (seen : r ∈ remaining es) :
    detachable ((remaining es).map Prod.fst) r.1 = false := by
  rw [remaining_keys]
  apply retained_no_bridge
  rw [← remaining_keys]
  exact List.mem_map_of_mem seen

theorem strip_idempotent (e : Energy) : strip (strip e) = strip e := by
  have gone : removed (remaining e.2) = [] := by
    rw [removed,selected_eq]
    apply List.filter_eq_nil_iff.mpr
    intro r seen
    simp [retained_row_stable seen]
  have stable : remaining (remaining e.2) = remaining e.2 := by
    rw [remaining,selected_eq]
    apply List.filter_eq_self.mpr
    intro r seen
    simp [retained_row_stable seen]
  change ((strip e).1 - Budget.floor (removed (remaining e.2)), remaining (remaining e.2)) = strip e
  rw [gone,stable]
  exact Prod.ext (by simp [Budget.floor]) rfl

#print axioms retained_row_stable
#print axioms strip_idempotent

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge
