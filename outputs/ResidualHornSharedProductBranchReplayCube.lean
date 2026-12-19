import ResidualHornSharedProductBranchReplayPath

/-! Single coordinate changes among genuine covers generate every free projected word. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins twist twist_holds)

set_option maxHeartbeats 2100000
set_option maxRecDepth 19000

def Loopless (es : Edges) : Prop := ∀ e ∈ es,e.1 ≠ e.2

def Free (es : Edges) (ps : Pins) (v : Nat) : Prop := off ps v = false ∧ forced es ps v = false

def Respects (es : Edges) (ps : Pins) (v : Nat) (b : Bool) : Prop :=
  (off ps v = true → b = false) ∧ (forced es ps v = true → b = true)

private def lowerOne (ps : Pins) (v : Nat) : Assignment := fun w => if w = v then false else allFree ps w

private theorem warm_neighbor {es : Edges} {ps : Pins} {v : Nat} (openV : Free es ps v) {u : Nat}
    (near : Adj es v u) : allFree ps u = true := by
  cases hu : off ps u
  · simp [allFree,hu]
  · have hot : forced es ps v = true :=
      (forced_exact ..).mpr (.inr ⟨u,List.contains_iff_mem.mp hu,near⟩)
    exact (Bool.false_ne_true (openV.2.symm.trans hot)).elim

private theorem lowerOne_cover {es : Edges} {ps : Pins} {v : Nat}
    (ok : Coherent es ps) (shape : Loopless es) (openV : Free es ps v) : Cover es (lowerOne ps v) := by
  intro e he
  by_cases atLeft : e.1 = v
  · have distinct := (shape e he).symm
    have other : e.2 ≠ v := by rwa [← atLeft]
    have near : Adj es v e.2 := .inl (by rwa [← atLeft])
    exact .inr (by simp [lowerOne,other,warm_neighbor openV near])
  by_cases atRight : e.2 = v
  · have near : Adj es v e.1 := .inr (by rwa [← atRight])
    exact .inl (by simp [lowerOne,atLeft,warm_neighbor openV near])
  simpa [lowerOne,atLeft,atRight] using allFree_cover ok e he

private theorem base_holds {es : Edges} {ps : Pins} {F : Equations}
    (ok : Coherent es ps) (keeps : Keeps es ps F) : F.Holds (moments (allFree ps)) :=
  keeps _ (allFree_cover ok) (request (es := es) (fun v h => by simp [allFree,h])
    (fun v h => by simp [allFree,coherent_on ok h]))

private theorem lowerOne_holds {es : Edges} {ps : Pins} {F : Equations} {v : Nat}
    (ok : Coherent es ps) (shape : Loopless es) (keeps : Keeps es ps F) (openV : Free es ps v) :
    F.Holds (moments (lowerOne ps v)) := by
  apply keeps _ (lowerOne_cover ok shape openV)
  apply request (es := es)
  · intro w h
    by_cases eq : w = v <;> simp [lowerOne,allFree,eq,h]
  · intro w h
    have ne : w ≠ v := fun eq => Bool.false_ne_true (openV.2.symm.trans (eq ▸ h))
    simp [lowerOne,allFree,ne,coherent_on ok h]

theorem can_toggle_free {es : Edges} {ps : Pins} {F : Equations} {v : Nat}
    (ok : Coherent es ps) (shape : Loopless es) (keeps : Keeps es ps F) (openV : Free es ps v)
    {z : Assignment} (on : F.Holds z) :
    ∃ next, F.Holds next ∧ ∀ w,readback next w = if w = v then !readback z w else readback z w := by
  refine ⟨twist z (moments (allFree ps)) (moments (lowerOne ps v)),
    twist_holds on (base_holds ok keeps) (lowerOne_holds ok shape keeps openV),fun w => ?_⟩
  change (z (single w) + moments (allFree ps) (single w) + moments (lowerOne ps v) (single w) : Bool) = _
  simp only [moments_single]
  by_cases eq : w = v
  · subst w
    cases h : z (single v) <;> simp [lowerOne,allFree,openV.1,h,readback,Bool.add_eq_xor]
  · cases h : allFree ps w <;> cases bit : z (single w) <;>
      simp [lowerOne,eq,h,bit,readback,Bool.add_eq_xor]

theorem free_projection_surjective {es : Edges} {ps : Pins} {F : Equations}
    (ok : Coherent es ps) (shape : Loopless es) (keeps : Keeps es ps F) (ns : Names)
    (available : ∀ v ∈ ns, Free es ps v) (target : Assignment) :
    ∃ z,F.Holds z ∧ ∀ v ∈ ns,readback z v = target v := by
  induction ns with
  | nil => exact ⟨moments (allFree ps),base_holds ok keeps,by simp⟩
  | cons v ns ih =>
    obtain ⟨z,on,previous⟩ := ih fun w hw => available w (List.mem_cons_of_mem _ hw)
    by_cases same : readback z v = target v
    · exact ⟨z,on,by simpa only [List.forall_mem_cons] using And.intro same previous⟩
    · obtain ⟨next,fit,flip⟩ := can_toggle_free ok shape keeps (available v (by simp)) on
      have head : readback next v = target v := by
        rw [flip,ite_eq_left rfl]
        cases hv : readback z v <;> cases ht : target v <;> simp_all
      exact ⟨next,fit,fun w hw => by
        rcases List.mem_cons.mp hw with rfl | rest
        · exact head
        · by_cases eq : w = v
          · simpa only [eq] using head
          · rw [flip,ite_eq_right eq,previous _ rest]⟩

theorem projection_cube {es : Edges} {ps : Pins} {F : Equations}
    (ok : Coherent es ps) (shape : Loopless es) (keeps : Keeps es ps F)
    (bounds : ∀ z,F.Holds z → ∀ v,Respects es ps v (readback z v)) (ns : Names) (target : Assignment) :
    (∃ z,F.Holds z ∧ ∀ v ∈ ns,readback z v = target v) ↔ ∀ v ∈ ns,Respects es ps v (target v) := by
  classical
  constructor
  · rintro ⟨z,fit,agrees⟩ v hv
    rw [← agrees v hv]
    exact bounds z fit v
  · intro valid
    let freeNs := ns.filter fun v => decide (Free es ps v)
    obtain ⟨z,fit,agrees⟩ := free_projection_surjective ok shape keeps freeNs
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) target
    refine ⟨z,fit,fun v hv => ?_⟩
    by_cases cold : off ps v = true
    · exact ((bounds z fit v).1 cold).trans ((valid v hv).1 cold).symm
    by_cases hot : forced es ps v = true
    · exact ((bounds z fit v).2 hot).trans ((valid v hv).2 hot).symm
    exact agrees _ (List.mem_filter.mpr ⟨hv,decide_eq_true ⟨Bool.eq_false_iff.mpr cold,Bool.eq_false_iff.mpr hot⟩⟩)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier
