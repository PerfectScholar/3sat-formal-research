import ResidualHornSharedJoinNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness

open Cslib.Logic.PL Cslib.Complexity
open SharedClosure (Job shared ask ask_exact eligible boardModel)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

theorem no_unary_progress (f : CNF Nat) :
    let bs := encode f
    let p : Job := (bs,shared bs)
    SharedClosure.closure 1 p = p.2 ∧ SharedClosure.live 1 p p.2 = true := by
  let bs := encode f
  let s := shared bs
  let p : Job := (bs,s)
  have noDemand : SharedClosure.positive s s = [] := by simp [SharedClosure.positive,SharedClosure.demanded]
  have pairwise (b : Mixed) (hb : b ∈ bs) : SharedBinary.localFits b s (fun _ => false) :=
    (SharedBinary.envelope_exact (encode_shape f b hb) s _).mp
      ((SharedBinary.frame_eval 1 p _).mp (binary_zero_model f) b hb)
  have stays : SharedClosure.advance 1 p s = s := by
    unfold SharedClosure.advance
    apply List.filter_eq_self.mpr
    intro v hv
    apply List.all_eq_true.mpr
    intro b hb
    have sub : ([v] : Names) ⊆ s := fun _ h => (List.mem_singleton.mp h).symm ▸ hv
    obtain ⟨w,hw,agree⟩ := pairwise b hb [v] sub (by simp)
    apply (ask_exact (encode_shape f b hb) _).mpr
    change SharedClosure.localModel b ((v,false)::SharedClosure.positive s s)
    rw [noDemand]
    exact ⟨w,hw,fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact agree v (by simp)⟩
  refine ⟨Function.iterate_fixed stays s.length,?_⟩
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨w,hw,_⟩ := pairwise b hb [] (List.nil_subset _) (by decide)
  apply (ask_exact (encode_shape f b hb) _).mpr
  change SharedClosure.localModel b (SharedClosure.positive s s)
  rw [noDemand]
  exact ⟨w,hw,fun _ h => nomatch h⟩

theorem existing_run_abstains_on_unsat_image {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3)
    (unsat : ¬ f.Satisfiable) : SharedAffine.run 1 (encode f) = none := by
  let bs := encode f
  let s := shared bs
  let p : Job := (bs,s)
  have shape : bs.all (eligible 1) = true := List.all_eq_true.mpr (encode_shape f)
  have noModel : ¬ ∃ a,boardModel bs a := fun h => unsat ((encode_exact width).mp h)
  have oldLive := no_unary_progress f
  have oldStable : SharedClosure.closure 1 p = s := oldLive.1
  have oldFeasible : SharedClosure.live 1 p s = true := oldLive.2
  have oldNo : SharedClosure.solve 1 bs ≠ some false := by
    change (if bs.all (eligible 1) then SharedClosure.decideWith 1 p (SharedClosure.closure 1 p) else none) ≠ _
    simp [shape,oldStable,SharedClosure.decideWith,oldFeasible]
  have binLive : TwoSAT.solve (binary bs) = true :=
    (TwoSAT.solve_eq_true_iff_mem _).mpr ((mem_TwoSAT ..).mpr
      ⟨SharedBinary.frame_binary 1 p,binary_always_live f⟩)
  have binNo : SharedBinary.solve 1 bs ≠ some false := by
    change (if bs.all (eligible 1) then SharedBinary.decideWith 1 (p,binary bs) else none) ≠ _
    simp [shape,SharedBinary.decideWith,binLive]
  have affLive : XORSAT.solve (affine bs) = true := (XORSAT.solve_eq_true_iff _).mpr (affine_always_live f)
  have affNo : SharedAffine.solve 1 bs ≠ some false := by
    change (if bs.all (eligible 1) then SharedAffine.decideWith 1 (p,affine bs) else none) ≠ _
    simp [shape,SharedAffine.decideWith,affLive]
  have mustAbstain (value : Option Bool) (no : value ≠ some false) (yes : value ≠ some true) : value = none := by
    rcases value with _ | (_ | _)
    · rfl
    · exact (no rfl).elim
    · exact (yes rfl).elim
  have oldNone := mustAbstain (SharedClosure.solve 1 bs) oldNo
    (fun h => noModel ((SharedClosure.solve_exact h).mp rfl))
  have binNone := mustAbstain (SharedBinary.solve 1 bs) binNo
    (fun h => noModel ((SharedBinary.solve_exact h).mp rfl))
  have affNone := mustAbstain (SharedAffine.solve 1 bs) affNo
    (fun h => noModel ((SharedAffine.solve_exact h).mp rfl))
  change SharedAffine.run 1 bs = none
  simp [SharedAffine.run,SharedBinary.run,oldNone,binNone,affNone]

private def conflicting : CNF Nat := [[(0,true),(0,true),(0,true)],[(0,false),(0,false),(0,false)]]

theorem conflicting_control : (encode conflicting).length = 8 ∧
    (binary (encode conflicting)).Satisfiable ∧ XORSAT.Satisfiable (affine (encode conflicting)) ∧
    ¬ Joint (summarize (encode conflicting)) ∧ SharedAffine.run 1 (encode conflicting) = none := by
  have width : ∀ r ∈ conflicting,r.length = 3 := by simp [conflicting]
  have unsat : ¬ conflicting.Satisfiable := by
    rintro ⟨a,model⟩
    cases h : a 0 <;> simp [conflicting,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model
  exact ⟨by rw [encode_length]; rfl,binary_always_live _,affine_always_live _,
    fun h => unsat ((encode_frames_exact width).mp h),existing_run_abstains_on_unsat_image width unsat⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness
