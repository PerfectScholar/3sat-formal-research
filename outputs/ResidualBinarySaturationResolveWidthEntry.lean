import ResidualBinarySaturationResolveWidth
import ResidualBinarySaturationTriangleFreeBarrier

/-! Lifting the restrictions and resolving the sign table yield a width
bound for both existing binary-feedback entry points. -/
namespace CanonicalResidual.LocalBinary.ResolveWidth

open Cslib.Logic.PL
open UnitCutWidth (covered_empty restriction_source)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width (weaken)
open CanonicalResidual.LiteralSelector.NAEMotif (neg)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection (Scope)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
  (rejectCore add batch_mem allScopes rejects)

set_option maxHeartbeats 1300000

theorem pinned_rejection_explained {w : Nat} {f h : CNF Nat} (pins : Clause Nat)
    (cap : pins.length + 2 ≤ w) (why : ∀ r ∈ h, Explained w f r)
    (hit : rejectCore (h.restrictList pins) = true) : Explained w f (pins.map neg) := by
  apply core_rejection_explained (by simpa only [List.length_map] using cap) _ hit
  intro r hr
  obtain ⟨s,hs,sub⟩ := restriction_source hr
  exact weaken (why s hs) sub

private theorem explains_start {w : Nat} {f : CNF Nat} (three : 3 ≤ w) (small : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ f, Explained w f r :=
  fun r hr => explains_input hr ((small r hr).trans three)

private theorem explains_add {w : Nat} {f h : CNF Nat} (four : 4 ≤ w)
    (why : ∀ r ∈ h, Explained w f r) (scopes : List Scope) :
    ∀ r ∈ add h scopes, Explained w f r := by
  intro r hr
  rcases List.mem_append.mp hr with old | learned
  · exact why r old
  obtain ⟨s,_,bits,_,yes,rfl⟩ := batch_mem.mp learned
  let pins : Clause Nat := [(s.1,bits.1),(s.2,bits.2)]
  have hit : rejectCore (h.restrictList pins) = true := (Bool.and_eq_true_iff.mp yes).2
  exact pinned_rejection_explained pins four why hit

theorem explains_schedule {w : Nat} {f : CNF Nat} (four : 4 ≤ w) (small : ∀ r ∈ f,r.length ≤ 3)
    (jobs : List (List Scope)) : ∀ r ∈ jobs.foldl add f, Explained w f r := by
  have go (h : CNF Nat) (why : ∀ r ∈ h, Explained w f r) (todo : List (List Scope)) :
      ∀ r ∈ todo.foldl add h, Explained w f r := by
    induction todo generalizing h with
    | nil => exact why
    | cons job rest ih => exact ih (add h job) (explains_add four why job)
  exact go f (explains_start (by omega) small) jobs

private theorem refutation_of_explained {w : Nat} {f : CNF Nat} (dead : Explained w f []) : f.RefutableInWidth w := by
  rcases dead with ⟨v,h,_⟩ | proof
  · exact (List.not_mem_nil h).elim
  · exact covered_empty proof

theorem schedule_width_four {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3)
    (jobs : List (List Scope)) (hit : rejectCore (jobs.foldl add f) = true) : f.RefutableInWidth 4 := by
  apply refutation_of_explained
  exact core_rejection_explained (g := []) (by decide)
    (by simpa only [List.nil_append] using explains_schedule (by decide : 4 ≤ 4) small jobs) hit

theorem two_pin_width_four {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) (hit : rejects f = true) :
    f.RefutableInWidth 4 :=
  schedule_width_four small [allScopes f,allScopes f] hit

private theorem discharge_names {w : Nat} {f : CNF Nat} (names : List Nat) (unique : names.Nodup)
    (carried : Clause Nat) (room : carried.length + names.length ≤ w)
    (all : ∀ a : Nat → Bool, Explained w f (carried ++ names.map fun v => (v,!(a v)))) :
    Explained w f carried := by
  induction names generalizing carried with
  | nil => simpa only [List.map_nil,List.append_nil] using all (fun _ => false)
  | cons v names ih =>
    have nv := List.nodup_cons.mp unique
    have step (bit : Bool) : Explained w f (carried ++ [(v,bit)]) := by
      have nextRoom : (carried ++ [(v,bit)]).length + names.length ≤ w := by
        simp only [List.length_append,List.length_cons,List.length_nil] at room ⊢
        omega
      apply ih nv.2 _ nextRoom
      intro a
      let b := Function.update a v (!bit)
      have here : b v = !bit := Function.update_self ..
      have rest : (names.map fun k => (k,!(b k))) = names.map fun k => (k,!(a k)) := by
        apply List.map_congr_left
        intro k inside
        have ne : k ≠ v := fun eq => nv.1 (eq ▸ inside)
        simp [b,Function.update_of_ne ne]
      have checked := all b
      simp only [List.map_cons,here,Bool.not_not,rest] at checked
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using checked
    exact cancel_last (by omega) (v,true) (step true) (step false)

/-- Any exhaustive split on distinct names that is accepted by this local
    checker yields an ordinary resolution refutation. -/
theorem exhaustive_cut_width {w : Nat} {f : CNF Nat} (three : 3 ≤ w) (small : ∀ r ∈ f,r.length ≤ 3)
    (names : List Nat) (unique : names.Nodup) (cap : names.length + 2 ≤ w)
    (all : ∀ a : Nat → Bool, rejectCore (f.restrictList (names.map fun v => (v,a v))) = true) :
    f.RefutableInWidth w := by
  apply refutation_of_explained
  apply discharge_names names unique [] (by simp; omega)
  intro a
  have checked := pinned_rejection_explained (names.map fun v => (v,a v))
    (by simpa using cap) (explains_start three small) (all a)
  simpa [List.map_map,Function.comp_def,neg] using checked

theorem three_pin_scope_width_five {f : CNF Nat} {s : ThreePin.Scope} (small : ∀ r ∈ f,r.length ≤ 3)
    (hit : ThreePin.rejectsAt f s = true) : f.RefutableInWidth 5 := by
  obtain ⟨first,second,all⟩ := (ThreePin.rejectsAt_iff f s).mp hit
  apply exhaustive_cut_width (by decide) small [s.1,s.2.1,s.2.2]
    (by simp [first.ne,second.ne,(first.trans second).ne]) (by simp)
  intro a
  exact all (a s.1,a s.2.1,a s.2.2)

theorem three_pin_width_five {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3)
    (hit : ThreePin.rejects f = true) : f.RefutableInWidth 5 := by
  obtain ⟨_,_,selected⟩ := List.any_eq_true.mp hit
  obtain ⟨_,_,scope⟩ := List.any_eq_true.mp selected
  exact three_pin_scope_width_five small scope

open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison
  (linear_raw_unsat_unresolved)

theorem triangle_free_width_barrier {f : CNF Nat} (shape : Padding.Shape f) (dead : ¬ f.Satisfiable)
    (wide : ¬ f.RefutableInWidth 5) : ThreePin.run f = none := by
  have quiet : ThreePin.rejects f = false := Bool.eq_false_of_not_eq_true fun hit =>
    wide (three_pin_width_five (fun r hr => (shape.1.1 r hr).1.le) hit)
  simp only [ThreePin.run,quiet,Bool.false_eq_true,ite_false]
  exact TriangleFreeBarrier.triangle_free_unsat_unresolved shape dead

#print axioms pinned_rejection_explained
#print axioms schedule_width_four
#print axioms two_pin_width_four
#print axioms exhaustive_cut_width
#print axioms three_pin_width_five
#print axioms triangle_free_width_barrier

end CanonicalResidual.LocalBinary.ResolveWidth
