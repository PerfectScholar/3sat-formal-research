import ResidualBinaryJoinedDeniedStarsViews

namespace CanonicalResidual.BinaryJoinedDeniedStars

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (Head order)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2250000
attribute [local irreducible] BinaryHeadBundles.solve narrow

def proposed (f : Rows) : List Head := BinaryHeadBundles.heads (BinaryHeadBundles.records f)

def disallowed (f : Rows) : List Head :=
  let data := gather f
  (proposed f).filter (refuses data)

def shorten (heads : List Head) (r : Row) : Row :=
  match r with
  | [x,y,z] =>
    if heads.contains (order x y) then [x,y]
    else if heads.contains (order x z) then [x,z]
    else if heads.contains (order y z) then [y,z]
    else r
  | _ => r

def sweep (f : Rows) : Rows := f.map (shorten (disallowed f))

theorem shorten_sublist (heads : List Head) (r : Row) : (shorten heads r).Sublist r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try exact List.Sublist.refl _
  simp only [shorten]
  split
  · exact .cons_cons _ (.cons_cons _ (.cons _ .slnil))
  · split
    · exact .cons_cons _ (.cons _ (.refl _))
    · split
      · exact .cons _ (.refl _)
      · exact .refl _

private theorem shorten_model {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) {a : Nat → Bool}
    (model : f.eval a = true) (r : Row) (old : r.eval a = true) :
    (shorten (disallowed f) r).eval a = true := by
  have keep (x y : Lit) (got : (disallowed f).contains (order x y) = true) :
      Clause.eval a [x,y] = true := by
    have no := (List.mem_filter.mp (List.contains_iff_mem.mp got)).2
    exact (BinaryHeadBundles.eval_order x y a).symm.trans
      (refuses_sound width (by simpa only [disallowed] using no) model)
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try exact old
  simp only [shorten]
  split
  · rename_i got
    exact keep _ _ got
  · split
    · rename_i got
      exact keep _ _ got
    · split
      · rename_i got
        exact keep _ _ got
      · exact old

theorem sweep_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (sweep f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have cut := (CNF.eval_eq_true_iff ..).mp model (shorten (disallowed f) r) (List.mem_map_of_mem hr)
    obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp cut
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(shorten_sublist _ r).subset used,hit⟩
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact shorten_model width model r ((CNF.eval_eq_true_iff ..).mp model r hr)

theorem sweep_width {f : Rows} {k : Nat} (width : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ sweep f,r.length ≤ k := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact (shorten_sublist _ s).length_le.trans (width s hs)

def solve (f : Rows) : Option Bool :=
  if narrow f then (BinaryHeadBundles.solve (sweep f)).orElse (fun _ => BinaryHeadBundles.solve f)
  else BinaryHeadBundles.solve f

theorem solve_exact {f : Rows} {b : Bool} (h : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases wide : narrow f = true
  · cases d : BinaryHeadBundles.solve (sweep f) with
    | none =>
      exact BinaryHeadBundles.solve_exact (by simpa only [solve,ite_eq_left wide,d,Option.orElse_none] using h)
    | some c =>
      have got : some c = some b := by simpa only [solve,ite_eq_left wide,d,Option.orElse_some] using h
      have width := (narrow_exact _).mp wide
      refine (BinaryHeadBundles.solve_exact (d.trans got)).trans ?_
      change ((∀ r ∈ sweep f,r.length ≤ 3) ∧ (sweep f).Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rw [and_iff_right (sweep_width width),and_iff_right width]
      simp only [CNF.Satisfiable,sweep_exact width]
  · exact BinaryHeadBundles.solve_exact (by simpa only [solve,ite_eq_right wide] using h)

theorem solve_retains {f : Rows} {b : Bool} (old : BinaryHeadBundles.solve f = some b) :
    solve f = some b := by
  by_cases wide : narrow f = true
  · cases h : BinaryHeadBundles.solve (sweep f) with
    | none => simpa only [solve,ite_eq_left wide,h,Option.orElse_none] using old
    | some c =>
      have now : solve f = some c := by simp only [solve,ite_eq_left wide,h,Option.orElse_some]
      have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (BinaryHeadBundles.solve_exact old).symm)
      exact same ▸ now
  · simpa only [solve,ite_eq_right wide] using old


#print axioms shorten_sublist
#print axioms sweep_exact
#print axioms sweep_width
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.BinaryJoinedDeniedStars
