import ResidualIncidencePhaseIdentificationDirectedReachabilityNative
import ResidualPairEraseSemanticHardnessNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)
open PairEraseSemantic (guarded guarded_at_zero guarded_sat_when_on)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (mentions_exact)
namespace Partition
export CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs
  (localRows sharedRows mentionsEither)
end Partition

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000

def frame (f : Rows) : Rows := (guarded f).relabel Nat.succ

/-- When the switch is off, force x = false and y = the exterior flag. -/
def incident : Rows := [[(3,true),(0,false),(2,true)],[(3,true),(0,false),(2,false)],
  [(3,true),(2,false),(1,true)],[(3,true),(2,true),(1,false)]]

def wrap (f : Rows) : Rows := incident ++ frame f

def pairUpdate (a : Nat → Bool) (x y : Bool) : Nat → Bool :=
  Function.update (Function.update a 1 y) 0 x

def Symmetric (f : Rows) (flip : Bool) : Prop :=
  ∀ a, f.eval a = true → ∃ x, f.eval (pairUpdate a x (signedValue x flip)) = true

private theorem frame_min {f : Rows} {r : Clause'} (hr : r ∈ frame f) {l : Literal Nat} (hl : l ∈ r) :
    3 ≤ l.1 := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨q,_,used⟩ := List.mem_flatMap.mp hc
  simp only [PairEraseSemantic.pack,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  · rcases hk with rfl | rfl | rfl <;>
      simp [PairEraseSemantic.lift,PairEraseSemantic.home,PairEraseSemantic.wire]
  · rcases hk with rfl | rfl | rfl <;>
      simp [PairEraseSemantic.lift,PairEraseSemantic.home,PairEraseSemantic.wire]

private theorem frame_name_min {f : Rows} {v : Nat} (inside : v ∈ (frame f).vars) : 3 ≤ v := by
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp inside
  exact frame_min hr used

theorem frame_update (f : Rows) (a : Nat → Bool) {v : Nat} (small : v < 3) (bit : Bool) :
    (frame f).eval (Function.update a v bit) = (frame f).eval a := by
  apply CNF.eval_congr
  intro w used
  have h := frame_name_min used
  exact Function.update_of_ne (show w ≠ v by omega) bit a

private theorem frame_untouched {f : Rows} {r : Clause'} (used : r ∈ frame f) :
    Partition.mentionsEither 0 1 r = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hit
  rcases Bool.or_eq_true_iff.mp hit with left | right
  · obtain ⟨s,lit⟩ := (mentions_exact ..).mp left
    have bound := frame_min used lit
    omega
  · obtain ⟨s,lit⟩ := (mentions_exact ..).mp right
    have bound := frame_min used lit
    omega

theorem fixed_incidence (f : Rows) : Partition.localRows (wrap f) 0 1 = incident := by
  have drop : (frame f).filter (Partition.mentionsEither 0 1) = [] :=
    List.filter_eq_nil_iff.mpr fun _ used => by simp [frame_untouched used]
  unfold Partition.localRows wrap
  rw [List.filter_append,drop]
  rfl

theorem fixed_exterior (f : Rows) : Partition.sharedRows (wrap f) 0 1 = frame f := by
  have keep : (frame f).filter (fun r => !Partition.mentionsEither 0 1 r) = frame f :=
    List.filter_eq_self.mpr fun _ used => by simp [frame_untouched used]
  unfold Partition.sharedRows wrap
  rw [List.filter_append,keep]
  rfl

theorem exact_shape {f : Rows} (well : f.IsExactThreeDistinct) : (wrap f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with head | tail
  · simp only [incident,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl | rfl | rfl | rfl <;> exact Clause.isExactThreeDistinct_iff.mpr
      ⟨_,_,_,rfl,by decide,by decide,by decide⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tail
    have ternary := PairEraseSemantic.raw_width well c (List.mem_append_right _ hc)
    obtain ⟨l,m,n,rfl,uv,uw,vw⟩ := Clause.isExactThreeDistinct_iff.mp ternary
    apply Clause.isExactThreeDistinct_iff.mpr
    exact ⟨(l.1+1,l.2),(m.1+1,m.2),(n.1+1,n.2),rfl,by simpa using uv,by simpa using uw,by simpa using vw⟩

theorem incident_exact (a : Nat → Bool) : incident.eval a = true ↔
    a 3 = true ∨ (a 0 = false ∧ a 1 = a 2) := by
  cases hx : a 0 <;> cases hy : a 1 <;> cases hs : a 2 <;> cases hg : a 3 <;>
    simp [incident,CNF.eval_cons,Clause.eval,Literal.eval,hx,hy,hs,hg]

theorem wrap_exact_eval (f : Rows) (a : Nat → Bool) :
    (wrap f).eval a = true ↔ (a 3 = true ∨ (a 0 = false ∧ a 1 = a 2)) ∧ (frame f).eval a = true := by
  rw [wrap,CNF.eval_append,Bool.and_eq_true_iff,incident_exact]

theorem known_model (f : Rows) : (wrap f).eval (fun v => v == 3) = true := by
  apply (wrap_exact_eval f _).mpr
  refine ⟨.inl rfl,?_⟩
  rw [frame,CNF.eval_relabel]
  have same : (fun v : Nat => (v == 3)) ∘ Nat.succ = fun v => v == 2 := by
    funext v
    simp [Function.comp_apply]
  rw [same]
  exact guarded_sat_when_on f

theorem active_iff {f : Rows} (well : f.IsExactThreeDistinct) :
    (∃ a : Nat → Bool,a 3 = false ∧ (frame f).eval a = true) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,hs,hf⟩
    have shifted : (guarded f).eval (a ∘ Nat.succ) = true := by simpa [frame,CNF.eval_relabel] using hf
    exact ⟨(a ∘ Nat.succ) ∘ PairEraseSemantic.home,
      (guarded_at_zero well _).mp ⟨_,hs,rfl,shifted⟩⟩
  · rintro ⟨a,mod⟩
    obtain ⟨b,off,_,out⟩ := (guarded_at_zero well a).mpr mod
    let shifted : Nat → Bool := fun v => b (v-1)
    have cancel : shifted ∘ Nat.succ = b := by funext n; simp [shifted,Function.comp_apply]
    exact ⟨shifted,off,by simpa [frame,CNF.eval_relabel,cancel] using out⟩

private theorem active_model {f : Rows} (well : f.IsExactThreeDistinct) (yes : f.Satisfiable) (flag : Bool) :
    ∃ a : Nat → Bool, (wrap f).eval a = true ∧ a 0 = false ∧ a 1 = flag ∧ a 2 = flag ∧ a 3 = false := by
  obtain ⟨b,off,model⟩ := (active_iff well).mpr yes
  let a := Function.update (pairUpdate b false flag) 2 flag
  have view : a 0 = false ∧ a 1 = flag ∧ a 2 = flag ∧ a 3 = false := by
    simpa [a,pairUpdate,Function.update_apply] using off
  refine ⟨a,(wrap_exact_eval f _).mpr ⟨.inr ⟨view.1,view.2.1.trans view.2.2.1.symm⟩,?_⟩,view⟩
  simpa only [a,pairUpdate,frame_update f _ (by decide : 2 < 3),frame_update f _ (by decide : 0 < 3),
    frame_update f _ (by decide : 1 < 3)] using model

private theorem inactive {f : Rows} (well : f.IsExactThreeDistinct) (dead : ¬ f.Satisfiable)
    {a : Nat → Bool} (model : (wrap f).eval a = true) : a 3 = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  exact dead ((active_iff well).mp ⟨a,off,((wrap_exact_eval f a).mp model).2⟩)

theorem both_overwrites_exact {f : Rows} (well : f.IsExactThreeDistinct) (flip : Bool) :
    (Safe (wrap f) (0,1,flip) ↔ ¬ f.Satisfiable) ∧
      (Safe (wrap f) (1,0,flip) ↔ ¬ f.Satisfiable) := by
  constructor
  · constructor
    · intro good yes
      obtain ⟨a,model,left,right,flag,off⟩ := active_model well yes (!flip)
      have broken := (wrap_exact_eval f _).mp (good a model)
      simp [move,left,flag,off,signedValue] at broken
    · intro dead a old
      have on := inactive well dead old
      exact (wrap_exact_eval f _).mpr ⟨.inl (by simpa [move,Function.update_apply] using on),
        by simpa [move,frame_update f _ (by decide : 1 < 3)] using ((wrap_exact_eval f a).mp old).2⟩
  · constructor
    · intro good yes
      obtain ⟨a,model,left,right,flag,off⟩ := active_model well yes (!flip)
      have broken := (wrap_exact_eval f _).mp (good a model)
      simp [move,right,off,signedValue] at broken
    · intro dead a old
      have on := inactive well dead old
      exact (wrap_exact_eval f _).mpr ⟨.inl (by simpa [move,Function.update_apply] using on),
        by simpa [move,frame_update f _ (by decide : 0 < 3)] using ((wrap_exact_eval f a).mp old).2⟩

theorem both_diagonals_exact {f : Rows} (well : f.IsExactThreeDistinct) (flip : Bool) :
    Symmetric (wrap f) flip ↔ ¬ f.Satisfiable := by
  constructor
  · intro good yes
    obtain ⟨a,model,left,right,flag,off⟩ := active_model well yes (!flip)
    obtain ⟨x,moved⟩ := good a model
    have broken := (wrap_exact_eval f _).mp moved
    cases x <;> cases flip <;>
      simp [pairUpdate,flag,off,signedValue] at broken
  · intro dead a old
    have on := inactive well dead old
    refine ⟨false,(wrap_exact_eval f _).mpr ⟨.inl (by simpa [pairUpdate,Function.update_apply] using on),?_⟩⟩
    simpa [pairUpdate,frame_update f _ (by decide : 0 < 3),frame_update f _ (by decide : 1 < 3)] using
      ((wrap_exact_eval f a).mp old).2

theorem identify_eval_update (f : Rows) (a : Nat → Bool) (x flip : Bool) :
    (identify f 0 1 flip).eval (Function.update a 0 x) =
      f.eval (pairUpdate a x (signedValue x flip)) := by
  rw [identify,SignedPropagationSubstitution.rewrite_eval]
  congr 1
  funext v
  by_cases a0 : v = 0
  · subst v
    simp [SignedPropagationSubstitution.restore,substitution,pairUpdate,signedValue]
  · by_cases a1 : v = 1
    · subst v
      simp [SignedPropagationSubstitution.restore,substitution,pairUpdate]
    · simp [SignedPropagationSubstitution.restore,substitution,pairUpdate,signedValue,
        Function.update_of_ne,a0,a1]

theorem symmetric_means_exact_projection (f : Rows) (flip : Bool) : Symmetric f flip ↔
    ∀ a : Nat → Bool, (∃ x, (identify f 0 1 flip).eval (Function.update a 0 x) = true) ↔
      ∃ x y, f.eval (pairUpdate a x y) = true := by
  have overwrite (a : Nat → Bool) (x y p q : Bool) : pairUpdate (pairUpdate a x y) p q = pairUpdate a p q := by
    funext v
    by_cases x0 : v = 0
    · simp [pairUpdate,x0]
    · by_cases x1 : v = 1 <;> simp [pairUpdate,Function.update_of_ne,x0,x1]
  constructor
  · intro good a
    constructor
    · rintro ⟨x,h⟩
      exact ⟨x,_,(identify_eval_update f a x flip).symm.trans h⟩
    · rintro ⟨x,y,model⟩
      obtain ⟨p,ok⟩ := good _ model
      rw [overwrite] at ok
      exact ⟨p,(identify_eval_update f a p flip).trans ok⟩
  · intro exact_ a old
    have start : f.eval (pairUpdate a (a 0) (a 1)) = true := by simpa [pairUpdate,Function.update_eq_self] using old
    obtain ⟨x,h⟩ := (exact_ a).mpr ⟨a 0,a 1,start⟩
    exact ⟨x,(identify_eval_update f a x flip).symm.trans h⟩

#print axioms fixed_incidence
#print axioms fixed_exterior
#print axioms exact_shape
#print axioms known_model
#print axioms active_iff
#print axioms both_overwrites_exact
#print axioms both_diagonals_exact
#print axioms symmetric_means_exact_projection

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Hardness
