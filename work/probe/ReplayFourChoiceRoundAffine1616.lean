import ResidualFourChoiceFeedbackRoundAffineNative
import ReplayFourChoiceAffineCache1615

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.Tests

open Cslib.Logic.PL Cslib.Complexity AffineSharedElimination
open AffineCache.Tests (gateRows isolated isolatedKey clash shadow_loses_ternary clash_has_no_joint_model)
open PhaseJoin.AffineClauseLearning (pin)

set_option maxHeartbeats 325000
set_option maxRecDepth 15000

private theorem mem_scopedHull {ns : List Nat} {g : CNF Nat} (thin : Thin g) {e : AffineEquation Nat}
    (small : e.vars.length ≤ 2) (within : e.vars ⊆ g.vars) (registered : e.vars ⊆ ns)
    (follows : ∀ a, g.eval a = true → e.Holds a) : e ∈ scopedHull ns g :=
  List.mem_filter.mpr ⟨(AffineFrameConsequences.hull_iff thin e).mpr ⟨small,within,follows⟩,
    List.all_eq_true.mpr fun _ used => List.contains_iff_mem.mpr (registered used)⟩

theorem learns_clash_units : Update.accepts (stage (basis isolated) clash) [] = false := by
  apply Bool.eq_false_of_not_eq_true
  intro possible
  obtain ⟨a,affine,updated⟩ := (stage_empty_exact isolated clash).mp possible
  have short : Thin ((basis isolated).1 ++ clash) := by
    intro c used
    rcases List.mem_append.mp used with old | new
    · exact LocalBinary.start_binary isolated c old
    · simp [clash] at new
      rcases new with rfl | rfl | rfl <;> decide
  have inBank : ∀ v : Fin 3, [(v.val,true)] ∈ clash := by decide +kernel
  have inRaw : ∀ v : Fin 3, v.val ∈ isolated.distinctVars := by decide +kernel
  have bit (v : Fin 3) : a v.val = true := by
    let l : Literal Nat := (v.val,true)
    have row : [l] ∈ (basis isolated).1 ++ clash := List.mem_append_right _ (inBank v)
    have name : v.val ∈ (basis isolated).2.1 := by
      apply XORSAT.mem_labels.mpr
      exact ⟨AffineCache.zeroLabel v.val,List.mem_append_right _ (List.mem_map_of_mem (inRaw v)),
        by simp [AffineCache.zeroLabel]⟩
    have belongs : pin l ∈ scopedHull (basis isolated).2.1 ((basis isolated).1 ++ clash) := by
      apply mem_scopedHull short (by simp [pin])
      · simpa [pin,l] using
          (CNF.mem_vars.mpr ⟨[l],row,true,List.mem_cons_self⟩ :
            v.val ∈ ((basis isolated).1 ++ clash).vars)
      · simpa [pin,l] using name
      · intro b model
        apply (PhaseJoin.AffineClauseLearning.pin_exact l b).mpr
        simpa [Clause.eval_cons] using (CNF.eval_eq_true_iff ..).mp model [l] row
    exact (PhaseJoin.AffineClauseLearning.pin_exact l a).mp (updated _ belongs)
  apply clash_has_no_joint_model
  have b0 := bit ⟨0,by decide⟩
  have b1 := bit ⟨1,by decide⟩
  have b2 := bit ⟨2,by decide⟩
  change a 0 = true at b0
  change a 1 = true at b1
  change a 2 = true at b2
  exact ⟨a,affine,by simp [clash,CNF.eval_cons,Clause.eval_cons,b0,b1,b2]⟩

def link (x y : Nat) : CNF Nat :=
  [[(x,false),(y,true)],[(x,true),(y,false)]]

private theorem link_exact (x y : Nat) (a : Nat → Bool) : (link x y).eval a = true ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;> simp [link,CNF.eval_cons,Clause.eval_cons,hx,hy]

def aliases : CNF Nat := link 0 1 ++ link 3 4

def variant (flip : Bool) : CNF Nat :=
  gateRows (0,1,2,false) ++ gateRows (3,4,2,flip) ++ aliases

theorem equal_scopes : (variant false).map (List.map Prod.fst) = (variant true).map (List.map Prod.fst) := by
  decide +kernel

theorem no_forced_unit (v : Nat) (bit : Bool) :
    ∃ a, aliases.eval a = true ∧ a v = bit := by
  exact ⟨fun _ => bit,by cases bit <;> decide +kernel,rfl⟩

theorem affine_alone_live (flip : Bool) : XORSAT.Satisfiable (AffineCache.core (variant flip)) := by
  let a : Nat → Bool := fun v => flip && (v == 3)
  have all : (AffineCache.core (variant flip)).all (fun e => (e.vars.map a).sum == e.rhs) = true := by
    cases flip <;> decide +kernel
  exact ⟨a,fun e used => beq_iff_eq.mp (List.all_eq_true.mp all e used)⟩

private theorem alias_only (flip : Bool) : (basis (variant flip)).1 = aliases := by
  cases flip <;> decide +kernel

private theorem picked_aliases :
    (⟨[0,1],false⟩ : AffineEquation Nat) ∈ scopedHull (basis (variant true)).2.1 ((basis (variant true)).1 ++ []) ∧
    (⟨[3,4],false⟩ : AffineEquation Nat) ∈ scopedHull (basis (variant true)).2.1 ((basis (variant true)).1 ++ []) := by
  rw [alias_only,List.append_nil]
  have short : Thin aliases := by
    rw [← alias_only true]
    exact LocalBinary.start_binary _
  have doAlias (x y : Nat) (scope : [x,y] ⊆ aliases.vars)
      (seen : [x,y] ⊆ (basis (variant true)).2.1) (rows : link x y ⊆ aliases) :
      (⟨[x,y],false⟩ : AffineEquation Nat) ∈ scopedHull (basis (variant true)).2.1 aliases := by
    apply mem_scopedHull short (by simp) scope seen
    intro a on
    have linked : (link x y).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp on c (rows hc)
    change a x + (a y + 0) = false
    rw [(link_exact x y a).mp linked,add_zero,BooleanRing.add_self]
    rfl
  refine ⟨doAlias 0 1 ?_ ?_ (fun _ h => List.mem_append_left _ h),
    doAlias 3 4 ?_ ?_ (fun _ h => List.mem_append_right _ h)⟩
  all_goals
    intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> decide +kernel

theorem alias_pair_excludes : Update.accepts (stage (basis (variant true)) []) [] = false := by
  apply Bool.eq_false_of_not_eq_true
  intro live
  obtain ⟨a,old,new⟩ := (stage_empty_exact (variant true) []).mp live
  have parityLeft := old ⟨[0,1,2],false⟩ (by decide +kernel)
  have parityRight := old ⟨[3,4,2],true⟩ (by decide +kernel)
  have aliasLeft := new _ picked_aliases.1
  have aliasRight := new _ picked_aliases.2
  change a 0 + (a 1 + (a 2 + 0)) = false at parityLeft
  change a 3 + (a 4 + (a 2 + 0)) = true at parityRight
  change a 0 + (a 1 + 0) = false at aliasLeft
  change a 3 + (a 4 + 0) = false at aliasRight
  simp only [add_zero] at aliasLeft aliasRight
  rw [add_zero,← add_assoc,aliasLeft,show (false : Bool) = 0 from rfl,zero_add] at parityLeft
  rw [add_zero,← add_assoc,aliasRight,show (false : Bool) = 0 from rfl,zero_add] at parityRight
  exact Bool.false_ne_true (parityLeft.symm.trans parityRight)

theorem consistent_partner : (variant false).Satisfiable ∧
    Update.accepts (stage (basis (variant false)) []) [] = true := by
  have model : (variant false).eval (fun _ => false) = true := by decide +kernel
  exact ⟨⟨_,model⟩,stage_empty_sound (by simp [Thin]) model rfl⟩

theorem early_unsat : solve (variant true) = some false := by
  have valid : widthCheck (variant true) = true := by decide +kernel
  simp [solve,refutes,valid,alias_pair_excludes]

#eval do
  let replay := (Update.accepts (stage (basis isolated) clash) [],
    Update.accepts (stage (basis (variant false)) []) [],
    solve (variant true))
  IO.println s!"unit conflict, equalities compatible, early UNSAT: {repr replay}"
  if replay != (false,true,some false) then throw (IO.userError "Unexpected affine update readings.")

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.Tests
