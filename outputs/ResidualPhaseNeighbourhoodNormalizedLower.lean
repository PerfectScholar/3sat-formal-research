import ResidualPhaseNeighbourhoodNormalize
import ResidualTrailRestriction

/-! A family of independent binary clauses whose distinct left codes survive regrouping. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower

open Cslib.Logic.PL

def gadget (i : Nat) : CNF Nat :=
  [[(3*i,false),(3*i+1,true)],[(3*i,true),(3*i+2,true)]]

def formula : Nat → CNF Nat
  | 0 => []
  | i+1 => gadget i ++ formula i

def pivots : Nat → List Nat
  | 0 => []
  | i+1 => 3*i :: pivots i

private def unit (i : Nat) (b : Bool) : CNF Nat :=
  [[(if b then 3*i+1 else 3*i+2,true)]]

private theorem gadget_restrict (i : Nat) (b : Bool) :
    (gadget i).restrict (3*i) b = unit i b := by
  cases b <;> simp [gadget,unit,CNF.restrict]

private theorem vars_below {k v : Nat} (hv : v ∈ (formula k).vars) : v < 3*k := by
  induction k with
  | zero => simp [formula,CNF.vars] at hv
  | succ k ih =>
    obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
    rcases List.mem_append.mp hc with inside | rest
    · simp only [gadget,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb <;> omega
    · have small := ih (CNF.mem_vars.mpr ⟨c,rest,b,hb⟩)
      omega

private def Clear (ps : List (CNF Nat)) : Prop :=
  ∀ f ∈ ps, ∀ i : Nat, 3*i ∉ f.vars

private def extend (i : Nat) (ps : List (CNF Nat)) : List (CNF Nat) :=
  ps.flatMap fun f => [f ++ unit i false, f ++ unit i true]

private theorem extend_clear {ps : List (CNF Nat)} (h : Clear ps) (i : Nat) : Clear (extend i ps) := by
  intro g hg j found
  obtain ⟨f,hf,shape⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with rfl | rfl <;>
    obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp found <;>
    rcases List.mem_append.mp hc with before | after
  all_goals first
  | exact h f hf j (CNF.mem_vars.mpr ⟨c,before,b,hb⟩)
  | simp [unit] at after
    subst c
    simp [Prod.mk.injEq] at hb
    omega

private theorem extend_nodup {ps : List (CNF Nat)} (h : ps.Nodup) (i : Nat) : (extend i ps).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun f _ => ?_, h.imp ?_⟩
  · simp [unit]
  · intro f g different t ht ht'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht ht'
    rcases ht with eq | eq <;> rcases ht' with eq' | eq' <;>
      exact different (List.append_inj_left' (eq.symm.trans eq') rfl)

private theorem length_extend (i : Nat) (ps : List (CNF Nat)) : (extend i ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons f ps ih => simp [extend] at ih ⊢; omega

private theorem extend_nonempty (i : Nat) {ps : List (CNF Nat)} (nonempty : ps ≠ []) :
    extend i ps ≠ [] := by
  intro eq
  have zero := congrArg List.length eq
  simp only [List.length_nil,length_extend] at zero
  exact nonempty (List.length_eq_zero_iff.mp (by omega))

private def family (k : Nat) (ps : List (CNF Nat)) : Split :=
  (([],[]),[(ps.map fun f => f ++ formula k,[[]])])

private theorem restrict_family (k : Nat) {ps : List (CNF Nat)} (valid : Clear ps) :
    restrictPool (3*k) [] (ps.map fun f => f ++ formula (k+1)) =
      (extend k ps).map (· ++ formula k) := by
  have tailFree : 3*k ∉ (formula k).vars := fun h => Nat.lt_irrefl _ (vars_below h)
  have one (f : CNF Nat) (hf : f ∈ ps) (b : Bool) :
      (f ++ formula (k+1)).restrict (3*k) b = (f ++ unit k b) ++ formula k := by
    rw [formula,TrailRestriction.restrict_append,TrailRestriction.restrict_append,
      CNF.restrict_eq_self_of_notMem_vars (valid f hf k),gadget_restrict,
      CNF.restrict_eq_self_of_notMem_vars tailFree,List.append_assoc]
  simp only [restrictPool,extend,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro f hf
  simp only [List.nil_append,one f hf,List.map_cons,List.map_nil]

private theorem family_step (k : Nat) {ps : List (CNF Nat)} (valid : Clear ps) (unique : ps.Nodup)
    (has : ps ≠ []) : projectNormalized (family (k+1) ps,3*k) = family k (extend k ps) := by
  apply Prod.ext
  · rfl
  · unfold projectNormalized
    rw [normalize_groups]
    change regroup [(restrictPool (3*k) [] (ps.map fun f => f ++ formula (k+1)),[[]])] = _
    rw [restrict_family k valid]
    have nonempty : ((extend k ps).map (· ++ formula k)) ≠ [] := by
      have positive : 0 < ps.length := List.length_pos_iff.mpr has
      intro eq
      have zero := congrArg List.length eq
      simp only [List.length_map,List.length_nil,length_extend] at zero
      omega
    have nodup := (extend_nodup unique k).map
      (f := (· ++ formula k)) (fun _ _ eq => List.append_cancel_right eq)
    rw [regroup_single _ _ nonempty (by simp),List.dedup_eq_self.mpr nodup]
    rfl

private theorem count_general (k : Nat) (ps : List (CNF Nat)) (valid : Clear ps) (unique : ps.Nodup)
    (has : ps ≠ []) : leftCount (runNormalized (family k ps) (pivots k)) = 2^k * ps.length := by
  induction k generalizing ps with
  | zero => simp [pivots,runNormalized,family,leftCount]
  | succ k ih =>
    rw [pivots,runNormalized,List.foldl_cons,family_step k valid unique has,← runNormalized,
      ih _ (extend_clear valid k) (extend_nodup unique k) (extend_nonempty k has),
      length_extend,Nat.pow_succ,Nat.mul_assoc]

def input (k : Nat) : Split := family k [[]]

theorem ready (k v : Nat) : RightFree (input k) v := by
  simp [input,family,RightFree,CNF.vars]

theorem input_clause_count (k : Nat) : (formula k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [formula,gadget,ih]; omega

theorem normalized_exponential (k : Nat) :
    leftCount (runNormalized (input k) (pivots k)) = 2^k := by
  have clear : Clear [[]] := by simp [Clear,CNF.vars]
  simpa [input] using count_general k [[]] clear (by simp) (by simp)

private def resolvent (i : Nat) : Clause Nat := [(3*i+1,true),(3*i+2,true)]

def compact : Nat → CNF Nat
  | 0 => []
  | i+1 => resolvent i :: compact i

theorem compact_clause_count (k : Nat) : (compact k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [compact,ih]

private theorem eval_extend (i : Nat) (ps : List (CNF Nat)) (a : Nat → Bool) :
    (extend i ps).any (·.eval a) = (ps.any (·.eval a) && (resolvent i).eval a) := by
  induction ps with
  | nil => rfl
  | cons f ps ih =>
    change ((f ++ unit i false).eval a || ((f ++ unit i true).eval a || (extend i ps).any (·.eval a))) = _
    rw [ih]
    simp only [CNF.eval_append,unit,resolvent,CNF.eval_cons,
      Clause.eval_cons,CNF.eval_nil,Clause.eval_nil,Literal.eval,List.any_cons]
    cases hx : a (3*i+1) <;> cases hy : a (3*i+2) <;> cases f.eval a <;> simp [hx,hy]

private theorem eval_general (k : Nat) (ps : List (CNF Nat)) (valid : Clear ps) (unique : ps.Nodup)
    (has : ps ≠ []) (a : Nat → Bool) :
    eval (runNormalized (family k ps) (pivots k)) a = (ps.any (·.eval a) && (compact k).eval a) := by
  induction k generalizing ps with
  | zero => simp [runNormalized,pivots,family,eval,evalGroup,formula,compact]
  | succ k ih =>
    rw [pivots,runNormalized,List.foldl_cons,family_step k valid unique has,← runNormalized,
      ih _ (extend_clear valid k) (extend_nodup unique k) (extend_nonempty k has),eval_extend,
      compact,CNF.eval_cons,Bool.and_assoc]

theorem compact_exact (k : Nat) (a : Nat → Bool) :
    eval (runNormalized (input k) (pivots k)) a = (compact k).eval a := by
  have clear : Clear [[]] := by simp [Clear,CNF.vars]
  simpa [input] using eval_general k [[]] clear (by simp) (by simp) a

end CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower.normalized_exponential
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.NormalizedLower.compact_exact
