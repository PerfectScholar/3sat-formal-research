import ResidualColourNeighbourhoodBoundaryNAEAffineGuideConditionedComponentsSearch
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankLower

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents.Switches

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (BoardSat)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components (atSeed discover_mem seed_catalogued seed_hit)
open RankSearch (System phase phase_exact phase_cancel append_holds)

set_option maxRecDepth 23500
set_option maxHeartbeats 12500000

def left (i : Nat) (sign : Bool) : Nat := 4*i + (if sign then 3 else 1)
def right (i : Nat) (sign : Bool) : Nat := 4*i + (if sign then 4 else 2)

def arm (i : Nat) (sign : Bool) : Row := [(0,sign),(left i sign,true),(right i sign,true)]
def family (n : Nat) : Formula := (List.range n).flatMap (fun i => [arm i false,arm i true])

private theorem arm_mem {i n : Nat} (hi : i < n) (sign : Bool) : arm i sign ∈ family n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases sign <;> simp⟩

private theorem arm_cases {n : Nat} {r : Row} (used : r ∈ family n) :
    ∃ i < n,∃ b,r = arm i b := by
  obtain ⟨i,hi,atI⟩ := List.mem_flatMap.mp used
  rcases (show r = arm i false ∨ r = arm i true from by simpa using atI) with rfl | rfl
  · exact ⟨i,List.mem_range.mp hi,false,rfl⟩
  · exact ⟨i,List.mem_range.mp hi,true,rfl⟩

def realize (root : Bool) (bits : Nat → Bool) (v : Nat) : Bool :=
  if v = 0 then root
  else if v % 2 = 1 then bits ((v-1)/4)
  else bits ((v-1)/4) + (if ((v-1)/2)%2 = 1 then root else !root)

private theorem realize_root (root : Bool) (bits : Nat → Bool) : realize root bits 0 = root := rfl

private theorem realize_left (root : Bool) (bits : Nat → Bool) (i : Nat) (sign : Bool) :
    realize root bits (left i sign) = bits i := by
  cases sign <;> simp only [left,Bool.false_eq_true,ite_false,ite_true] <;>
    unfold realize <;> rw [ite_eq_right (by omega),ite_eq_left (by omega)] <;>
    congr 1 <;> omega

private theorem realize_right (root : Bool) (bits : Nat → Bool) (i : Nat) (sign : Bool) :
    realize root bits (right i sign) = bits i + (root == sign) := by
  cases sign <;> simp only [right,Bool.false_eq_true,ite_false,ite_true] <;>
    unfold realize <;> rw [ite_eq_right (by omega),ite_eq_right (by omega),show (4*i + _ - 1)/4 = i by omega]
  · rw [ite_eq_right (by omega)]
    cases root <;> rfl
  · rw [ite_eq_left (by omega)]
    cases root <;> rfl

private theorem chart_realize (n : Nat) (root : Bool) (bits : Nat → Bool) :
    (chart (family n)).Holds (realize root bits) := by
  intro e used
  obtain ⟨r,raw,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,_,sign,rfl⟩ := arm_cases raw
  unfold arm
  rw [ternary_chart]
  simp only [Literal.eval,realize_left,realize_right,realize_root]
  cases root <;> cases sign <;> cases bits i <;> decide

theorem family_short (n : Nat) : ∀ r ∈ family n,r.length ≤ 3 := by
  intro r used
  obtain ⟨i,_,b,rfl⟩ := arm_cases used
  simp [arm]

private theorem family_charted (n : Nat) : RankSearch.Charted (Propagation.init (family n)) :=
  fun _ h => h

private theorem good (n : Nat) (root : Bool) (r : Row) (used : r ∈ family n) :
    Mix (realize root (fun _ => true)) r := by
  obtain ⟨i,_,sign,rfl⟩ := arm_cases used
  unfold arm
  rw [AffineSubsumption.mix_triple]
  simp only [AffineSubsumption.difference,Literal.eval,realize_left,realize_right,realize_root]
  cases root <;> cases sign <;> decide

private theorem active_left {n i : Nat} (hi : i < n) {a : Nat → Bool}
    (holds : (chart (family n)).Holds a) (mixes : (family n).evalNAE a = true) :
    a (left i (!a 0)) = true := by
  have raw := arm_mem hi (!a 0)
  have even := (ternary_chart a _ _ _).mp (holds _ (List.mem_map_of_mem raw))
  have mixed := (AffineSubsumption.mix_triple ..).mp ((models_iff ..).mp mixes _ raw)
  simp only [AffineSubsumption.difference,Literal.eval] at even mixed
  cases h : a 0 <;> simp only [h,Bool.not_false,Bool.not_true] at even mixed ⊢
  · cases l : a (left i true) <;> cases r : a (right i true) <;> simp_all [Bool.add_eq_xor]
  · cases l : a (left i false) <;> cases r : a (right i false) <;> simp_all [Bool.add_eq_xor]

/-- In either value of the common variable, each site retains one independent
    choice that an affine cover must exclude. -/
theorem large_cover {n : Nat} {es : System} (covers : Covers (es ++ chart (family n)) (family n)) :
    n ≤ es.length := by
  classical
  obtain ⟨⟨a,hA⟩,solves⟩ := covers
  obtain ⟨extra,base⟩ := (append_holds ..).mp hA
  let root := a 0
  let lift (w : Fin n → Bool) := realize root (fun i => if h : i < n then w ⟨i,h⟩ else false)
  have read (w : Fin n → Bool) (i : Fin n) (sign : Bool) : lift w (left i sign) = w i := by
    unfold lift
    rw [realize_left,dite_eq_left i.isLt]
  let signature (w : Fin n → Bool) (j : Fin es.length) := phase (es[j.val]'j.isLt) (lift w)
  have injective : Function.Injective signature := by
    intro u v same
    funext i
    let z := a + lift u + lift v
    have baseZ : (chart (family n)).Holds z :=
      (isPolymorphism_parity_iff.mp (chart (family n)).isPolymorphism_parity)
        _ base _ (chart_realize n _ _) _ (chart_realize n _ _)
    have extraZ : es.Holds z := by
      intro e used
      obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp used
      have eq : phase e (lift u) = phase e (lift v) := by
        have matched := congrFun same (⟨j,hj⟩ : Fin es.length)
        change phase (es[j]'hj) (lift u) = phase (es[j]'hj) (lift v) at matched
        simpa only [atJ] using matched
      exact (phase_exact ..).mp ((phase_cancel (a := a) eq).trans ((phase_exact ..).mpr (extra e used)))
    have aGood := active_left i.isLt base (solves a hA)
    have zGood := active_left i.isLt baseZ (solves z ((append_holds ..).mpr ⟨extraZ,baseZ⟩))
    have sameRoot : z 0 = a 0 := by
      change a 0 + lift u 0 + lift v 0 = a 0
      change a 0 + root + root = a 0
      dsimp [root]
      cases a 0 <;> decide
    rw [sameRoot] at zGood
    change a (left i (!a 0)) + lift u (left i (!a 0)) + lift v (left i (!a 0)) = true at zGood
    rw [aGood,read,read] at zGood
    cases hu : u i <;> cases hv : v i <;> simp_all [Bool.add_eq_xor]
  have cardinal := Fintype.card_le_of_injective signature injective
  have count : 2^n ≤ 2^es.length := by simpa [Fintype.card_fun] using cardinal
  by_contra! smaller
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) smaller)) count

theorem global_rank_refuses {n k : Nat} (smaller : k < n) :
    RankSearch.check k (Propagation.init (family n)) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro pass
  obtain ⟨es,limit,cover⟩ := RankSearch.check_sound k _ pass
  exact (Nat.not_le_of_lt smaller) ((large_cover cover).trans limit)

theorem section_empty (n : Nat) (root : Bool) :
    (condition (Propagation.init (family n)) (0,root)).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨raw,off⟩ := TwoTerminal.mem_outside.mp used
  obtain ⟨i,_,sign,rfl⟩ := arm_cases raw
  exact off (0,sign) (by simp [arm]) List.mem_cons_self

theorem family_common (n : Nat) : ∀ r ∈ family n,∃ l ∈ r,l.1 = 0 := by
  intro r used
  obtain ⟨i,_,sign,rfl⟩ := arm_cases used
  exact ⟨(0,sign),List.mem_cons_self,rfl⟩

theorem family_chart_sat (n : Nat) (root : Bool) : BoardSat (Propagation.init (family n)) :=
  ⟨realize root (fun _ => true),chart_realize n _ _,(models_iff ..).mpr (good n root)⟩

private theorem section_model (n : Nat) (root : Bool) :
    BoardSat (condition (Propagation.init (family n)) (0,root)) := by
  let a := realize root (fun _ => true)
  exact ⟨a,(condition_exact (family_charted n) (family_short n) _ a).mpr
    ⟨realize_root ..,chart_realize n _ _,(models_iff ..).mpr (good n root)⟩⟩

theorem one_split_zero_guides {n : Nat} (positive : 0 < n) :
    assess 0 1 (Propagation.init (family n)) = some true := by
  have root : 0 ∈ (family n).distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨arm 0 true,arm_mem positive true,true,by simp [arm]⟩)
  have tiny (b : Bool) : bounded 0 (condition (Propagation.init (family n)) (0,b)) = true := by
    apply bounded_exact.mpr
    intro _ _
    simp [section_empty,TwoTerminal.localRows,ResidualProduct.ternaryCount]
  obtain ⟨answer,verdict⟩ := assess_total (BoundedSections.split root
    (.small (tiny false)) (.small (tiny true)))
  have sat := (split_sat (family_charted n) (family_short n) 0).mpr (.inl (section_model n false))
  have yes := (assess_exact (family_charted n) (family_short n) verdict).mpr sat
  simpa [yes] using verdict

theorem a_component_contains_all_rows {n : Nat} (positive : 0 < n) :
    ∃ h ∈ ReducedComponents.components (Propagation.init (family n)),
      TwoTerminal.localRows (family n) h = family n := by
  let f := FourBoundary.Affine.Joint.carrier (ReducedComponents.board (Propagation.init (family n)))
  let q := ResidualProduct.query f
  have used : 0 ∈ f.vars := FourBoundary.Affine.Joint.carrier_vars.mpr (.inl
    (CNF.mem_vars.mpr ⟨arm 0 true,arm_mem positive true,true,by simp [arm]⟩))
  have active : 0 ∈ Blocks.active q := by simp [q,ResidualProduct.query,Blocks.active,CNF.mem_distinctVars,used]
  refine ⟨atSeed q 0,discover_mem.mpr (seed_catalogued active),List.filter_eq_self.mpr ?_⟩
  intro r listed
  obtain ⟨i,_,b,rfl⟩ := arm_cases listed
  exact (TwoTerminal.touches_iff ..).mpr ⟨(0,b),by simp [arm],seed_hit active⟩

theorem family_ternary_count (n : Nat) : ResidualProduct.ternaryCount (family n) = 2*n := by
  unfold ResidualProduct.ternaryCount
  rw [List.filter_eq_self.mpr ?_]
  · simp [family,List.length_flatMap,Nat.mul_comm]
  · intro r used
    obtain ⟨i,_,b,rfl⟩ := arm_cases used
    rfl

theorem unconditioned_width_fails {n k : Nat} (small : k < 2*n) :
    bounded k (Propagation.init (family n)) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨h,listed,all⟩ := a_component_contains_all_rows (show 0 < n by omega)
  have fits : ResidualProduct.ternaryCount (TwoTerminal.localRows (family n) h) ≤ k :=
    bounded_exact.mp yes h listed
  rw [all,family_ternary_count] at fits
  omega

#print axioms large_cover
#print axioms global_rank_refuses
#print axioms section_empty
#print axioms one_split_zero_guides
#print axioms a_component_contains_all_rows
#print axioms unconditioned_width_fails

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents.Switches
