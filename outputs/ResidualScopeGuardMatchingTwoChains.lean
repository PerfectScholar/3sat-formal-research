import ResidualScopeGuardMatchingQuotientOriginal

/-! Two opposite selections replace the search for a single covering chain. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingTwoChains

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorChain (phase cuts Fits links phase_names)
open GuardAnchorSelector (fromFormula selected)
open GuardMatchingQuotient (Aliases aliases expand forbidden modelBit)

abbrev Pool := (CNF Nat × List Nat) × Aliases
abbrev Sides := Clause Nat × Clause Nat
abbrev Trial := CNF Nat × Sides

def pools (f : CNF Nat) : Pool :=
  ((GuardFactor.frame f,f.distinctVars),aliases (forbidden (fromFormula f).2))

def side (b : Bool) (p : Pool) : Clause Nat :=
  GuardAnchorOrder.order (p.1.1,
    GuardAnchorPolarity.orient (p.1.1,selected p.1.2 (expand p.2 (fun _ => b))))

def sides (p : Pool) : Sides := (side false p,side true p)

def test (p : Trial) (i j : Nat) : Bool :=
  p.1.eval (modelBit (phase p.2.1 i ++ phase p.2.2 j))

def scan (p : Trial) : Bool := (cuts p.2.1).any fun i => (cuts p.2.2).any (test p i)

def check (p : Trial) : Bool :=
  let b := GuardFactor.frame p.1
  JointPivot.implies (b,links p.2.1) && JointPivot.implies (b,links p.2.2)

def finish (p : Trial) : Option Bool := if check p then some (scan p) else none

def solve (f : CNF Nat) : Option Bool := finish (f,sides (pools f))

private theorem frame_width (f : CNF Nat) : ∀ r ∈ GuardFactor.frame f, r.length ≤ 2 :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

theorem side_names (b : Bool) (p : Pool) :
    ((side b p).map Prod.fst).Perm (selected p.1.2 (expand p.2 (fun _ => b))) := by
  unfold side
  exact ((GuardAnchorOrder.order_perm _).map _).trans (List.Perm.of_eq (GuardAnchorPolarity.signed_names ..))

theorem sides_cover (p : Pool) {v : Nat} (used : v ∈ p.1.2) :
    v ∈ (sides p).1.map Prod.fst ∨ v ∈ (sides p).2.map Prod.fst := by
  change v ∈ (side false p).map Prod.fst ∨ v ∈ (side true p).map Prod.fst
  rw [(side_names false p).mem_iff,(side_names true p).mem_iff]
  have one : expand p.2 (fun _ => false) v = true ∨ expand p.2 (fun _ => true) v = true := by
    cases found : GuardMatchingQuotient.lookup p.2 v with
    | none => simp [expand,found]
    | some l => cases sign : l.2 <;> simp [expand,found,Literal.eval,sign]
  exact one.imp (fun h => List.mem_filter.mpr ⟨used,h⟩) (fun h => List.mem_filter.mpr ⟨used,h⟩)

theorem check_exact (p : Trial) : check p = true ↔
    ∀ a, (GuardFactor.frame p.1).eval a = true →
      (links p.2.1).eval a = true ∧ (links p.2.2).eval a = true := by
  simp only [check,Bool.and_eq_true,JointPivot.implies_spec _ _ (frame_width p.1)]
  exact ⟨fun h a model => ⟨h.1 a model,h.2 a model⟩,fun h => ⟨fun a m => (h a m).1,fun a m => (h a m).2⟩⟩

private theorem pins_agree {a : Nat → Bool} {pins : Clause Nat} (fit : Fits pins a)
    {v : Nat} (used : v ∈ pins.map Prod.fst) : modelBit pins v = a v := by
  apply Bool.eq_iff_iff.mpr
  rw [modelBit,List.contains_iff_mem]
  refine ⟨fun there => beq_iff_eq.mp (fit (v,true) there),fun value => ?_⟩
  obtain ⟨l,seen,name⟩ := List.mem_map.mp used
  have bit : a l.1 = l.2 := beq_iff_eq.mp (fit l seen)
  exact (Prod.ext name (bit.symm.trans ((congrArg a name).trans value)) : l = (v,true)) ▸ seen

theorem scan_exact {p : Trial} (certified : check p = true)
    (covered : ∀ v ∈ p.1.distinctVars, v ∈ p.2.1.map Prod.fst ∨ v ∈ p.2.2.map Prod.fst) :
    scan p = true ↔ p.1.Satisfiable := by
  simp only [scan,List.any_eq_true]
  constructor
  · rintro ⟨i,_,j,_,yes⟩
    exact ⟨_,yes⟩
  · rintro ⟨a,model⟩
    have base : (GuardFactor.frame p.1).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
    obtain ⟨left,right⟩ := (check_exact p).mp certified a base
    obtain ⟨i,hi,first⟩ := GuardAnchorChain.retaining_phase p.2.1 a left
    obtain ⟨j,hj,second⟩ := GuardAnchorChain.retaining_phase p.2.2 a right
    let pins := phase p.2.1 i ++ phase p.2.2 j
    have fit : Fits pins a := fun l hl => (List.mem_append.mp hl).elim (first l) (second l)
    refine ⟨i,hi,j,hj,(CNF.eval_congr fun v hv => pins_agree fit ?_).trans model⟩
    simpa only [pins,List.map_append,List.mem_append,phase_names] using covered v (CNF.mem_distinctVars.mpr hv)

theorem solve_exact {f : CNF Nat} {b : Bool} (answer : solve f = some b) : b = true ↔ f.Satisfiable := by
  let p : Trial := (f,sides (pools f))
  have h : finish p = some b := answer
  cases checked : check p with
  | false => simp [finish,checked] at h
  | true =>
    have bit : scan p = b := by simpa [finish,checked] using h
    rw [← bit]
    exact scan_exact checked (fun _ hv => sides_cover (pools f) hv)

theorem solve_ready (f : CNF Nat) : (solve f).isSome = check (f,sides (pools f)) := by
  unfold solve finish
  split <;> simp_all

private theorem plan_has_pairs {f : CNF Nat} {p : GuardMatchingQuotient.Board}
    (made : GuardMatchingQuotient.planFormula f = some p) :
    p.1 = forbidden (fromFormula f).2 ∧ GuardAnchorSelector.PairOnly (fromFormula f) := by
  change (if GuardMatchingQuotient.onlyPairs (fromFormula f) && GuardMatchingQuotient.valid (forbidden (fromFormula f).2)
    then some (forbidden (fromFormula f).2,GuardAnchorSelector.obligations f) else none) = some p at made
  split at made
  · rename_i accepted
    exact ⟨(congrArg Prod.fst (Option.some.inj made)).symm,
      (GuardMatchingQuotient.onlyPairs_exact _).mp (Bool.and_eq_true_iff.mp accepted).1⟩
  · contradiction

theorem matching_admitted {f : CNF Nat} {p : GuardMatchingQuotient.Board}
    (made : GuardMatchingQuotient.planFormula f = some p) : (solve f).isSome = true := by
  let base := GuardFactor.frame f
  have shape := plan_has_pairs made
  have ready (b : Bool) : ∀ a, base.eval a = true → (links (side b (pools f))).eval a = true := by
    let choose := expand (aliases p.1) (fun _ => b)
    have certificate := GuardMatchingQuotient.plan_exact made
    have exclusions : CNF.eval choose (p.1.map GuardMatchingQuotient.deny) = true :=
      GuardMatchingQuotient.expand_excludes certificate.1 _
    have bans : (GuardAnchorSelector.bans (fromFormula f)).eval choose = true := by
      rw [← GuardMatchingQuotient.pair_board_eval shape.2 choose,← shape.1]
      exact exclusions
    have orientable : GuardAnchorPolarity.Orientable (base,selected f.distinctVars choose) :=
      (GuardAnchorSelector.bans_exact (frame_width f) choose).mp bans
    have ordered := (GuardAnchorOrder.order_iff
      (p := (base,GuardAnchorPolarity.orient (base,selected f.distinctVars choose))) (frame_width f)).mpr
      ((GuardAnchorPolarity.orient_exact (frame_width f)).mpr orientable)
    simpa only [side,pools,← shape.1] using ordered
  rw [solve_ready]
  exact (check_exact _).mpr fun a model => ⟨ready false a model,ready true a model⟩

theorem candidate_bound (p : Pool) :
    (cuts (sides p).1).length * (cuts (sides p).2).length ≤ (p.1.2.length + 1)^2 := by
  have bound (b : Bool) : (cuts (side b p)).length ≤ p.1.2.length + 1 := by
    rw [GuardAnchorChain.cuts_length]
    have same := (side_names b p).length_eq
    rw [List.length_map] at same
    exact Nat.add_le_add_right (same.trans_le (List.length_filter_le ..)) 1
  rw [pow_two]
  exact Nat.mul_le_mul (bound false) (bound true)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingTwoChains
