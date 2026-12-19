import ResidualTernaryAffineFanoTwoOmissionGeometry

/-! The two-omission templates decide affine implication on every two-pin Fano block. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)

def fits (g h : Literal Nat) (todo : Form) (s : Entry) : Bool :=
  (paint s g.1 == g.2) && ((paint s h.1 == h.2) &&
    (violations s).all (fun r => !todo.contains r))

def star (s : Entry) (e : Eqn) : Bool :=
  equationCheck e (paint s) &&
    e.vars.all (fun v => activeNames.contains v || equationCheck e (flipAt (paint s) v))

def check (g h : Literal Nat) (todo : Form) (e : Eqn) : Bool :=
  samples.all fun s => !fits g h todo s || star s e

private theorem fits_exact {g h : Literal Nat} {todo : Form} (source : todo ⊆ fano) {s : Entry} :
    fits g h todo s = true ↔ paint s g.1 = g.2 ∧ paint s h.1 = h.2 ∧ todo.eval (paint s) = true := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true']
  rw [CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨gLock,hLock,skip⟩
    refine ⟨gLock,hLock,fun r present => ?_⟩
    by_contra bad
    have off := skip r (violations_exact.mpr ⟨source present,Bool.eq_false_iff.mpr bad⟩)
    exact (Bool.eq_false_iff.mp off) (List.contains_iff_mem.mpr present)
  · rintro ⟨gLock,hLock,model⟩
    refine ⟨gLock,hLock,fun r omitted => Bool.eq_false_iff.mpr ?_⟩
    intro present
    exact Bool.noConfusion ((violations_exact.mp omitted).2.symm.trans (model r (List.contains_iff_mem.mp present)))

private theorem flips_agree {s : Entry} {v : Nat} (exterior : v ∉ activeNames) :
    ∀ w ∈ activeNames, flipAt (paint s) v w = paint s w := by
  intro w used
  have diff : w ≠ v := fun same => exterior (same ▸ used)
  simp [flipAt,diff]

private theorem count_from_agreement {a : Assignment} {s : Entry} {k : Nat}
    (agree : ∀ w ∈ activeNames, a w = paint s w)
    (bound : (violations s).length ≤ k) :
    (fano.filter fun r => !(r.eval a)).length ≤ k := by
  have equal : (fano.filter fun r => !(r.eval a)) = violations s := by
    apply List.filter_congr
    intro r used
    rw [points_agree_on_rows agree used]
  rw [equal]
  exact bound

theorem check_complete_through_two {g h : Literal Nat} (inG : g.1 ∈ activeNames)
    (inH : h.1 ∈ activeNames) {todo : Form} (source : todo ⊆ fano) (e : Eqn)
    (localLaw : ∀ a : Assignment, a g.1 = g.2 → a h.1 = h.2 → todo.eval a = true →
      (fano.filter fun r => !(r.eval a)).length ≤ 2 → e.Holds a) :
    check g h todo e = true := by
  apply List.all_eq_true.mpr
  intro s listed
  by_cases admissible : fits g h todo s = true
  · have ⟨pinG,pinH,model⟩ := (fits_exact source).mp admissible
    have base : equationCheck e (paint s) = true :=
      (equationCheck_exact ..).mpr (localLaw _ pinG pinH model (sample_width listed))
    have follow : e.vars.all (fun v => activeNames.contains v ||
        equationCheck e (flipAt (paint s) v)) = true := by
      apply List.all_eq_true.mpr
      intro v _
      by_cases interior : v ∈ activeNames
      · simp [interior]
      · have same := flips_agree (s := s) interior
        have good : todo.eval (flipAt (paint s) v) = true := by
          apply (CNF.eval_eq_true_iff ..).mpr
          intro r used
          rw [points_agree_on_rows same (source used)]
          exact (CNF.eval_eq_true_iff ..).mp model r used
        have step := localLaw _ ((same _ inG).trans pinG) ((same _ inH).trans pinH) good
          (count_from_agreement same (sample_width listed))
        exact Bool.or_eq_true_iff.mpr (.inr ((equationCheck_exact ..).mpr step))
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨base,follow⟩))
  · simp [admissible]

def extendPoint (s : Entry) (a : Assignment) : Assignment :=
  fun v => if v ∈ activeNames then paint s v else a v

private theorem sample_holds {g h : Literal Nat} {todo : Form} {e : Eqn}
    (passed : check g h todo e = true) {s : Entry} (listed : s ∈ samples)
    (admitted : fits g h todo s = true) (a : Assignment) : e.Holds (extendPoint s a) := by
  have result : star s e = true := by
    simpa [admitted] using List.all_eq_true.mp passed s listed
  obtain ⟨base,steps⟩ := Bool.and_eq_true_iff.mp result
  apply holds_from_star ((equationCheck_exact ..).mp base)
  intro v used diff
  have external : v ∉ activeNames := fun inside => diff (by simp [extendPoint,inside])
  apply (equationCheck_exact ..).mp
  simpa [external] using List.all_eq_true.mp steps v used

theorem check_sound {g h : Literal Nat} (inG : g.1 ∈ activeNames) (inH : h.1 ∈ activeNames)
    {todo : Form} (source : todo ⊆ fano) {e : Eqn} (passed : check g h todo e = true)
    (a : Assignment) (pinG : a g.1 = g.2) (pinH : a h.1 = h.2) (model : todo.eval a = true) :
    e.Holds a := by
  obtain ⟨x,y,z,hx,hy,hz,read⟩ := triple_cover a inG inH
  have extend (s : Entry) (good : GoodPoint a g.1 h.1 s) : e.Holds (extendPoint s a) := by
    obtain ⟨listed,xG,xH,law⟩ := good
    have fit : fits g h todo s = true := (fits_exact source).mpr
      ⟨xG.trans pinG,xH.trans pinH,(CNF.eval_eq_true_iff ..).mpr
        (fun r used => law r (source used) ((CNF.eval_eq_true_iff ..).mp model r used))⟩
    exact sample_holds passed listed fit a
  apply affine_xor_three _ (extend x hx) (extend y hy) (extend z hz)
  intro v _
  by_cases inSource : v ∈ activeNames
  · simpa [extendPoint,inSource] using read v inSource
  · simp only [extendPoint,inSource,ite_false]
    cases a v <;> rfl

theorem check_exact {g h : Literal Nat} (inG : g.1 ∈ activeNames) (inH : h.1 ∈ activeNames)
    {todo : Form} (source : todo ⊆ fano) (e : Eqn) :
    check g h todo e = true ↔
      ∀ a : Assignment, a g.1 = g.2 → a h.1 = h.2 → todo.eval a = true → e.Holds a := by
  refine ⟨check_sound inG inH source,fun full => ?_⟩
  exact check_complete_through_two inG inH source e (fun a pinG pinH model _ => full a pinG pinH model)

theorem two_violation_hull_exact {g h : Literal Nat} (inG : g.1 ∈ activeNames) (inH : h.1 ∈ activeNames)
    {todo : Form} (source : todo ⊆ fano) (e : Eqn) :
    (∀ a : Assignment, a g.1 = g.2 → a h.1 = h.2 → todo.eval a = true →
      (fano.filter fun r => !(r.eval a)).length ≤ 2 → e.Holds a) ↔
    (∀ a : Assignment, a g.1 = g.2 → a h.1 = h.2 → todo.eval a = true → e.Holds a) :=
  ⟨fun law => check_sound inG inH source (check_complete_through_two inG inH source e law),
   fun full a pinG pinH model _ => full a pinG pinH model⟩

def checked (g h : Literal Nat) (todo : Form) (e : Eqn) : Option Bool :=
  if activeNames.contains g.1 && (activeNames.contains h.1 && todo.all (fun r => fano.contains r))
    then some (check g h todo e) else none

theorem checked_exact {g h : Literal Nat} {todo : Form} {e : Eqn} {value : Bool}
    (out : checked g h todo e = some value) :
    g.1 ∈ activeNames ∧ h.1 ∈ activeNames ∧ todo ⊆ fano ∧
    (value = true ↔ ∀ a : Assignment, a g.1 = g.2 → a h.1 = h.2 → todo.eval a = true → e.Holds a) := by
  unfold checked at out
  split at out
  · rename_i accepted
    obtain ⟨sG,rest⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨sH,source⟩ := Bool.and_eq_true_iff.mp rest
    have inG := List.contains_iff_mem.mp sG
    have inH := List.contains_iff_mem.mp sH
    have sub : todo ⊆ fano := fun r used => List.contains_iff_mem.mp (List.all_eq_true.mp source r used)
    cases out
    exact ⟨inG,inH,sub,check_exact inG inH sub _⟩
  · contradiction

theorem one_violation_gap :
    (∀ a : Assignment, a 1 = false → a 2 = false → twoPinBlock.eval a = true →
      (fano.filter fun r => !(r.eval a)).length ≤ 1 → twoPinEquation.Holds a) ∧
    ∃ a : Assignment, a 1 = false ∧ a 2 = false ∧ twoPinBlock.eval a = true ∧ ¬ twoPinEquation.Holds a := by
  refine ⟨fun a p q model bound => ?_,⟨escapingPoint,two_pin_gap⟩⟩
  obtain ⟨d,used,bad⟩ := a_violation a
  have listed : clause d ∈ fano := by rw [← entries_rows]; exact List.mem_map_of_mem used
  have absent : clause d ∉ twoPinBlock := fun h =>
    Bool.noConfusion (bad.symm.trans ((CNF.eval_eq_true_iff ..).mp model _ h))
  refine two_pin_private_invariant p q listed absent ⟨bad,fun r source differs => ?_⟩
  by_contra fails
  have notTrue := Bool.eq_false_iff.mpr fails
  have both : ([r,clause d] : Form) ⊆ fano.filter (fun s => !(s.eval a)) := by
    intro s hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · simp [source,notTrue]
    · simp [listed,bad]
  have distinct : ([r,clause d] : Form).Nodup := by simp [differs]
  have lower := distinct.length_le_of_subset both
  simp only [List.length_cons,List.length_nil] at lower
  omega

theorem repaired_counterexample : checked (1,false) (2,false) twoPinBlock twoPinEquation = some false := by
  have scope1 : (1 : Nat) ∈ activeNames := by decide
  have scope2 : (2 : Nat) ∈ activeNames := by decide
  have source : twoPinBlock ⊆ fano := List.filter_sublist.subset
  have verdict : check (1,false) (2,false) twoPinBlock twoPinEquation = false := by
    apply Bool.eq_false_iff.mpr
    intro accepts
    obtain ⟨p,q,model,violates⟩ := two_pin_gap
    exact violates (check_sound scope1 scope2 source accepts _ p q model)
  have accepted : (activeNames.contains 1 &&
      (activeNames.contains 2 && twoPinBlock.all (fun r => fano.contains r))) = true := by decide +kernel
  simp only [checked,accepted,ite_true,verdict]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission
