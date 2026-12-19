import ResidualAffineCollectiveFusion

/-! Remove a clause when its current affine restriction is equivalent to a unit or contradiction. -/
namespace CanonicalResidual.PhaseJoin.AffineUnitPropagation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineCollectiveFusion (active active_exact asEquation asEquation_exact)
open AffineDenialFusion (Query)

def ready (p : Equations × Clause Nat) : Bool := decide ((active p).length ≤ 1)

def pending (q : Query) : CNF Nat := q.2.filter fun c => !ready (q.1,c)

def extracted (q : Query) : Equations :=
  (q.2.filter fun c => ready (q.1,c)).map fun c => asEquation (active (q.1,c))

def step (q : Query) : Query := (extracted q ++ q.1,pending q)

def Holds (q : Query) (a : Assignment) : Prop := q.1.Holds a ∧ q.2.eval a = true

theorem step_exact (q : Query) (a : Assignment) : Holds (step q) a ↔ Holds q a := by
  have selected (c : Clause Nat) (ha : q.1.Holds a) (pick : ready (q.1,c) = true) :
      (asEquation (active (q.1,c))).Holds a ↔ c.eval a = true := by
    rw [asEquation_exact (decide_eq_true_eq.mp pick),active_exact ha]
  have board : (step q).1.Holds a ↔ (extracted q).Holds a ∧ q.1.Holds a := by
    simp only [step,AffineSystem.Holds,List.forall_mem_append]
  constructor
  · rintro ⟨written,left⟩
    obtain ⟨learned,base⟩ := board.mp written
    refine ⟨base,(CNF.eval_eq_true_iff ..).mpr fun c hc => ?_⟩
    cases accept : ready (q.1,c) with
    | false =>
      have remains : c ∈ pending q := List.mem_filter.mpr ⟨hc,by simp [accept]⟩
      exact (CNF.eval_eq_true_iff ..).mp left c remains
    | true =>
      have converted : asEquation (active (q.1,c)) ∈ extracted q :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hc,accept⟩)
      exact (selected c base accept).mp (learned _ converted)
  · rintro ⟨base,all⟩
    constructor
    · refine board.mpr ⟨?_,base⟩
      intro e he
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
      obtain ⟨mem,ok⟩ := List.mem_filter.mp hc
      exact (selected c base ok).mpr ((CNF.eval_eq_true_iff ..).mp all c mem)
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      exact (CNF.eval_eq_true_iff ..).mp all c (List.mem_filter.mp hc).1

theorem pending_sublist (q : Query) : (step q).2.Sublist q.2 := List.filter_sublist

theorem total_length (q : Query) : (step q).1.length + (step q).2.length = q.1.length + q.2.length := by
  change (extracted q ++ q.1).length + (pending q).length = q.1.length + q.2.length
  have partition (f : CNF Nat) : (f.filter fun c => ready (q.1,c)).length +
      (f.filter fun c => !ready (q.1,c)).length = f.length := by
    induction f with
    | nil => rfl
    | cons c cs ih =>
      cases check : ready (q.1,c) <;> simp [check] at ⊢ <;> omega
  have eq := partition q.2
  simp only [extracted,pending,List.length_append,List.length_map]
  omega

theorem step_decreases {q : Query} (changed : step q ≠ q) : (step q).2.length < q.2.length := by
  have subset := pending_sublist q
  by_contra notLess
  have lengthEq := Nat.le_antisymm subset.length_le (Nat.le_of_not_gt notLess)
  have remaining : (step q).2 = q.2 := subset.eq_of_length lengthEq
  have whole := total_length q
  have zero : (extracted q).length = 0 := by
    rw [remaining] at whole
    simp only [step,List.length_append] at whole
    omega
  apply changed
  apply Prod.ext
  · simp [step,List.eq_nil_of_length_eq_zero zero]
  · exact remaining

theorem step_empty (F : Equations) : step (F,[]) = (F,[]) := rfl

def normalize (q : Query) : Query := step^[q.2.length] q

theorem iterate_exact (q : Query) (a : Assignment) (k : Nat) : Holds (step^[k] q) a ↔ Holds q a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem normalize_exact (q : Query) (a : Assignment) : Holds (normalize q) a ↔ Holds q a := iterate_exact q a _

private theorem fixed_after (q : Query) (k : Nat) (cap : q.2.length ≤ k) :
    step (step^[k] q) = step^[k] q := by
  induction k generalizing q with
  | zero =>
    obtain ⟨F,C⟩ := q
    have empty : C = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    subst C
    exact step_empty F
  | succ k ih =>
    by_cases fixed : step q = q
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.lt_succ_iff.mp ((step_decreases fixed).trans_le cap))

theorem normalize_fixed (q : Query) : step (normalize q) = normalize q := fixed_after _ _ le_rfl

def available (f : CNF Nat) : Equations := ⟨[],true⟩ :: (f.flatMap id).map AffineClauseLearning.pin

theorem extracted_scope (q : Query) : extracted q ⊆ available q.2 := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  obtain ⟨hc,short⟩ := List.mem_filter.mp hc
  have size : (active (q.1,c)).length ≤ 1 := decide_eq_true_eq.mp short
  cases shape : active (q.1,c) with
  | nil => exact List.mem_cons_self
  | cons l xs =>
    have nil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa [shape] using size)
    have rowMem : l ∈ active (q.1,c) := by rw [shape]; exact List.mem_cons_self
    have lit : l ∈ c := (List.mem_filter.mp rowMem).1
    rw [nil]
    apply List.mem_cons_of_mem
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c,hc,lit⟩)

theorem available_mono {f g : CNF Nat} (sub : f ⊆ g) : available f ⊆ available g := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | marked
  · exact List.mem_cons_self
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp marked
    obtain ⟨c,hc,hl⟩ := List.mem_flatMap.mp hl
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c,sub hc,hl⟩))

theorem iterate_scope (q : Query) (k : Nat) :
    (step^[k] q).1 ⊆ q.1 ++ available q.2 ∧ (step^[k] q).2.Sublist q.2 ∧
      (step^[k] q).1.length + (step^[k] q).2.length = q.1.length + q.2.length := by
  induction k with
  | zero => exact ⟨fun _ h => List.mem_append_left _ h,List.Sublist.refl _,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_,(pending_sublist _).trans ih.2.1,(total_length _).trans ih.2.2⟩
    intro e he
    rcases List.mem_append.mp he with new | old
    · exact List.mem_append_right _ (available_mono (fun _ hit => ih.2.1.subset hit) (extracted_scope _ new))
    · exact ih.1 old

theorem normalize_consumes_small {q : Query} (small : AffineCollectiveFusion.small q = true) : (normalize q).2 = [] := by
  have clears : (step q).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨mem,drop⟩ := List.mem_filter.mp hc
    have yes : ready (q.1,c) = true := List.all_eq_true.mp small c mem
    simp [yes] at drop
  cases count : q.2.length with
  | zero => simpa [normalize,count] using (List.eq_nil_of_length_eq_zero count)
  | succ n =>
    have fixed : step (step q) = step q := by
      have shape : step q = ((step q).1,[]) := Prod.ext rfl clears
      conv_lhs => rw [shape,step_empty]
      exact shape.symm
    change (step^[q.2.length] q).2 = []
    rw [count,Function.iterate_succ_apply,Function.iterate_fixed fixed]
    exact clears

theorem normalize_sat (q : Query) : AffineClauseVolume.Satisfiable (normalize q) ↔
    AffineClauseVolume.Satisfiable q := exists_congr (normalize_exact q)

def refute (q : Query) : Bool := !XORSAT.solve (normalize q).1

theorem refute_sound {q : Query} (result : refute q = true) : ¬ AffineClauseVolume.Satisfiable q := by
  rw [refute,Bool.not_eq_true',Bool.eq_false_iff] at result
  intro yes
  obtain ⟨a,ha,_⟩ := (normalize_sat q).mpr yes
  exact result ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)

theorem refute_complete_of_empty {q : Query} (done : (normalize q).2 = [])
    (unsat : ¬ AffineClauseVolume.Satisfiable q) : refute q = true := by
  rw [refute,Bool.not_eq_true',Bool.eq_false_iff]
  intro yes
  obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp yes
  exact unsat ((normalize_sat q).mp ⟨a,ha,by rw [done]; rfl⟩)

open AffineCollectiveFusion (Test restricted containment clauseSAT)

def fuses (p : Test) : Bool := containment p && refute (restricted p)

theorem fuses_sound {p : Test} (ok : fuses p = true) :
    ∀ a : Assignment, p.1.1.Holds a → p.2.eval a = p.1.2.eval a := by
  obtain ⟨keep,failed⟩ := Bool.and_eq_true_iff.mp ok
  exact AffineCollectiveFusion.fusion_iff.mp ⟨keep,refute_sound failed⟩

theorem retains_target {p : Test} (accepted : AffineCollectiveFusion.fuses p = true) : fuses p = true := by
  have small : AffineCollectiveFusion.small (restricted p) = true :=
    ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp accepted).1))).2
  obtain ⟨contained,unsat⟩ := AffineCollectiveFusion.fusion_iff.mpr (AffineCollectiveFusion.fuses_sound accepted)
  exact Bool.and_eq_true_iff.mpr ⟨contained,refute_complete_of_empty (normalize_consumes_small small) unsat⟩

def findTarget (q : Query) : Option (Clause Nat) := (q.2 ++ AffineDenialFusion.pool q).find? fun t => fuses (q,t)

def solve (q : Query) : Option Bool := (findTarget q).map fun t => clauseSAT (q.1,t)

theorem solve_exact {q : Query} {b : Bool} (result : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  cases checked : findTarget q with
  | none => simp [solve,checked] at result
  | some t =>
    have eq : clauseSAT (q.1,t) = b := by simpa [solve,checked] using result
    have ready := List.find?_some (p := fun t => fuses (q,t)) checked
    rw [← eq,AffineCollectiveFusion.clauseSAT_exact]
    apply exists_congr
    intro a
    exact and_congr_right fun h => by rw [fuses_sound ready a h]

end CanonicalResidual.PhaseJoin.AffineUnitPropagation

#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.normalize_exact
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.normalize_fixed
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.iterate_scope
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.retains_target
#print axioms CanonicalResidual.PhaseJoin.AffineUnitPropagation.solve_exact
