import ResidualTernaryGuardAffineExchange

/-! Iterate binary guard feedback and affine exchange over a fixed binary catalog. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open CanonicalResidual.SemanticSupport
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact)

abbrev Plan := Learning.Plan × Equations

def plan (s : State) (es : Equations) : Plan := (Learning.plan s,es)

def step (p : Plan) (g : Form) : Form :=
  let h := Learning.cycle p.1 g
  exchange p.1.1.1 h (extend p.1.1.2 p.2 h)

def rounds (s : State) (es : Equations) (n : Nat) : Form :=
  (step (plan s es))^[n] (Learning.initial s)

def close (s : State) (es : Equations) : Form := rounds s es (Learning.plan s).1.1.length

theorem step_bounded (p : Plan) (g : Form) : (step p g).Sublist p.1.1.1 := List.filter_sublist

private theorem cycle_carries {p : Learning.Plan} {g : Form} (sub : g.Sublist p.1.1) :
    g.Sublist (Learning.cycle p g) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨g,sub,(List.filter_eq_self.mpr ?_).symm⟩
  exact fun r hr => Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hr))

theorem step_grows {p : Plan} {g : Form} (sub : g.Sublist p.1.1.1) : g.Sublist (step p g) :=
  (cycle_carries sub).trans (exchange_sublist List.filter_sublist)

theorem first_frame_contains {s : State} (short : Binary s.1) :
    s.1 ⊆ Learning.cycle (Learning.plan s) (Learning.initial s) := by
  have keep : s.1 ⊆ Learning.initial s := by
    intro r hr
    apply List.mem_filter.mpr
    refine ⟨(BinaryCoreSummary.catalog_spec (guards s) r).mpr ⟨short r hr,?_⟩,List.contains_iff_mem.mpr hr⟩
    intro l hl
    exact List.mem_dedup.mpr (List.mem_append_left _
      (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)))
  exact fun r hr => (cycle_carries (p := Learning.plan s) (g := Learning.initial s) List.filter_sublist).subset (keep hr)

theorem rounds_bounded (s : State) (es : Equations) (n : Nat) : (rounds s es n).Sublist (Learning.plan s).1.1 := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    change ((step (plan s es))^[n+1] (Learning.initial s)).Sublist _
    rw [Function.iterate_succ_apply']
    exact step_bounded _ _

theorem rounds_binary (s : State) (es : Equations) (n : Nat) : Binary (rounds s es n) :=
  fun r hr => ((BinaryCoreSummary.catalog_spec _ r).mp ((rounds_bounded s es n).subset hr)).1

theorem rounds_grow (s : State) (es : Equations) {n m : Nat} (le : n ≤ m) :
    (rounds s es n).Sublist (rounds s es m) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ ih =>
    apply ih.trans
    change (rounds s es j).Sublist ((step (plan s es))^[j+1] (Learning.initial s))
    rw [Function.iterate_succ_apply']
    exact step_grows (rounds_bounded s es j)

private theorem fixed_after (p : Plan) (n : Nat) (g : Form) (sub : g.Sublist p.1.1.1)
    (fuel : p.1.1.1.length ≤ g.length+n) : step p ((step p)^[n] g) = (step p)^[n] g := by
  induction n generalizing g with
  | zero =>
    change step p g = g
    have grows := step_grows (p := p) sub
    have bound := (step_bounded p g).length_le
    exact (grows.eq_of_length (by have := grows.length_le; omega)).symm
  | succ n ih =>
    by_cases fixed : step p g = g
    · rwa [Function.iterate_fixed fixed]
    · have grows := step_grows (p := p) sub
      have rise : g.length < (step p g).length := by
        by_contra! same
        exact fixed (grows.eq_of_length (Nat.le_antisymm grows.length_le same)).symm
      rw [Function.iterate_succ_apply]
      exact ih _ (step_bounded _ _) (by omega)

theorem close_fixed (s : State) (es : Equations) : step (plan s es) (close s es) = close s es :=
  fixed_after (plan s es) _ _ List.filter_sublist (Nat.le_add_left ..)

theorem first_rejects {s : State} {es : Equations}
    (dead : XORSAT.solve (extend (guards s) es (Learning.cycle (Learning.plan s) (Learning.initial s))) = false) :
    ([] : Clause Nat) ∈ rounds s es 1 := by
  change [] ∈ step (plan s es) (Learning.initial s)
  exact List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec _ _).mpr (by simp),
    Bool.or_eq_true_iff.mpr (.inr (by simpa [affineImplies,oppositePins,plan,Learning.plan] using dead))⟩

theorem step_exact {s : State} {es : Equations} {g : Form} (valid : CheckedInput (g,s.2))
    (sub : g.Sublist (Learning.plan s).1.1) (a : Assignment) (affine : Holds (g,s.2) a → es.Holds a) :
    Holds (step (plan s es) g,s.2) a ↔ Holds (g,s.2) a := by
  let h := Learning.cycle (Learning.plan s) g
  let E := extend (guards s) es h
  have inside : h.Sublist (Learning.plan s).1.1 := List.filter_sublist
  have short : Binary h := fun r hr => ((BinaryCoreSummary.catalog_spec _ _).mp (inside.subset hr)).1
  have sem := Learning.cycle_exact valid sub a
  constructor
  · rintro ⟨yes,bank⟩
    have keep : h.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r ((exchange_sublist (e := E) inside).subset hr)
    exact sem.mp ⟨keep,bank⟩
  · intro old
    obtain ⟨base,bank⟩ := sem.mpr old
    have added : E.Holds a := (extend_exact short base).mpr (affine old)
    exact ⟨(exchange_exact inside a (fun _ => added)).mpr base,bank⟩

theorem rounds_exact {s : State} {es : Equations} (valid : CheckedInput s)
    (affine : ∀ a, Holds s a → es.Holds a) (n : Nat) (a : Assignment) :
    Holds (rounds s es n,s.2) a ↔ Holds s a := by
  induction n with
  | zero => exact Learning.rounds_exact valid 0 a
  | succ n ih =>
    change Holds ((step (plan s es))^[n+1] (Learning.initial s),s.2) a ↔ _
    rw [Function.iterate_succ_apply']
    exact (step_exact ⟨rounds_binary s es n,valid.2⟩ (rounds_bounded s es n) a (fun h => affine a (ih.mp h))).trans ih

def sourceEquations (f : Form) : Equations := ParityCatalog.extract (legalize f)

theorem sourceEquations_sound (f : Form) (a : Assignment) (model : Holds (prepare f) a) :
    (sourceEquations f).Holds a :=
  ((ParityCatalog.extract_exact (legalize f) a).mp ((prepare_exact f a).mp model)).1

def state (f : Form) : State :=
  let s := prepare f
  (close s (sourceEquations f),s.2)

private theorem packed_checked {s : State} (es : Equations) (valid : CheckedInput s) :
    CheckedInput ((close s es,s.2) : State) := by
  refine ⟨?_,valid.2⟩
  change Binary (rounds s es (Learning.plan s).1.1.length)
  exact rounds_binary s es _

theorem state_checked (f : Form) : CheckedInput (state f) :=
  packed_checked (sourceEquations f) (show CheckedInput (prepare f) from load_checked _)

theorem state_exact (f : Form) (a : Assignment) : Holds (state f) a ↔ Holds (prepare f) a :=
  rounds_exact (load_checked _) (sourceEquations_sound f) _ a

def attempt (f : Form) : Option Bool := Learning.finish (state f)

theorem attempt_exact (f : Form) {b : Bool} (ok : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (Learning.finish_exact (state_checked f) ok).trans ((exists_congr (state_exact f)).trans
    ((exists_congr (prepare_exact f)).trans (legalize_exact f)))

private theorem finish_void {s : State} (void : ([] : Clause Nat) ∈ s.1) : Learning.finish s = some false := by
  have dead : TwoSAT.solve s.1 = false := by
    apply Bool.eq_false_of_not_eq_true
    intro claims
    obtain ⟨_,a,yes⟩ := mem_TwoSAT.mp ((TwoSAT.solve_eq_true_iff_mem _).mp claims)
    have impossible := (CNF.eval_eq_true_iff ..).mp yes [] void
    simp at impossible
  simp only [Learning.finish,dead,Bool.false_eq_true,ite_false]

private theorem early_void {s : State} {es : Equations} (found : ([] : Clause Nat) ∈ rounds s es 1) :
    ([] : Clause Nat) ∈ close s es := by
  have enough : 1 ≤ (Learning.plan s).1.1.length := by rw [Learning.catalog_budget]; omega
  exact (rounds_grow s es enough).subset found

private theorem finish_packed_void (s : State) (es : Equations) (found : ([] : Clause Nat) ∈ rounds s es 1) :
    Learning.finish (close s es,s.2) = some false := by
  have void : ([] : Clause Nat) ∈ close s es := early_void (s := s) (es := es) found
  exact finish_void (s := (close s es,s.2)) void

theorem first_rejection_sound (f : Form) (found : ([] : Clause Nat) ∈ rounds (prepare f) (sourceEquations f) 1) :
    attempt f = some false := by
  unfold attempt state
  exact finish_packed_void (prepare f) (sourceEquations f) found

def decideCNF (k cap : Nat) (f : Form) : Option Bool :=
  (attempt f).orElse fun _ => Learning.decideCNF k cap f

theorem decideCNF_exact (k cap : Nat) (f : Form) {b : Bool} (ok : decideCNF k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none => exact Learning.decideCNF_exact k cap f (by simpa [decideCNF,h] using ok)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using ok
    exact (eq ▸ attempt_exact f h)

theorem decides_fallback (k cap : Nat) (f : Form) {b : Bool}
    (ok : Learning.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases h : attempt f with
  | none => simpa [decideCNF,h] using ok
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact f h).trans (Learning.decideCNF_exact k cap f ok).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange
