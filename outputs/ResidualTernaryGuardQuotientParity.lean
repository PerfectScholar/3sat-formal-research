import ResidualTernaryGuardAffineNative
import ResidualSemanticSupportBinaryQuotientNative

/-! Recompute parity equations after contracting equalities already implied by the frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)
open CanonicalResidual.SemanticSupport
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact)

theorem quotient_models (f : Form) (a : Assignment) (model : f.eval a = true) :
    (BinaryQuotient.prepare f).eval a = true := by
  have binary : (SignedSaturation.smallRows f).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  have q := HornPair.quotientWith_model model (fun _ used => BinaryQuotient.edge_core_sound a binary used)
  have cleaned : (HornPair.clean (HornPair.quotientWith f (BinaryQuotient.edges f))).eval a = true := by
    rwa [HornPair.clean_eval]
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp cleaned r (List.mem_dedup.mp hr)

def recovered (f g : Form) : Equations := ParityCatalog.extract (BinaryQuotient.prepare (f ++ g))

theorem recovered_sound {f g : Form} {a : Assignment} (hf : f.eval a = true) (hg : g.eval a = true) :
    (recovered f g).Holds a :=
  ((ParityCatalog.extract_exact _ a).mp (quotient_models (f ++ g) a (by simp [CNF.eval_append,hf,hg]))).1

abbrev Plan := Learning.Plan × (Form × Equations)

def plan (s : State) (f : Form) : Plan := (Learning.plan s,f,ParityCatalog.extract f)

def equations (p : Plan) (before after : Form) : Equations :=
  extend p.1.1.2 (p.2.2 ++ recovered p.2.1 before) after

def step (p : Plan) (g : Form) : Form :=
  let next := Learning.cycle p.1 g
  exchange p.1.1.1 next (equations p g next)

def rounds (s : State) (f : Form) (n : Nat) : Form := (step (plan s f))^[n] (Learning.initial s)

def close (s : State) (f : Form) : Form := rounds s f (Learning.plan s).1.1.length

theorem step_bounded (p : Plan) (g : Form) : (step p g).Sublist p.1.1.1 := List.filter_sublist

theorem step_grows {p : Plan} {g : Form} (sub : g.Sublist p.1.1.1) : g.Sublist (step p g) := by
  have carries : g.Sublist (Learning.cycle p.1 g) := by
    apply List.sublist_filter_iff.mpr
    refine ⟨g,sub,(List.filter_eq_self.mpr ?_).symm⟩
    exact fun _ hr => Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hr))
  exact carries.trans (exchange_sublist List.filter_sublist)

theorem rounds_bounded (s : State) (f : Form) (n : Nat) : (rounds s f n).Sublist (Learning.plan s).1.1 := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    change ((step (plan s f))^[n+1] (Learning.initial s)).Sublist _
    rw [Function.iterate_succ_apply']
    exact step_bounded _ _

theorem rounds_binary (s : State) (f : Form) (n : Nat) : Binary (rounds s f n) :=
  fun r hr => ((BinaryCoreSummary.catalog_spec _ _).mp ((rounds_bounded s f n).subset hr)).1

theorem rounds_grow (s : State) (f : Form) {n m : Nat} (le : n ≤ m) :
    (rounds s f n).Sublist (rounds s f m) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ ih =>
    apply ih.trans
    change (rounds s f j).Sublist ((step (plan s f))^[j+1] (Learning.initial s))
    rw [Function.iterate_succ_apply']
    exact step_grows (rounds_bounded s f j)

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

theorem close_fixed (s : State) (f : Form) : step (plan s f) (close s f) = close s f :=
  fixed_after (plan s f) _ _ List.filter_sublist (Nat.le_add_left ..)

theorem step_exact {s : State} {f g : Form} (valid : CheckedInput (g,s.2))
    (sub : g.Sublist (Learning.plan s).1.1) (a : Assignment) (source : Holds (g,s.2) a → f.eval a = true) :
    Holds (step (plan s f) g,s.2) a ↔ Holds (g,s.2) a := by
  let h := Learning.cycle (Learning.plan s) g
  let E := equations (plan s f) g h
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
    have root := source old
    have given : (ParityCatalog.extract f).Holds a := ((ParityCatalog.extract_exact f a).mp root).1
    have gained : (recovered f g).Holds a := recovered_sound root old.1
    have merged : (ParityCatalog.extract f ++ recovered f g).Holds a := by
      simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro given gained
    have usable : E.Holds a := (extend_exact short base).mpr merged
    exact ⟨(exchange_exact inside a (fun _ => usable)).mpr base,bank⟩

theorem rounds_exact {s : State} {f : Form} (valid : CheckedInput s)
    (source : ∀ a, Holds s a → f.eval a = true) (n : Nat) (a : Assignment) :
    Holds (rounds s f n,s.2) a ↔ Holds s a := by
  induction n with
  | zero => exact Learning.rounds_exact valid 0 a
  | succ n ih =>
    change Holds ((step (plan s f))^[n+1] (Learning.initial s),s.2) a ↔ _
    rw [Function.iterate_succ_apply']
    exact (step_exact ⟨rounds_binary s f n,valid.2⟩ (rounds_bounded s f n) a (fun h => source a (ih.mp h))).trans ih

theorem first_rejects {s : State} {f : Form}
    (dead : XORSAT.solve (recovered f (Learning.initial s)) = false) : ([] : Clause Nat) ∈ rounds s f 1 := by
  let p := plan s f
  let g := Learning.initial s
  let E := equations p g (Learning.cycle p.1 g)
  have implied : affineImplies E [] = true := (affineImplies_exact _ _).mpr (fun a h => by
    have models : (recovered f g).Holds a := fun e he =>
      h e (List.mem_append_left _ (List.mem_append_right _ he))
    have expected := (XORSAT.solve_eq_true_iff _).mpr ⟨a,models⟩
    simp [g,dead] at expected)
  exact List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec _ _).mpr (by simp),Bool.or_eq_true_iff.mpr (.inr implied)⟩

def state (f : Form) : State :=
  let s := prepare f
  (close s (legalize f),s.2)

private theorem packed_checked {s : State} (f : Form) (valid : CheckedInput s) :
    CheckedInput ((close s f,s.2) : State) := by
  refine ⟨?_,valid.2⟩
  change Binary (rounds s f (Learning.plan s).1.1.length)
  exact rounds_binary s f _

theorem state_checked (f : Form) : CheckedInput (state f) :=
  packed_checked (legalize f) (show CheckedInput (prepare f) from load_checked _)

theorem state_exact (f : Form) (a : Assignment) : Holds (state f) a ↔ Holds (prepare f) a :=
  rounds_exact (load_checked _) (fun a => (prepare_exact f a).mp) _ a

def attempt (f : Form) : Option Bool := Learning.finish (state f)

theorem attempt_exact (f : Form) {b : Bool} (ok : attempt f = some b) : b = true ↔ f ∈ ThreeSAT :=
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

private theorem first_report (s : State) (f : Form) (found : ([] : Clause Nat) ∈ rounds s f 1) :
    Learning.finish (close s f,s.2) = some false := by
  have enough : 1 ≤ (Learning.plan s).1.1.length := by rw [Learning.catalog_budget]; omega
  have void : ([] : Clause Nat) ∈ close s f := (rounds_grow s f enough).subset found
  exact finish_void (s := (close s f,s.2)) void

theorem attempt_first_rejects (f : Form)
    (dead : XORSAT.solve (recovered (legalize f) (Learning.initial (prepare f))) = false) :
    attempt f = some false := by
  unfold attempt state
  exact first_report (prepare f) (legalize f) (first_rejects dead)

def decideCNF (k cap : Nat) (f : Form) : Option Bool :=
  (attempt f).orElse fun _ => AffineExchange.decideCNF k cap f

theorem decideCNF_exact (k cap : Nat) (f : Form) {b : Bool} (found : decideCNF k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none => exact AffineExchange.decideCNF_exact k cap f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    exact (eq ▸ attempt_exact f h)

theorem decides_fallback (k cap : Nat) (f : Form) {b : Bool}
    (found : AffineExchange.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  cases h : attempt f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact f h).trans (AffineExchange.decideCNF_exact k cap f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity
