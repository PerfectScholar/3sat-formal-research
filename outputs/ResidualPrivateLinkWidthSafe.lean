
import ResidualPrivateLinkSaturation

/-! Run the existing signed-link projection only when its visible summary is already
short or tautological. A rejected component remains in the residual. -/
namespace CanonicalResidual.PrivateLinkComponents.Projection.WidthSafe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open SignedPropagationSubstitution (tautology tautology_true)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

def localSummary (p : Input) : CNF Nat :=
  let ns := region p
  summary p.1 ns (localLinks (links p.1) ns)

def ready (p : Input) : Bool :=
  (localSummary p).all fun r => decide (r.length ≤ 3) || tautology r

def choose (f : CNF Nat) : Option Link := (links f).find? (fun e => ready (f,e.2.1))

def strip (f : CNF Nat) : CNF Nat := f.filter fun r => !tautology r

def step (f : CNF Nat) : CNF Nat :=
  (choose f).elim f (fun e => strip (reduceAt (f,e.2.1)))

def prepare (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem strip_eval (f : CNF Nat) (a : Nat → Bool) : (strip f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model r used
    cases flag : tautology r with
    | false => exact model r (List.mem_filter.mpr ⟨used,by simp [flag]⟩)
    | true => exact tautology_true _ _ flag
  · exact fun model r hr => model r (List.mem_filter.mp hr).1

private theorem strip_bits (f : CNF Nat) : (encCNF (strip f)).length ≤ (encCNF f).length :=
  length_encList_sublist BatchBinary.encRow List.filter_sublist

private theorem ready_width {p : Input} (checked : ready p = true) :
    ∀ r ∈ strip (localSummary p), (r : Clause Nat).length ≤ 3 := by
  intro r hr
  obtain ⟨inRow,plain⟩ := List.mem_filter.mp hr
  have size := List.all_eq_true.mp checked r inRow
  simp only [Bool.or_eq_true,decide_eq_true_eq] at size
  exact size.resolve_right (fun flag => by simp [flag] at plain)

theorem ready_triangle_free {f : CNF Nat} {e : Link} (used : e ∈ links f)
    (linear : HornPair.LinearThree f) (triangleFree : NoTriangle f) :
    let ns := region (f,e.2.1)
    let es := localLinks (links f) ns
    ready (f,e.2.1) = true ↔ ns.length ≤ es.length ∨ tautology (border f ns (es.map Prod.fst)) = true := by
  let ns := region (f,e.2.1)
  let es := localLinks (links f) ns
  change ((summary f ns es).all fun r => decide (r.length ≤ 3) || tautology r) = true ↔
    ns.length ≤ es.length ∨ tautology (border f ns (es.map Prod.fst)) = true
  by_cases enough : ns.length ≤ es.length
  · simp [summary,enough]
  · have root : e.2.1 < f.length := ((link_fields used).2 false).1
    have size : 4 ≤ (DistinctSupports.support (border f ns (es.map Prod.fst))).card :=
      deficient_region_border_width ⟨e.2.1,root⟩ linear triangleFree
        (Saturation.picked_region_big used) (lt_of_not_ge enough)
    have width : 4 ≤ (border f ns (es.map Prod.fst)).length := by
      exact size.trans ((List.toFinset_card_le _).trans_eq (List.length_map ..))
    have wide : ¬ (border f ns (es.map Prod.fst)).length ≤ 3 := by omega
    simp [summary,enough,wide]

attribute [local irreducible] links ready in
theorem choose_spec {f : CNF Nat} {e : Link} (selected : choose f = some e) :
    e ∈ links f ∧ ready (f,e.2.1) = true := by
  unfold choose at selected
  exact ⟨List.mem_of_find?_eq_some selected,List.find?_some (p := fun (e : Link) => ready (f,e.2.1)) selected⟩

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases h : choose f with
  | none => simp [step,h]
  | some e =>
    rw [step,h,Option.elim_some]
    change (∃ a, (strip (reduceAt (f,e.2.1))).eval a = true) ↔ f.Satisfiable
    exact (exists_congr (strip_eval (reduceAt (f,e.2.1)))).trans (reduceAt_sat (f,e.2.1))

private theorem step_decreases {f : CNF Nat} {e : Link} (selected : choose f = some e) :
    (step f).length < f.length := by
  rw [step,selected,Option.elim_some]
  exact (List.length_filter_le ..).trans_lt (Saturation.link_reduceAt_decreases (choose_spec selected).1)

theorem step_bits (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length := by
  cases picked : choose f with
  | none => simp [step,picked]
  | some e =>
    rw [step,picked,Option.elim_some]
    exact (strip_bits _).trans (Saturation.link_reduceAt_bits (choose_spec picked).1)

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    ∀ r ∈ step f, (r : Clause Nat).length ≤ 3 := by
  cases picked : choose f with
  | none => simpa [step,picked] using width
  | some e =>
    obtain ⟨used,test⟩ := choose_spec picked
    have live : e.2.1 < f.length := ((link_fields used).2 false).1
    intro r hr
    rw [step,picked,Option.elim_some,reduceAt,ite_eq_left live] at hr
    obtain ⟨inRows,plain⟩ := List.mem_filter.mp hr
    rcases List.mem_append.mp inRows with exterior | summarized
    · have inRegion := List.mem_append_left (inRegion f (region (f,e.2.1))) exterior
      exact width r ((Saturation.region_partition f e.2.1).mem_iff.mp inRegion)
    · exact ready_width test r (List.mem_filter.mpr ⟨summarized,plain⟩)

private theorem fixed_after (n : Nat) (f : CNF Nat) (cap : f.length ≤ n) :
    choose (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    cases h : choose f with
    | none => exact h
    | some e => have drop := step_decreases h; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : choose f with
    | none =>
      have fixed : step f = f := by simp [step,h]
      have stays (k : Nat) : step^[k] f = f := by
        induction k with
        | zero => rfl
        | succ k hk => rw [Function.iterate_succ_apply',hk,fixed]
      rw [fixed,stays n]
      exact h
    | some e => have drop := step_decreases h; exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) : choose (prepare f) = none :=
  fixed_after _ _ le_rfl

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have chain (n : Nat) (g : CNF Nat) : (step^[n] g).Satisfiable ↔ g.Satisfiable := by
    induction n generalizing g with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (step_sat _)
  exact chain _ _

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    ∀ r ∈ prepare f, (r : Clause Nat).length ≤ 3 := by
  have chain (n : Nat) : ∀ r ∈ step^[n] f, (r : Clause Nat).length ≤ 3 := by
    induction n with
    | zero => exact width
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact chain _

#print axioms ready_triangle_free
#print axioms prepare_fixed
#print axioms prepare_sat
#print axioms prepare_width

end CanonicalResidual.PrivateLinkComponents.Projection.WidthSafe
