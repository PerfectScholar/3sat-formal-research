import ResidualCommonBoundaryUnitProjection
import ResidualPrivateLinkCommonBoundary
import ResidualScopeGuardPrivateBinary

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.WidthCriterion

open Cslib.Logic.PL
open BooleanWitnessAlgebra.Conditional.Syndrome
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)
open SignedPropagationSubstitution (tautology)
open PropagationRepair (opposite)

set_option maxHeartbeats 1400000

abbrev Predicate := (Nat → Bool) → Prop

def headFalse (key : Key) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = key.1.1 then !key.1.2 else if v = key.2.1 then !key.2.2 else a v

def supportedAway (key : Key) (names : List Nat) : Prop :=
  key.1.1 ∉ names ∧ key.2.1 ∉ names

def attach (key : Key) (g : CNF Nat) : CNF Nat := g.map (fun r => pairRow key ++ r)

theorem attach_eval (key : Key) (g : CNF Nat) (a : Nat → Bool) :
    (attach key g).eval a = true ↔ (pairRow key).eval a = true ∨ g.eval a = true := by
  simpa only [attach,SharedChoice.independent,SharedChoice.common,List.map_map,Function.comp_def] using
    SharedChoice.common_relation (pairRow key) g a

theorem attach_width {key : Key} {g : CNF Nat} (thin : ∀ r ∈ g, r.length ≤ 1) :
    ∀ r ∈ attach key g, r.length ≤ 3 := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have bound := thin s hs
  simp only [pairRow,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem forced_guard_literal {key : Key} {g : CNF Nat} {P : Predicate}
    (same : ∀ a, g.eval a = true ↔ (pairRow key).eval a = true ∨ P a)
    {r : Clause Nat} (used : r ∈ g) (plain : tautology r = false) {pin : Lit}
    (inHead : pin ∈ pairRow key) : pin ∈ r := by
  obtain ⟨a,counter⟩ := WidthBarrier.exists_denial plain
  let b := Function.update a pin.1 pin.2
  have guard : (pairRow key).eval b = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨pin,inHead,Function.update_self ..⟩
  have yes := (CNF.eval_eq_true_iff ..).mp ((same b).mpr (.inl guard)) r used
  obtain ⟨l,hl,hval⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have name : l.1 = pin.1 := by
    by_contra off
    have old : b l.1 = a l.1 := Function.update_of_ne off pin.2 a
    have falseTrue := (Clause.eval_eq_true_iff a r).mpr ⟨l,hl,old.symm.trans hval⟩
    rw [counter] at falseTrue
    contradiction
  have sign : l.2 = pin.2 := by simpa [b,name] using hval.symm
  exact (Prod.ext name sign : l = pin) ▸ hl

private theorem same_named_literal {r : Clause Nat} (plain : tautology r = false)
    {p l : Lit} (hp : p ∈ r) (hl : l ∈ r) (eq : l.1 = p.1) : l = p := by
  have sign : l.2 = p.2 := by
    by_contra ne
    have flip : l = opposite p := by
      rcases p with ⟨v,b⟩
      rcases l with ⟨w,s⟩
      cases b <;> cases s <;> simp_all [opposite]
    have taut : tautology r = true :=
      List.any_eq_true.mpr ⟨p,hp,List.contains_iff_mem.mpr (flip ▸ hl)⟩
    simp [plain] at taut
  exact Prod.ext eq sign

theorem drop_length {key : Key} {r : Clause Nat} (distinct : key.1.1 ≠ key.2.1)
    (wide : r.length ≤ 3) (l : key.1 ∈ r) (m : key.2 ∈ r) : (remove key r).length ≤ 1 := by
  let keep := fun a : Lit => a != key.1 && a != key.2
  let gone := r.filter (fun a => !keep a)
  have partition : (remove key r ++ gone).Perm r := List.filter_append_perm keep r
  have a : key.1 ∈ gone := List.mem_filter.mpr ⟨l,by simp [keep]⟩
  have b : key.2 ∈ gone := List.mem_filter.mpr ⟨m,by simp [keep]⟩
  have ne : key.1 ≠ key.2 := fun eq => distinct (congrArg Prod.fst eq)
  have sub : pairRow key ⊆ gone := by
    intro v hv
    rcases List.mem_pair.mp hv with rfl | rfl <;> assumption
  have removed : 2 ≤ gone.length := (List.nodup_cons.mpr ⟨by simp [ne],by simp⟩ :
    (pairRow key).Nodup).length_le_of_subset sub
  have rowCount := partition.length_eq
  rw [List.length_append] at rowCount
  omega

private theorem false_value {key : Key} (distinct : key.1.1 ≠ key.2.1) (a : Nat → Bool) :
    (headFalse key a key.1.1 = !key.1.2) ∧ (headFalse key a key.2.1 = !key.2.2) := by
  simp [headFalse,Ne.symm distinct]

theorem head_eval_false {key : Key} (distinct : key.1.1 ≠ key.2.1) (a : Nat → Bool) :
    (pairRow key).eval (headFalse key a) = false := by
  obtain ⟨left,right⟩ := false_value distinct a
  simp [pairRow,Clause.eval_cons,Clause.eval_nil,Literal.eval,left,right]

theorem removed_eval {key : Key} {r : Clause Nat} (distinct : key.1.1 ≠ key.2.1)
    (plain : tautology r = false) (left : key.1 ∈ r) (right : key.2 ∈ r) (a : Nat → Bool) :
    (remove key r).eval a = true ↔ r.eval (headFalse key a) = true := by
  have support {l : Lit} (h : l ∈ remove key r) : l.1 ≠ key.1.1 ∧ l.1 ≠ key.2.1 := by
    obtain ⟨inR,filter⟩ := List.mem_filter.mp h
    have two : l ≠ key.1 ∧ l ≠ key.2 := by simpa only [bne_iff_ne,Bool.and_eq_true] using filter
    exact ⟨fun eq => two.1 (same_named_literal plain left inR eq),
      fun eq => two.2 (same_named_literal plain right inR eq)⟩
  obtain ⟨low,high⟩ := false_value distinct a
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,holds⟩
    obtain ⟨offL,offR⟩ := support hl
    exact ⟨l,(List.mem_filter.mp hl).1,by simpa [headFalse,offL,offR] using holds⟩
  · rintro ⟨l,hl,holds⟩
    have noL : l ≠ key.1 := by
      rintro rfl
      cases h : key.1.2 <;> simp [low,h] at holds
    have noR : l ≠ key.2 := by
      rintro rfl
      cases h : key.2.2 <;> simp [high,h] at holds
    have kept : l ∈ remove key r := List.mem_filter.mpr ⟨hl, by simp [noL,noR]⟩
    obtain ⟨offL,offR⟩ := support kept
    exact ⟨l,kept,by simpa [headFalse,offL,offR] using holds⟩

theorem width_three_iff_units {key : Key} (distinct : key.1.1 ≠ key.2.1) {P : Predicate}
    (independent : ∀ a, P (headFalse key a) ↔ P a) :
    (∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧
      ∀ a, g.eval a = true ↔ (pairRow key).eval a = true ∨ P a) ↔
      ∃ u : CNF Nat, (∀ r ∈ u, r.length ≤ 1) ∧ ∀ a, u.eval a = true ↔ P a := by
  constructor
  · rintro ⟨g,wide,same⟩
    let reduced := WidthSafe.strip g
    have shape (r : Clause Nat) (hr : r ∈ reduced) :
        r ∈ g ∧ tautology r = false ∧ key.1 ∈ r ∧ key.2 ∈ r := by
      obtain ⟨inG,flag⟩ := List.mem_filter.mp hr
      have plain : tautology r = false := by simpa using flag
      exact ⟨inG,plain,forced_guard_literal same inG plain (by simp [pairRow]),
        forced_guard_literal same inG plain (by simp [pairRow])⟩
    refine ⟨reduced.map (remove key),?_,?_⟩
    · intro r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨inG,_,l,m⟩ := shape s hs
      exact drop_length distinct (wide s inG) l m
    · intro a
      have eq : CNF.eval a (reduced.map (remove key)) = true ↔ reduced.eval (headFalse key a) = true := by
        simp only [CNF.eval_eq_true_iff,List.forall_mem_map]
        apply forall_congr'
        intro r
        apply imp_congr_right
        intro hr
        obtain ⟨_,plain,l,m⟩ := shape r hr
        exact removed_eval distinct plain l m a
      rw [eq,WidthSafe.strip_eval,same,head_eval_false distinct,independent]
      simp
  · rintro ⟨u,width,same⟩
    exact ⟨attach key u,attach_width width,fun a => (attach_eval key u a).trans (or_congr_right (same a))⟩

private theorem projects_independent (f : CNF Nat) {key : Key} {names : List Nat}
    (away : supportedAway key names) (a : Nat → Bool) :
    GuardedCoreProjection.Projects f names (headFalse key a) ↔ GuardedCoreProjection.Projects f names a := by
  have values (v : Nat) (hv : v ∈ names) : headFalse key a v = a v := by
    have l : v ≠ key.1.1 := fun eq => away.1 (eq ▸ hv)
    have r : v ≠ key.2.1 := fun eq => away.2 (eq ▸ hv)
    simp [headFalse,l,r]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro hv
  rw [values v hv]

theorem auxiliary_free_iff_scan {f : CNF Nat} {names : List Nat} {key : Key}
    (binary : ∀ r ∈ f, r.length ≤ 2) (apart : key.1.1 ≠ key.2.1)
    (away : supportedAway key names) :
    UnitProjection.test (GuardImplicationTable.build f) names = true ↔
      ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧
        ∀ a, g.eval a = true ↔ (pairRow key).eval a = true ∨ GuardedCoreProjection.Projects f names a := by
  exact (UnitProjection.test_iff_unit_projection binary names).trans
    (width_three_iff_units apart (projects_independent f away)).symm

theorem one_selector_suffices {f : CNF Nat} {names : List Nat} {key : Key} {x : Nat}
    (binary : ∀ r ∈ f, r.length ≤ 2) (retained : names ⊆ f.vars)
    (headFresh : ∀ l ∈ pairRow key, l.1 ≠ x) (tailFresh : x ∉ names) :
    ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a,
      WideAuxiliary.ExtendsBy g {x} a ↔ (pairRow key).eval a = true ∨ GuardedCoreProjection.Projects f names a := by
  let s := GuardPrivate.summary f names
  have thin : ∀ r ∈ s, r.length ≤ 2 := fun _ h => (GuardPrivate.summary_row h).1
  refine ⟨SharedChoice.commonEncode x (pairRow key) s,SharedChoice.commonEncode_width (le_rfl : 2 ≤ 2) thin,?_⟩
  intro a
  have away (r : Clause Nat) (used : r ∈ s) (l : Lit) (seen : l ∈ r) : l.1 ≠ x :=
    fun eq => tailFresh (eq ▸ (GuardPrivate.summary_row used).2 l seen)
  have eq := SharedChoice.commonEncode_exact x (pairRow key) s headFresh away a
  exact eq.trans ((SharedChoice.common_relation ..).trans (or_congr_right (GuardPrivate.summary_exact binary retained a)))

#print axioms attach_width
#print axioms width_three_iff_units
#print axioms auxiliary_free_iff_scan
#print axioms one_selector_suffices

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.WidthCriterion
