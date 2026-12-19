import ResidualLocalClauseRepairNative
import BinaryCoreBarrier
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.LocalClauseRepair.BinaryProjection

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open BoundaryStates (MajorityClosed PairTests extendFromPairTests)
open TwoTerminal (Names mem_local mem_outside)

set_option maxRecDepth 6200
set_option maxHeartbeats 1300000
attribute [local irreducible] build ProjectedPins.Shared.check

def words (q : Job) : CNF Nat := Probe.SupportClosure.LinearSeeds.assignments (scope q.2)

def family (q : Job) : Profiles := ((words q).map (nearby q).restrictList).dedup

def surface (q : Job) : Names := q.1.distinctVars.filter (fun v => !(scope q.2).contains v)

def phaseTables (q : Job) (ps : Profiles) : List Oracle :=
  ps.map (fun p => build (exteriorBinary q ++ p))

def learned (tables : List Oracle) (r : Clause Nat) : Bool :=
  tables.all (fun t => !ProjectedPins.Shared.check t (negations r))

def summaryWith (q : Job) (ps : Profiles) : CNF Nat :=
  (BinaryCoreSummary.catalog (surface q)).filter (learned (phaseTables q ps))

def summary (q : Job) : CNF Nat := summaryWith q (family q)

def exactWith (g : CNF Nat) (ps : Profiles) : Bool := !blocks (build g) 8 ps []

def exactCheck (q : Job) : Bool := exactWith (summary q) (family q)

def Allowed (q : Job) (a : Nat → Bool) : Prop :=
  (exteriorBinary q).eval a = true ∧ ∃ p ∈ family q, p.eval a = true

def WidthThree (q : Job) : Prop := ∀ r ∈ q.1, r.length ≤ 3

theorem family_budget (q : Job) : (family q).length ≤ 8 :=
  (List.dedup_sublist _).length_le.trans (by simp [words,Probe.SupportClosure.LinearSeeds.assignments_count])

theorem mem_family {q : Job} {p : CNF Nat} : p ∈ family q ↔
    ∃ w ∈ words q, (nearby q).restrictList w = p := by
  simp only [family,List.mem_dedup,List.mem_map]

theorem family_thin {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {p : CNF Nat} (used : p ∈ family q) : ∀ r ∈ p, r.length ≤ 2 := by
  obtain ⟨w,seen,rfl⟩ := mem_family.mp used
  exact nearby_binary short (assignment_scope three seen)

private theorem exterior_thin {q : Job} : ∀ r ∈ exteriorBinary q, r.length ≤ 2 :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

theorem mem_surface (q : Job) (v : Nat) :
    v ∈ surface q ↔ v ∈ q.1.vars ∧ v ∉ scope q.2 := by
  simp [surface,CNF.mem_distinctVars]

private theorem exterior_surface {q : Job} {v : Nat} (hv : v ∈ (exteriorBinary q).vars) :
    v ∈ surface q := by
  obtain ⟨r,pos,b,lit⟩ := CNF.mem_vars.mp hv
  have data := mem_outside.mp (List.mem_filter.mp pos).1
  exact (mem_surface q v).mpr ⟨CNF.mem_vars.mpr ⟨r,data.1,b,lit⟩,data.2 (v,b) lit⟩

theorem family_surface {q : Job} (three : q.2.length = 3)
    {p : CNF Nat} (used : p ∈ family q) {v : Nat} (hv : v ∈ p.vars) : v ∈ surface q := by
  obtain ⟨w,seen,rfl⟩ := mem_family.mp used
  have sub := CNF.vars_restrictList_subset (nearby q) w (List.mem_toFinset.mpr hv)
  obtain ⟨inside,away⟩ := Finset.mem_sdiff.mp sub
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp inside)
  refine (mem_surface q v).mpr ⟨CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,b,lit⟩,?_⟩
  have names := assignment_scope three seen
  simpa only [names,List.mem_toFinset] using away

theorem allowed_congr {q : Job} (three : q.2.length = 3) {a b : Nat → Bool}
    (same : ∀ v ∈ surface q, a v = b v) : Allowed q a ↔ Allowed q b := by
  unfold Allowed
  rw [CNF.eval_congr (fun v hv => same v (exterior_surface hv))]
  apply and_congr_right
  intro _
  refine exists_congr fun p => and_congr_right fun used => ?_
  rw [CNF.eval_congr (fun v hv => same v (family_surface three used hv))]

theorem learned_exact {q : Job} (three : q.2.length = 3) (short : WidthThree q) (r : Clause Nat) :
    learned (phaseTables q (family q)) r = true ↔ ∀ a, Allowed q a → r.eval a = true := by
  have tests (p : CNF Nat) (used : p ∈ family q) :
      ProjectedPins.Shared.check (build (exteriorBinary q ++ p)) (negations r) = true ↔
        ∃ a : Nat → Bool, (exteriorBinary q).eval a = true ∧ p.eval a = true ∧ r.eval a = false := by
    have thin : ∀ s ∈ exteriorBinary q ++ p, s.length ≤ 2 := fun s hs =>
      (List.mem_append.mp hs).elim (exterior_thin s) (family_thin three short used s)
    rw [GuardedPrivateEnvelope.pins_exact thin]
    apply exists_congr
    intro a
    change (exteriorBinary q ++ p).eval a = true ∧ pinned (negations r) a ↔ _
    rw [CNF.eval_append,Bool.and_eq_true_iff,negations_exact,and_assoc]
  simp only [learned,phaseTables,List.all_eq_true,List.forall_mem_map,Bool.not_eq_true']
  constructor
  · rintro all a ⟨guard,p,used,model⟩
    exact Bool.eq_true_of_not_eq_false (fun off =>
      Bool.false_ne_true ((all p used).symm.trans ((tests p used).mpr ⟨a,guard,model,off⟩)))
  · intro correct p used
    apply Bool.eq_false_of_not_eq_true
    intro hit
    obtain ⟨a,guard,model,off⟩ := (tests p used).mp hit
    exact Bool.false_ne_true (off.symm.trans (correct a ⟨guard,p,used,model⟩))

theorem summary_width (q : Job) {r : Clause Nat} (used : r ∈ summary q) : r.length ≤ 2 :=
  ((BinaryCoreSummary.catalog_spec ..).mp (List.mem_filter.mp used).1).1

theorem summary_includes_entailed {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {r : Clause Nat} (small : r.length ≤ 2) (onSurface : ∀ l ∈ r, l.1 ∈ surface q)
    (forced : ∀ a, Allowed q a → r.eval a = true) : r ∈ summary q :=
  List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec ..).mpr ⟨small,onSurface⟩,
    (learned_exact three short r).mpr forced⟩

theorem summary_sound {q : Job} (three : q.2.length = 3) (short : WidthThree q) {a : Nat → Bool}
    (model : Allowed q a) : (summary q).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (learned_exact three short r).mp (List.mem_filter.mp hr).2 a model

theorem summary_ext {q : Job} (three : q.2.length = 3) (short : WidthThree q) {a : Nat → Bool}
    (model : (summary q).eval a = true) : (exteriorBinary q).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  apply (CNF.eval_eq_true_iff ..).mp model r
  apply summary_includes_entailed three short (exterior_thin r hr)
  · intro l used
    exact exterior_surface (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using used⟩)
  · exact fun b valid => (CNF.eval_eq_true_iff ..).mp valid.1 r hr

theorem exactCheck_iff {q : Job} (three : q.2.length = 3) (short : WidthThree q) :
    exactCheck q = true ↔ ∀ a, (summary q).eval a = true ↔ Allowed q a := by
  have obstruct := blocks_exact (fun _ hr => summary_width q hr) (family_budget q) ([] : Clause Nat)
  simp only [exactCheck,exactWith,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ blocks (build (summary q)) 8 (family q) [] = true) ↔ _
  rw [not_congr obstruct]
  constructor
  · intro clean a
    refine ⟨fun valid => ⟨summary_ext three short valid,?_⟩,summary_sound three short⟩
    by_contra! absent
    exact clean ⟨a,valid,fun _ h => (List.not_mem_nil h).elim,
      fun p used => Bool.eq_false_of_not_eq_true (absent p used)⟩
  · rintro agree ⟨a,model,_,off⟩
    obtain ⟨_,p,used,yes⟩ := (agree a).mp model
    exact Bool.false_ne_true ((off p used).symm.trans yes)

private theorem flip_twice (pins : Clause Nat) : negations (negations pins) = pins := by
  induction pins with
  | nil => rfl
  | cons l rest ih =>
    have same : l.negate.negate = l := by rcases l with ⟨v,b⟩; cases b <;> rfl
    change l.negate.negate :: negations (negations rest) = l :: rest
    rw [same,ih]

theorem exactCheck_iff_majority {q : Job} (three : q.2.length = 3) (short : WidthThree q) :
    exactCheck q = true ↔ MajorityClosed (Allowed q) := by
  constructor
  · intro certified a b c ha hb hc
    apply ((exactCheck_iff three short).mp certified _).mp
    exact BinaryCoreSummary.widthTwo_majority _ (fun _ hr => summary_width q hr) a b c
      (summary_sound three short ha) (summary_sound three short hb) (summary_sound three short hc)
  · intro majorityClosed
    apply (exactCheck_iff three short).mpr
    intro a
    refine ⟨fun model => ?_,summary_sound three short⟩
    let initial := (surface q).map (fun v => (v,a v))
    have targets (l : Literal Nat) (used : l ∈ initial) : l.1 ∈ surface q ∧ a l.1 = l.2 := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact ⟨hv,rfl⟩
    have compatible : PairTests (Allowed q) initial := by
      intro pins small sub
      by_contra missing
      let r := negations pins
      have width : r.length ≤ 2 := by simpa [r,negations] using small
      have onSurface : ∀ l ∈ r, l.1 ∈ surface q := by
        intro l hl
        obtain ⟨t,used,rfl⟩ := List.mem_map.mp hl
        exact (targets t (sub t used)).1
      have forced : ∀ b, Allowed q b → r.eval b = true := by
        intro b valid
        apply Bool.eq_true_of_not_eq_false
        intro off
        have values := (negations_exact r b).mpr off
        rw [show negations r = pins from flip_twice pins] at values
        exact missing ⟨b,valid,values⟩
      have included := summary_includes_entailed three short width onSurface forced
      have yes := (CNF.eval_eq_true_iff ..).mp model r included
      have no : r.eval a = false := (negations_exact ..).mp (by
        rw [show negations r = pins from flip_twice pins]
        exact fun l used => (targets l (sub l used)).2)
      exact Bool.false_ne_true (no.symm.trans yes)
    obtain ⟨b,valid,values⟩ := extendFromPairTests _ majorityClosed initial compatible
    exact (allowed_congr three (fun v hv => values (v,a v) (List.mem_map_of_mem hv))).mp valid

theorem failed_no_binary_projection {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    (fails : exactCheck q = false) {f : CNF Nat} (thin : ∀ r ∈ f, r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects f (surface q) a ↔ Allowed q a := by
  intro eq
  have closed : MajorityClosed (Allowed q) := by
    intro a b c ha hb hc
    exact (eq _).mp (BinaryCoreSummary.projected_majority f _ thin a b c
      ((eq a).mpr ha) ((eq b).mpr hb) ((eq c).mpr hc))
  exact Bool.false_ne_true (fails.symm.trans ((exactCheck_iff_majority three short).mpr closed))

end CanonicalResidual.LocalClauseRepair.BinaryProjection
