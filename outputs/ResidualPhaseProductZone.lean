import ResidualPhaseSharedProductDecision
import ResidualPhaseComponentDiscover

namespace CanonicalResidual.ProjectionWidth.ProductZone

open Cslib.Logic.PL
open Unate (Phases clause_failed)
open SharedProduct (Prepared short)

abbrev Entry := List Nat × Phases
abbrev Board := List Entry

def slice (d : Prepared) (s : List Nat) : Entry :=
  (s,(TwoTerminal.localRows d.1 s,TwoTerminal.localRows d.2.1 s))

def board (d : Prepared) : Board := (Component.zones (short d)).map (slice d)

def formula (e : Entry) : CNF Nat := e.2.1 ++ e.2.2

def localTarget (e : Entry) (r : Clause Nat) : Clause Nat :=
  r.filter (fun l => e.1.contains l.1)

def entryFor (es : Board) (l : Literal Nat) : Entry :=
  (es.find? (fun e => e.1.contains l.1)).getD ([],([],[]))

def affected (es : Board) (r : Clause Nat) : Board :=
  ((r.map (entryFor es)).filter (fun e => !e.1.isEmpty)).dedup

theorem affected_count (es : Board) (r : Clause Nat) : (affected es r).length ≤ r.length := by
  unfold affected
  exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans (List.length_map ..).le)

private theorem zone_origin {f : CNF Nat} {s : List Nat} (h : s ∈ Component.zones f) :
    ∃ v ∈ f.distinctVars, Component.zone f (Component.links f) v = s :=
  List.mem_map.mp (List.mem_dedup.mp h)

theorem zones_same {f : CNF Nat} {s t : List Nat} (hs : s ∈ Component.zones f)
    (ht : t ∈ Component.zones f) {x : Nat} (xs : x ∈ s) (xt : x ∈ t) : s = t := by
  obtain ⟨u,_,rfl⟩ := zone_origin hs
  obtain ⟨v,_,rfl⟩ := zone_origin ht
  exact Component.zone_eq_on_overlap xs xt

theorem zone_scope {f : CNF Nat} {s : List Nat} (hs : s ∈ Component.zones f)
    {r : Clause Nat} (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ r) (here : l.1 ∈ s) :
    ∀ m ∈ r, m.1 ∈ s := by
  obtain ⟨v,_,rfl⟩ := zone_origin hs
  exact fun m hm => Component.zone_holds_row hr hl hm here

theorem zone_member {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) :
    ∃ s ∈ Component.zones f, l.1 ∈ s := by
  have here : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  exact ⟨_,Component.zone_in_zones here,Component.zone_seed here⟩

theorem entries_same {d : Prepared} {e t : Entry} (he : e ∈ board d) (ht : t ∈ board d)
    {x : Nat} (h1 : x ∈ e.1) (h2 : x ∈ t.1) : e = t := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show e ∈ (Component.zones (short d)).map _ from he)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (show t ∈ (Component.zones (short d)).map _ from ht)
  exact congrArg (slice d) (zones_same hs hz h1 h2)

theorem entry_scope {d : Prepared} {e : Entry} (he : e ∈ board d) :
    e.1 ⊆ (short d).distinctVars := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show e ∈ (Component.zones (short d)).map _ from he)
  obtain ⟨v,_,rfl⟩ := zone_origin hs
  exact fun _ h => (Component.zone_mem.mp h).1

theorem affected_spec {d : Prepared} {r : Clause Nat} {e : Entry} :
    e ∈ affected (board d) r ↔ e ∈ board d ∧ ∃ l ∈ r, l.1 ∈ e.1 := by
  constructor
  · intro h
    obtain ⟨fromMap,notEmpty⟩ := List.mem_filter.mp (List.mem_dedup.mp h)
    obtain ⟨l,hl,hit⟩ := List.mem_map.mp fromMap
    unfold entryFor at hit
    cases hf : (board d).find? (fun e => e.1.contains l.1) with
    | none =>
      rw [hf] at hit
      have empty : e.1 = [] := (congrArg Prod.fst hit).symm
      simp [empty] at notEmpty
    | some picked =>
      rw [hf] at hit
      have eq : picked = e := hit
      have test := List.find?_some hf
      exact ⟨eq ▸ List.mem_of_find?_eq_some hf, l,hl,
        eq ▸ List.contains_iff_mem.mp (show picked.1.contains l.1 = true from test)⟩
  · rintro ⟨he,l,hl,h⟩
    have find : entryFor (board d) l = e := by
      unfold entryFor
      cases hf : (board d).find? (fun e => e.1.contains l.1) with
      | none =>
        exact ((List.find?_eq_none.mp hf) e he (List.contains_iff_mem.mpr h)).elim
      | some picked =>
        have test := List.find?_some hf
        exact entries_same (List.mem_of_find?_eq_some hf) he
          (List.contains_iff_mem.mp (show picked.1.contains l.1 = true from test)) h
    apply List.mem_dedup.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨l,hl,find⟩,?_⟩
    cases hns : e.1 with
    | nil => simp [hns] at h
    | cons v tail => simp

theorem mem_localTarget {e : Entry} {r : Clause Nat} {l : Literal Nat} :
    l ∈ localTarget e r ↔ l ∈ r ∧ l.1 ∈ e.1 := by
  simp only [localTarget,List.mem_filter,List.contains_iff_mem]

theorem mem_formula {d : Prepared} {s : List Nat} {r : Clause Nat} :
    r ∈ formula (slice d s) ↔ r ∈ short d ∧ ∃ l ∈ r, l.1 ∈ s := by
  simp only [formula,slice,short,List.mem_append,TwoTerminal.mem_local]
  constructor
  · rintro (⟨hl,h⟩ | ⟨hr,h⟩)
    · exact ⟨.inl hl,h⟩
    · exact ⟨.inr hr,h⟩
  · rintro ⟨h | h,hit⟩
    · exact .inl ⟨h,hit⟩
    · exact .inr ⟨h,hit⟩

theorem local_model {d : Prepared} {a : Nat → Bool} (ha : (short d).eval a = true)
    (s : List Nat) : (formula (slice d s)).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp ha r (mem_formula.mp hr).1)

theorem local_binary {d : Prepared} (shape : ∀ r ∈ d.1, r.length ≤ 2) {e : Entry} (he : e ∈ board d) :
    ∀ r ∈ e.2.1, r.length ≤ 2 := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show e ∈ (Component.zones (short d)).map _ from he)
  exact fun r hr => shape r (TwoTerminal.mem_local.mp hr).1

def Counter (f : CNF Nat) (r : Clause Nat) : Prop :=
  ∃ a, f.eval a = true ∧ r.eval a = false

theorem not_counter {f : CNF Nat} {r : Clause Nat} :
    (¬ Counter f r) ↔ ∀ a, f.eval a = true → r.eval a = true := by
  constructor
  · intro no a ha
    exact Bool.eq_true_of_not_eq_false (fun h => no ⟨a,ha,h⟩)
  · rintro all ⟨a,ha,h⟩
    exact Bool.false_ne_true (h.symm.trans (all a ha))

theorem local_counter_of_global {d : Prepared} {r : Clause Nat} (h : Counter (short d) r)
    {e : Entry} (he : e ∈ board d) : Counter (formula e) (localTarget e r) := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp (show e ∈ (Component.zones (short d)).map _ from he)
  obtain ⟨a,good,bad⟩ := h
  exact ⟨a,local_model good s,clause_failed.mpr (fun l hl => clause_failed.mp bad l (mem_localTarget.mp hl).1)⟩

private theorem default_fails {r : Clause Nat} (ok : Unate.consistent r = true) :
    r.eval (fun v => r.contains (v,false)) = false := by
  apply clause_failed.mpr
  rintro ⟨v,b⟩ used
  cases b
  · simp [Literal.eval,used]
  · have no := (Unate.consistent_spec r).mp ok (v,true) used
    simp [Unate.flip] at no
    simp [Literal.eval,no]

theorem consistent_of_counter {f : CNF Nat} {r : Clause Nat} (h : Counter f r) :
    Unate.consistent r = true := by
  obtain ⟨a,_,bad⟩ := h
  apply (Unate.consistent_spec r).mpr
  intro l hl flip
  have both := clause_failed.mp bad (Unate.flip l) flip
  simp [Unate.eval_flip,clause_failed.mp bad l hl] at both

/-- A falsification of the target is assembled from the uniquely supported local
    falsifications. Target names absent from the base formula are set independently. -/
theorem glue_counter {d : Prepared} {r : Clause Nat} (h : [] ∉ short d)
    (ok : Unate.consistent r = true)
    (all : ∀ e ∈ board d, Counter (formula e) (localTarget e r)) : Counter (short d) r := by
  classical
  let f := short d
  let zs := Component.zones f
  have models (s : List Nat) (hs : s ∈ zs) :
      Counter (formula (slice d s)) (localTarget (slice d s) r) :=
    all _ (List.mem_map_of_mem hs)
  let pick (s : List Nat) : Nat → Bool :=
    if hs : s ∈ zs then Classical.choose (models s hs) else fun _ => false
  have pick_spec (s : List Nat) (hs : s ∈ zs) :
      (formula (slice d s)).eval (pick s) = true ∧ (localTarget (slice d s) r).eval (pick s) = false := by
    simpa only [pick,dite_eq_left hs] using Classical.choose_spec (models s hs)
  let a (v : Nat) : Bool :=
    if live : ∃ s ∈ zs, v ∈ s then pick (Classical.choose live) v else r.contains (v,false)
  have agree (s : List Nat) (hs : s ∈ zs) (v : Nat) (hv : v ∈ s) : a v = pick s v := by
    have has : ∃ t ∈ zs, v ∈ t := ⟨s,hs,hv⟩
    have hit := Classical.choose_spec has
    simp only [a,dite_eq_left has,zones_same hit.1 hs hit.2 hv]
  refine ⟨a,?_,?_⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have live : c ≠ [] := fun eq => h (eq ▸ hc)
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil c live
    obtain ⟨s,hs,inside⟩ := zone_member hc hl
    have pass := (CNF.eval_eq_true_iff ..).mp (pick_spec s hs).1 c
      (mem_formula.mpr ⟨hc,l,hl,inside⟩)
    obtain ⟨m,hm,valid⟩ := (Clause.eval_eq_true_iff ..).mp pass
    exact (Clause.eval_eq_true_iff ..).mpr
      ⟨m,hm,by simpa only [agree s hs m.1 (zone_scope hs hc hl inside m hm)] using valid⟩
  · apply clause_failed.mpr
    intro l hl
    by_cases seen : ∃ s ∈ zs, l.1 ∈ s
    · obtain ⟨s,hs,hit⟩ := seen
      have bad := clause_failed.mp (pick_spec s hs).2 l (mem_localTarget.mpr ⟨hl,hit⟩)
      change (a l.1 == l.2) = false
      rw [agree s hs l.1 hit]
      exact bad
    · have bad := clause_failed.mp (default_fails ok) l hl
      simpa only [Literal.eval,a,dite_eq_right seen] using bad

theorem counter_iff_affected {d : Prepared} (sat : (short d).Satisfiable)
    {r : Clause Nat} (ok : Unate.consistent r = true) :
    Counter (short d) r ↔ ∀ e ∈ affected (board d) r, Counter (formula e) (localTarget e r) := by
  refine ⟨fun global _ he => local_counter_of_global global (affected_spec.mp he).1,?_⟩
  intro each
  obtain ⟨a,ha⟩ := sat
  have noEmpty : [] ∉ short d :=
    fun h => Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp ha [] h)
  apply glue_counter noEmpty ok
  intro e he
  by_cases live : e ∈ affected (board d) r
  · exact each e live
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show e ∈ (Component.zones (short d)).map _ from he)
    refine ⟨a,local_model ha s,clause_failed.mpr (fun l hl => ?_)⟩
    exact (live (affected_spec.mpr ⟨he,l,(mem_localTarget.mp hl).1,(mem_localTarget.mp hl).2⟩)).elim

theorem four_checks {p : Phases} (h : Implicate.Binary p)
    {r : Clause Nat} (hr : r ∈ (SharedProduct.prepare (Implicate.pair p)).2.2) :
    (affected (board (SharedProduct.prepare (Implicate.pair p))) r).length ≤ 4 := by
  apply (affected_count _ _).trans
  obtain ⟨l,hl,t,ht,rfl⟩ := SharedProduct.in_products.mp (List.mem_filter.mp hr).1
  have first := (Implicate.pair_width h false l (SharedProduct.in_separate_left.mp hl).1).1
  have second := (Implicate.pair_width h true t (SharedProduct.in_separate_right.mp ht).1).1
  exact (List.dedup_sublist _).length_le.trans (by simp only [List.length_append]; omega)

end CanonicalResidual.ProjectionWidth.ProductZone

#print axioms CanonicalResidual.ProjectionWidth.ProductZone.affected_spec
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.glue_counter
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.counter_iff_affected
#print axioms CanonicalResidual.ProjectionWidth.ProductZone.four_checks
