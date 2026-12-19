import ModThreeMixedDemandSupport

/-! A demand can be removed when another demand determines its unique
compatible option. Retain the dependence as binary implications. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFunction

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open ExclusiveChoice (Scope Demands Hits labels)
open DemandSupport (compatible compatible_exact)
open Relative.Feedback (absorb)

set_option maxHeartbeats 3850000
set_option maxRecDepth 18000

def neighbors (o : Oracle) (ys : Scope) (i : Nat) : Scope :=
  (ys.filter (compatible o i)).dedup

theorem mem_neighbors {o : Oracle} {ys : Scope} {i j : Nat} :
    j ∈ neighbors o ys i ↔ j ∈ ys ∧ compatible o i j = true := by
  simp only [neighbors,List.mem_dedup,List.mem_filter]

def arm (i : Nat) (js : Scope) : Clause Nat := (i,false) :: js.map (fun j => (j,true))

def arms (o : Oracle) (xs ys : Scope) : CNF Nat :=
  xs.map fun i => arm i (neighbors o ys i)

def plan (o : Oracle) (xs ys : Scope) : Option (CNF Nat) :=
  let cs := arms o xs ys
  if cs.all ExclusiveRows.short then some cs else none

theorem arm_eval (i : Nat) (js : Scope) (a : Nat → Bool) :
    (arm i js).eval a = true ↔ a i = false ∨ Hits js a := by
  change (Literal.eval a (i,false) || (ExclusiveRows.positive js).eval a) = true ↔ _
  simp only [Bool.or_eq_true,Literal.eval_eq_true_iff, DemandSupport.positive_exact]

theorem arms_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (xs ys : Scope)
    (a : Nat → Bool) (ha : g.eval a = true) (source : Hits xs a) :
    (arms (GuardImplicationTable.build g) xs ys).eval a = true ↔ Hits ys a := by
  rw [arms,CNF.eval_map_eq_true_iff]
  constructor
  · intro every
    obtain ⟨i,hi,on⟩ := source
    obtain ⟨j,hj,yes⟩ := ((arm_eval i _ a).mp (every i hi)).resolve_left (by simp [on])
    exact ⟨j,(mem_neighbors.mp hj).1,yes⟩
  · rintro ⟨j,hj,on⟩ i hi
    apply (arm_eval i _ a).mpr
    cases active : a i
    · exact Or.inl rfl
    · exact Or.inr ⟨j,mem_neighbors.mpr ⟨hj,(compatible_exact thin i j).mpr ⟨a,ha,active,on⟩⟩,on⟩

theorem plan_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) {xs ys : Scope} {cs : CNF Nat}
    (accepted : plan (GuardImplicationTable.build g) xs ys = some cs) (a : Nat → Bool)
    (ha : g.eval a = true) (source : Hits xs a) :
    cs.eval a = true ↔ Hits ys a := by
  unfold plan at accepted
  dsimp only at accepted
  split at accepted
  · obtain rfl := (Option.some.inj accepted).symm
    exact arms_exact thin xs ys a ha source
  · contradiction

theorem plan_width_iff {o : Oracle} {xs ys : Scope} :
    (plan o xs ys).isSome = true ↔ ∀ i ∈ xs,(neighbors o ys i).length ≤ 1 := by
  have checked : (arms o xs ys).all ExclusiveRows.short = true ↔
      ∀ i ∈ xs,(neighbors o ys i).length ≤ 1 := by
    simp only [arms,List.all_map,List.all_eq_true,Function.comp_apply,ExclusiveRows.short,
      decide_eq_true_eq,arm,List.length_cons,List.length_map]
    exact forall₂_congr fun _ _ => by omega
  by_cases h : (arms o xs ys).all ExclusiveRows.short = true
  · simp only [plan,h,ite_true,Option.isSome_some,true_iff]
    exact checked.mp h
  · simp only [plan,h,Bool.false_eq_true,ite_false,Option.isSome_none,false_iff]
    exact fun small => h (checked.mpr small)

theorem plan_scope {o : Oracle} {xs ys : Scope} {cs : CNF Nat} (hit : plan o xs ys = some cs)
    {d : Clause Nat} (hd : d ∈ cs) :
    d.length ≤ 2 ∧ ∀ l ∈ d,l.1 ∈ xs ∨ l.1 ∈ ys := by
  unfold plan at hit
  dsimp only at hit
  split at hit
  · rename_i checked
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨of_decide_eq_true (List.all_eq_true.mp checked d hd),?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    intro l hl
    rcases List.mem_cons.mp hl with rfl | tail
    · exact Or.inl hi
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tail
      exact Or.inr (mem_neighbors.mp hj).1
  · contradiction

abbrev Board := CNF Nat × CNF Nat
abbrev State := CNF Nat × Demands
abbrev Ticket := Scope × CNF Nat

def setup (g : CNF Nat) (ds : Demands) : Board := (BinaryCoreSummary.catalog (labels ds),g)

def context (p : Board) (s : State) : CNF Nat := p.2 ++ s.1

def pairs (ds : Demands) : List (Scope × Scope) := ds.flatMap fun xs => ds.map (xs,·)

theorem mem_pairs {ds : Demands} {xs ys : Scope} : (xs,ys) ∈ pairs ds ↔ xs ∈ ds ∧ ys ∈ ds := by
  simp only [pairs,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,v,hv,rfl,rfl⟩
    exact ⟨hu,hv⟩
  · rintro ⟨hx,hy⟩
    exact ⟨xs,hx,ys,hy,rfl,rfl⟩

def proposal (o : Oracle) (xs ys : Scope) : Option Ticket :=
  if xs == ys then none else (plan o xs ys).map (ys,·)

def select (p : Board) (s : State) : Option Ticket :=
  let o := GuardImplicationTable.build (context p s)
  (pairs s.2).findSome? fun (xs,ys) => proposal o xs ys

theorem select_spec {p : Board} {s : State} {ys : Scope} {cs : CNF Nat}
    (hit : select p s = some (ys,cs)) :
    ys ∈ s.2 ∧ ∃ xs ∈ s.2,xs ≠ ys ∧ plan (GuardImplicationTable.build (context p s)) xs ys = some cs := by
  unfold select at hit
  obtain ⟨_,⟨x,y⟩,_,eq,pick,_⟩ := List.findSome?_eq_some_iff.mp hit
  have appears : (x,y) ∈ pairs s.2 := by
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hx,hy⟩ := mem_pairs.mp appears
  change proposal (GuardImplicationTable.build (context p s)) x y = some (ys,cs) at pick
  unfold proposal at pick
  split at pick
  · contradiction
  · rename_i different
    obtain ⟨result,found,same⟩ := Option.map_eq_some_iff.mp pick
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨hy,x,hx,fun eq => different (beq_iff_eq.mpr eq),found⟩

theorem select_finds {p : Board} {s : State} {xs ys : Scope} {cs : CNF Nat}
    (hx : xs ∈ s.2) (hy : ys ∈ s.2) (ne : xs ≠ ys)
    (hit : plan (GuardImplicationTable.build (context p s)) xs ys = some cs) :
    (select p s).isSome = true := by
  apply List.findSome?_isSome_iff.mpr
  refine ⟨(xs,ys),mem_pairs.mpr ⟨hx,hy⟩,?_⟩
  simp [proposal,ne,hit]

def discard (d : Scope) (ds : Demands) : Demands := ds.filter (· != d)

theorem mem_discard {d xs : Scope} {ds : Demands} : xs ∈ discard d ds ↔ xs ∈ ds ∧ xs ≠ d := by
  simp [discard,List.mem_filter]

def install (p : Board) (s : State) (t : Ticket) : State :=
  (absorb p.1 s.1 t.2,discard t.1 s.2)

def step (p : Board) (s : State) : State := (select p s).elim s (install p s)

def close (p : Board) (ds : Demands) : State := (step p)^[ds.length] ([],ds)

theorem step_shape (p : Board) (s : State) (bounded : s.1.Sublist p.1) :
    (step p s).1.Sublist p.1 ∧ (step p s).2.Sublist s.2 := by
  unfold step
  cases select p s with
  | none => exact ⟨bounded,List.Sublist.refl _⟩
  | some t => exact ⟨List.filter_sublist,List.filter_sublist⟩

theorem round_shape (p : Board) (ds : Demands) (n : Nat) :
    ((step p)^[n] ([],ds)).1.Sublist p.1 ∧ ((step p)^[n] ([],ds)).2.Sublist ds := by
  induction n with
  | zero => exact ⟨List.nil_sublist _,List.Sublist.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step_shape p _ ih.1).1,(step_shape p _ ih.1).2.trans ih.2⟩

theorem strict_or_fixed (p : Board) (s : State) : (step p s).2.length < s.2.length ∨ step p s = s := by
  unfold step
  cases picked : select p s with
  | none => exact Or.inr rfl
  | some t =>
    obtain ⟨d,cs⟩ := t
    apply Or.inl
    change (discard d s.2).length < s.2.length
    exact List.length_filter_lt_length_iff_exists.mpr ⟨d,(select_spec picked).1,by simp⟩

theorem fixed_after (p : Board) (s : State) (n : Nat) (bound : s.2.length ≤ n) :
    step p ((step p)^[n] s) = (step p)^[n] s := by
  induction n generalizing s with
  | zero =>
    rcases strict_or_fixed p s with smaller | fixed
    · omega
    · exact fixed
  | succ n ih =>
    rcases strict_or_fixed p s with smaller | fixed
    · rw [Function.iterate_succ_apply]
      exact ih (step p s) (by omega)
    · rw [Function.iterate_fixed fixed]
      exact fixed

theorem close_fixed (p : Board) (ds : Demands) : step p (close p ds) = close p ds :=
  fixed_after p ([],ds) ds.length le_rfl

theorem fixed_refuses {p : Board} {s : State} (fixed : step p s = s)
    {xs ys : Scope} (hx : xs ∈ s.2) (hy : ys ∈ s.2) (ne : xs ≠ ys) :
    plan (GuardImplicationTable.build (context p s)) xs ys = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro cs hit
  have selected := select_finds hx hy ne hit
  cases pick : select p s with
  | none => simp [pick] at selected
  | some t =>
    obtain ⟨d,cs⟩ := t
    have hd := (select_spec pick).1
    have removed : d ∈ (step p s).2 := by rw [fixed]; exact hd
    change d ∈ (select p s |>.elim s (install p s)).2 at removed
    rw [pick] at removed
    exact (mem_discard.mp removed).2 rfl

def Models (p : Board) (s : State) (a : Nat → Bool) : Prop :=
  (context p s).eval a = true ∧ ∀ ds ∈ s.2,Hits ds a

theorem context_width {g : CNF Nat} {ds : Demands} {s : State}
    (thin : ∀ d ∈ g,d.length ≤ 2) (sub : s.1.Sublist (setup g ds).1) :
    ∀ d ∈ context (setup g ds) s,d.length ≤ 2 := by
  intro d seen
  rcases List.mem_append.mp seen with original | stored
  · exact thin d original
  · exact ((BinaryCoreSummary.catalog_spec _ _).mp (sub.subset stored)).1

private theorem context_install {p : Board} {s : State} {t : Ticket}
    (old : s.1 ⊆ p.1) (fresh : t.2 ⊆ p.1) (a : Nat → Bool) :
    (context p (install p s t)).eval a = true ↔ (context p s).eval a = true ∧ t.2.eval a = true := by
  have mem {d : Clause Nat} : d ∈ absorb p.1 s.1 t.2 ↔ d ∈ s.1 ∨ d ∈ t.2 := by
    simp only [absorb,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨h.elim (fun h => old h) (fun h => fresh h),h⟩⟩
  have equate : (absorb p.1 s.1 t.2).eval a = true ↔ (s.1 ++ t.2).eval a = true := by
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    exact forall_congr' (fun _ => imp_congr (mem.trans List.mem_append.symm) Iff.rfl)
  simp only [context,install,CNF.eval_append,Bool.and_eq_true,equate,CNF.eval_append,and_assoc]

theorem step_exact {g : CNF Nat} {ds : Demands} {s : State} (thin : ∀ d ∈ g,d.length ≤ 2)
    (stored : s.1.Sublist (setup g ds).1) (waiting : s.2.Sublist ds) (a : Nat → Bool) :
    Models (setup g ds) (step (setup g ds) s) a ↔ Models (setup g ds) s a := by
  let p := setup g ds
  unfold step
  cases pick : select p s with
  | none => rfl
  | some t =>
    obtain ⟨ys,cs⟩ := t
    obtain ⟨hy,xs,hx,different,planHit⟩ := select_spec pick
    have names : cs ⊆ p.1 := by
      intro d hd
      obtain ⟨small,within⟩ := plan_scope planHit hd
      apply (BinaryCoreSummary.catalog_spec _ _).mpr
      refine ⟨small,fun l hl => ?_⟩
      rcases within l hl with left | right
      · exact ExclusiveChoice.mem_labels.mpr ⟨xs,waiting.subset hx,left⟩
      · exact ExclusiveChoice.mem_labels.mpr ⟨ys,waiting.subset hy,right⟩
    have preserve := context_install (t := (ys,cs)) stored.subset names a
    have source_kept : xs ∈ discard ys s.2 := mem_discard.mpr ⟨hx,different⟩
    have binary := context_width thin stored
    change Models p (install p s (ys,cs)) a ↔ Models p s a
    constructor
    · rintro ⟨frame,kept⟩
      obtain ⟨old,added⟩ := preserve.mp frame
      have target := (plan_exact binary planHit a old (kept xs source_kept)).mp added
      refine ⟨old,fun zs hz => ?_⟩
      by_cases eq : zs = ys
      · rwa [eq]
      · exact kept zs (mem_discard.mpr ⟨hz,eq⟩)
    · rintro ⟨old,all⟩
      have clauses := (plan_exact binary planHit a old (all xs hx)).mpr (all ys hy)
      exact ⟨preserve.mpr ⟨old,clauses⟩,fun zs hz => all zs (mem_discard.mp hz).1⟩

theorem round_exact {g : CNF Nat} (thin : ∀ d ∈ g,d.length ≤ 2) (ds : Demands) (n : Nat) (a : Nat → Bool) :
    Models (setup g ds) ((step (setup g ds))^[n] ([],ds)) a ↔ g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a := by
  induction n with
  | zero => simp [Models,context,setup]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨stored,waiting⟩ := round_shape (setup g ds) ds n
    exact (step_exact thin stored waiting a).trans ih

def settleClosed (g : CNF Nat) (ds : Demands) : Option Bool :=
  let p := setup g ds
  let s := close p ds
  DemandSupport.settle (context p s) s.2

theorem settleClosed_exact {g : CNF Nat} {ds : Demands} {b : Bool} (thin : ∀ d ∈ g,d.length ≤ 2)
    (hit : settleClosed g ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a := by
  have stored := (round_shape (setup g ds) ds ds.length).1
  exact (DemandSupport.settle_exact (context_width thin stored) hit).trans
    (exists_congr fun a => round_exact thin ds ds.length a)

def settle (g : CNF Nat) (ds : Demands) : Option Bool :=
  settleClosed g (DemandSupport.close (GuardImplicationTable.build g) ds)

theorem settle_exact {g : CNF Nat} {ds : Demands} {b : Bool} (thin : ∀ d ∈ g,d.length ≤ 2)
    (hit : settle g ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,g.eval a = true ∧ ∀ xs ∈ ds,Hits xs a :=
  (settleClosed_exact thin hit).trans (exists_congr fun a =>
    and_congr_right fun model => DemandSupport.close_exact thin ds a model)

def finish (g : CNF Nat) (rs : System) : Option Bool := ExclusiveRows.finishWith settle g rs

def run (rs : System) : Option Bool := ExclusiveRows.runWith settle rs

open Signatures (Trace trace)
open PairMasks (seed)

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (run (MixedMasks.forms n ps f)).orElse fun _ => DemandSupport.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ MixedMasks.forms n (trace n sys) f,value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases settled : run (MixedMasks.forms n (trace n sys) f) with
  | none => exact DemandSupport.verdict_exact (by simpa only [settled,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [settled,Option.orElse_some,Option.some.injEq] using hit
    subst b
    exact ExclusiveRows.runWith_exact (ending := settle) (fun {_ _ _} => settle_exact)
      (MixedMasks.forms_width n sys f) settled

def solve : Problem → Option Bool := ExclusiveRows.solveWith verdict

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q :=
  ExclusiveRows.solveWith_exact (ending := verdict) (fun {_ _ _ _} => verdict_exact) hit

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandFunction
