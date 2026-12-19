import ResidualAffineRelativeBasisNative

/-! Normalize every prefix product on a single binary frame, with a bound on retained terms. -/
namespace CanonicalResidual.BinaryFrameMonomials.Rolling

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineBinaryAbsorption (binary)

abbrev Parameters := Context × Nat

def reduce (c : Context) (p : Polynomial) : Polynomial := normalize (keys c p)

def revise (c : Context) (p : Polynomial) (e : Eqn) : Polynomial :=
  if p.isEmpty then [] else reduce c (multiply p (linear c.1.2 e))

def advance (q : Parameters) (old : Option Polynomial) (e : Eqn) : Option Polynomial :=
  old.bind fun p =>
    let next := revise q.1 p e
    if next.length ≤ q.2+1 then some next else none

def run (q : Parameters) (es : XORSAT.System) : Option Polynomial :=
  es.foldl (advance q) (some [[]])

def ideal (c : Context) (es : XORSAT.System) : Polynomial := es.foldl (revise c) [[]]

def Within (names : List Nat) (p : Polynomial) : Prop := ∀ m ∈ p, m ⊆ names

def Fits (q : Parameters) (old : Option Polynomial) : Prop :=
  ∀ p, old = some p → p.length ≤ q.2+1 ∧ ∀ m ∈ p, m.Sublist q.1.2

theorem reduce_origin {c : Context} {p : Polynomial} {m : Monomial} (hit : m ∈ reduce c p) :
    m ∈ keys c p := List.mem_dedup.mp (List.mem_filter.mp hit).1

theorem revise_sublist (c : Context) (p : Polynomial) (e : Eqn) :
    ∀ m ∈ revise c p e, m.Sublist c.2 := by
  intro m hit
  by_cases zero : p.isEmpty = true
  · simp [revise,zero] at hit
  · rw [revise,ite_eq_right zero] at hit
    rcases c with ⟨⟨⟨f,o⟩,base⟩,names⟩
    obtain ⟨k,_,found⟩ := List.mem_filterMap.mp (reduce_origin hit)
    cases h : f.eval (flip base (closure (((f,o),base),names) k).contains)
    · simp [key,h] at found
    · have same : closure (((f,o),base),names) k = m := by simpa [key,h] using found
      rw [← same]
      exact List.filter_sublist

theorem run_fits (q : Parameters) (es : XORSAT.System) : Fits q (run q es) := by
  have atStep (acc : Option Polynomial) (e : Eqn) : Fits q (advance q acc e) := by
    intro p got
    cases acc with
    | none => simp [advance] at got
    | some old =>
      by_cases small : (revise q.1 old e).length ≤ q.2+1
      · have eq : revise q.1 old e = p := by simpa [advance,small] using got
        subst p
        exact ⟨small,revise_sublist _ _ _⟩
      · simp [advance,small] at got
  have loop (todo : XORSAT.System) (acc : Option Polynomial) (fit : Fits q acc) :
      Fits q (todo.foldl (advance q) acc) := by
    induction todo generalizing acc with
    | nil => exact fit
    | cons e todo ih => exact ih _ (atStep acc e)
  apply loop
  intro p got
  obtain rfl := Option.some.inj got
  refine ⟨by simp,?_⟩
  intro m hm
  obtain rfl := List.mem_singleton.mp hm
  exact List.nil_sublist _

private theorem fold_none (q : Parameters) (es : XORSAT.System) :
    es.foldl (advance q) none = none := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

private theorem fold_traces {q : Parameters} {es : XORSAT.System} {p out : Polynomial}
    (found : es.foldl (advance q) (some p) = some out) :
    es.foldl (revise q.1) p = out := by
  induction es generalizing p with
  | nil => exact Option.some.inj found
  | cons e es ih =>
    by_cases fits : (revise q.1 p e).length ≤ q.2+1
    · exact ih (by simpa only [List.foldl_cons,advance,Option.bind_some,ite_eq_left fits] using found)
    · simp only [List.foldl_cons,advance,Option.bind_some,ite_eq_right fits,fold_none] at found
      contradiction

theorem run_traces {q : Parameters} {es : XORSAT.System} {out : Polynomial}
    (found : run q es = some out) : ideal q.1 es = out := fold_traces found

private theorem fold_accepts (q : Parameters) (es : XORSAT.System) (p : Polynomial)
    (fits : ∀ pre : XORSAT.System, pre <+: es → (pre.foldl (revise q.1) p).length ≤ q.2+1) :
    es.foldl (advance q) (some p) = some (es.foldl (revise q.1) p) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    have small : (revise q.1 p e).length ≤ q.2+1 := fits [e] ⟨es,rfl⟩
    simp only [List.foldl_cons,advance,Option.bind_some,ite_eq_left small]
    apply ih
    intro pre hp
    have take : e :: pre <+: e :: es := by
      obtain ⟨rest,eq⟩ := hp
      exact ⟨rest,by simpa only [List.cons_append,List.cons.injEq,true_and] using eq⟩
    exact fits (e :: pre) take

theorem run_domain (q : Parameters) (es : XORSAT.System) :
    (run q es).isSome = true ↔ ∀ pre : XORSAT.System, pre <+: es → (ideal q.1 pre).length ≤ q.2+1 := by
  constructor
  · intro verdict pre hp
    obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp verdict
    obtain ⟨rest,eq⟩ := hp
    have h := found
    rw [← eq,run,List.foldl_append] at h
    cases attempted : run q pre with
    | none =>
      change rest.foldl (advance q) (run q pre) = some out at h
      rw [attempted,fold_none] at h
      contradiction
    | some res =>
      rw [run_traces attempted]
      exact (run_fits q pre res attempted).1
  · intro fits
    have found : run q es = some (ideal q.1 es) := fold_accepts q es [[]] fits
    simp [found]

theorem linear_scope {e : Eqn} {names : List Nat} (h : e.vars ⊆ names) (base : List Nat) :
    Within names (linear base e) := by
  intro m hm
  have fromRow {m : Monomial} (h' : m ∈ e.vars.map fun v => [v]) : m ⊆ names := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h'
    intro a ha
    exact List.mem_singleton.mp ha ▸ h hv
  unfold linear at hm
  split at hm
  · exact fromRow hm
  · rcases List.mem_cons.mp hm with rfl | other
    · simp
    · exact fromRow other

private theorem product_scope {p q : Polynomial} {names : List Nat}
    (hp : Within names p) (hq : Within names q) : Within names (multiply p q) := by
  intro m hm v hv
  obtain ⟨l,hl,pair⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp pair
  exact (List.mem_append.mp hv).elim (fun h => hp l hl h) (fun h => hq r hr h)

theorem revise_exact {f : CNF Nat} {base names : List Nat}
    (width : ∀ r ∈ f, r.length ≤ 2) (centered : f.eval base.contains = true)
    (covered : f.vars ⊆ names) {p : Polynomial} (hp : Within names p)
    {e : Eqn} (he : e.vars ⊆ names) {a : Assignment} (live : f.eval (flip base a) = true) :
    eval (revise (ctx f base names) p e) a = true ↔ eval p a = true ∧ e.Holds (flip base a) := by
  by_cases empty : p = []
  · subst p
    simp [revise,eval,Bool.zero_eq_false]
  · have notEmpty : p.isEmpty = false := by cases p <;> simp_all
    simp only [revise,notEmpty,Bool.false_eq_true,ite_false,reduce,normalize_exact]
    rw [keys_exact width centered covered _ (product_scope hp (linear_scope he _)) live,eval_multiply]
    have meet (x y : Bool) : x*y = true ↔ x = true ∧ y = true := by cases x <;> cases y <;> decide
    rw [meet,linear_exact]

theorem ideal_exact {f : CNF Nat} {base names : List Nat}
    (width : ∀ r ∈ f, r.length ≤ 2) (centered : f.eval base.contains = true)
    (covered : f.vars ⊆ names) {es : XORSAT.System} (scope : ∀ e ∈ es, e.vars ⊆ names)
    {a : Assignment} (live : f.eval (flip base a) = true) :
    eval (ideal (ctx f base names) es) a = true ↔ es.Holds (flip base a) := by
  let c := ctx f base names
  have loop (todo : XORSAT.System) (inside : ∀ e ∈ todo, e.vars ⊆ names)
      (p : Polynomial) (hp : Within names p) :
      eval (todo.foldl (revise c) p) a = true ↔ eval p a = true ∧ todo.Holds (flip base a) := by
    induction todo generalizing p with
    | nil => simp [AffineSystem.Holds]
    | cons e es ih =>
      rw [List.foldl_cons,ih (fun r hr => inside r (List.mem_cons_of_mem _ hr)) _
        (fun r hr => (revise_sublist _ _ _ r hr).subset),revise_exact width centered covered hp
          (inside e List.mem_cons_self) live]
      simp only [AffineSystem.Holds,List.forall_mem_cons,and_assoc]
  have initial : Within names [[]] := by
    intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact List.nil_subset _
  have one : eval ([[]] : Polynomial) a = true := rfl
  simpa only [ideal,one,true_and] using loop es scope [[]] initial

theorem ideal_witness {f : CNF Nat} {base names : List Nat}
    (centered : f.eval base.contains = true) (es : XORSAT.System)
    (found : ideal (ctx f base names) es ≠ []) :
    ∃ a, f.eval (flip base a) = true ∧ eval (ideal (ctx f base names) es) a = true := by
  let c := ctx f base names
  have one : ∃ a, f.eval (flip base a) = true ∧ eval ([[]] : Polynomial) a = true := by
    have initial : flip base (fun _ => false) = base.contains := by
      funext v
      change base.contains v + false = base.contains v
      cases base.contains v <;> rfl
    exact ⟨fun _ => false,initial.symm ▸ centered,rfl⟩
  have last (p : Polynomial) (e : Eqn) (nonempty : revise c p e ≠ []) :
      ∃ a, f.eval (flip base a) = true ∧ eval (revise c p e) a = true := by
    by_cases h : p.isEmpty = true
    · simp [revise,h] at nonempty
    · rw [revise,ite_eq_right h] at nonempty ⊢
      exact surviving_key_witness nonempty
  cases es using List.reverseRecOn with
  | nil => exact one
  | append_singleton rest e _ =>
    simp only [ideal,List.foldl_append,List.foldl_cons,List.foldl_nil] at found ⊢
    exact last _ _ found

end CanonicalResidual.BinaryFrameMonomials.Rolling
