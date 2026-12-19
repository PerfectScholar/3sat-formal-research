import ResidualBinaryFrameMonomials

/-! Feasible least closures form independent monomial functions on the frame. -/
namespace CanonicalResidual.BinaryFrameMonomials

open Cslib.Logic.PL Cslib.Complexity

def odd (p : Polynomial) (m : Monomial) : Bool := (p.map fun k => decide (k = m)).sum

def normalize (p : Polynomial) : Polynomial := p.dedup.filter (odd p)

private theorem bool_sum_zero (ls : List α) {a : α → Bool} (zero : ∀ x ∈ ls, a x = false) :
    (ls.map a).sum = false := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,zero x List.mem_cons_self,
      ih (fun y hy => zero y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem sum_single {a : α → Bool} {ls : List α} (nd : ls.Nodup) {k : α}
    (hit : k ∈ ls) (zero : ∀ x ∈ ls, x ≠ k → a x = false) : (ls.map a).sum = a k := by
  obtain ⟨front,back,eq,before⟩ := List.eq_append_cons_of_mem hit
  subst ls
  have shape := List.nodup_append.mp nd
  have after : k ∉ back := (List.nodup_cons.mp shape.2.1).1
  have left := bool_sum_zero front (fun x hx => zero x (List.mem_append_left _ hx) (fun same => before (same ▸ hx)))
  have right := bool_sum_zero back (fun x hx => zero x
    (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) (fun same => after (same ▸ hx)))
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,left,right,← Bool.zero_eq_false,zero_add,add_zero]

private theorem weighted (p ks : Polynomial) (nd : ks.Nodup) (included : p ⊆ ks) (a : Assignment) :
    eval p a = (ks.map fun k => odd p k * term k a).sum := by
  induction p with
  | nil =>
    change false = _
    symm
    exact bool_sum_zero ks (fun k _ => by cases term k a <;> rfl)
  | cons m rest ih =>
    have delta : (ks.map fun k => decide (m = k) * term k a).sum = term m a := by
      have one := sum_single (a := fun k => decide (m = k) * term k a) nd
        (included List.mem_cons_self) (fun k _ h => by simp only [decide_eq_false (Ne.symm h)]; rfl)
      apply one.trans
      simp only [decide_true]
      cases term m a <;> rfl
    have next := ih (fun k hk => included (List.mem_cons_of_mem _ hk))
    change term m a + eval rest a = _
    rw [next]
    simp only [odd,List.map_cons,List.sum_cons,add_mul,List.sum_map_add]
    rw [delta]

private theorem sum_filter {ls : List α} {p a : α → Bool} :
    ((ls.filter p).map a).sum = (ls.map fun x => p x * a x).sum := by
  induction ls with
  | nil => rfl
  | cons b rest ih =>
    cases h : p b <;> cases v : a b <;> simp [h,v,ih] <;> rfl

theorem normalize_exact (p : Polynomial) (a : Assignment) :
    eval (normalize p) a = eval p a := by
  unfold normalize eval
  rw [sum_filter]
  exact (weighted p p.dedup (List.nodup_dedup p) (fun _ => List.mem_dedup.mpr) a).symm

private theorem normalize_member {p : Polynomial} {k : Monomial} (found : k ∈ normalize p) : k ∈ p :=
  List.mem_dedup.mp (List.mem_filter.mp found).1

private theorem normalize_distinct (p : Polynomial) : (normalize p).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

private theorem filter_order {ls : List α} {p q : α → Bool}
    (sub : ls.filter p ⊆ ls.filter q) : (ls.filter p).Sublist (ls.filter q) := by
  have implies : ∀ x ∈ ls, p x = true → q x = true := fun x hx yes =>
    (List.mem_filter.mp (sub (List.mem_filter.mpr ⟨hx,yes⟩))).2
  clear sub
  induction ls with
  | nil => exact .slnil
  | cons b rest ih =>
    have next := ih (fun x hx => implies x (List.mem_cons_of_mem _ hx))
    cases qB : q b <;> cases pB : p b
    · simpa [qB,pB] using next
    · have bad := implies b List.mem_cons_self pB
      simp [qB] at bad
    · simpa [qB,pB] using next.cons b
    · simpa [qB,pB] using next.cons_cons b

def ClosedKeys (f : CNF Nat) (base names : List Nat) (p : Polynomial) : Prop :=
  p.Nodup ∧ ∀ k ∈ p, ∃ m, k = closure (ctx f base names) m ∧ f.eval (flip base k.contains) = true

theorem normalized_keys_closed (f : CNF Nat) (base names : List Nat) (p : Polynomial) :
    ClosedKeys f base names (normalize (keys (ctx f base names) p)) :=
  ⟨normalize_distinct _,fun _ hk => by
    obtain ⟨m,_,eq,model⟩ := key_origin (normalize_member hk)
    exact ⟨m,eq,model⟩⟩

theorem closed_keys_witness {f : CNF Nat} {base names : List Nat} {reduced : Polynomial}
    (closed : ClosedKeys f base names reduced) (found : reduced ≠ []) :
    ∃ a, f.eval (flip base a) = true ∧ eval reduced a = true := by
  classical
  have nonempty : ∃ k ∈ reduced, True := by
    cases h : reduced with
    | nil => exact (found h).elim
    | cons k rest => exact ⟨k,List.mem_cons_self,trivial⟩
  have lengths : ∃ n, ∃ k ∈ reduced, k.length = n := by
    obtain ⟨k,h,_⟩ := nonempty
    exact ⟨k.length,k,h,rfl⟩
  obtain ⟨k,hit,size⟩ := Nat.find_spec lengths
  have smallest (l : Monomial) (seen : l ∈ reduced) : k.length ≤ l.length := by
    rw [size]
    exact Nat.find_min' lengths ⟨l,seen,rfl⟩
  obtain ⟨m,isKey,model⟩ := closed.2 k hit
  have selected : term k k.contains = true :=
    List.all_eq_true.mpr fun v hv => List.contains_iff_mem.mpr hv
  have other (l : Monomial) (seen : l ∈ reduced) (diff : l ≠ k) : term l k.contains = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    have sub : l ⊆ k := fun v hv => List.contains_iff_mem.mp (List.all_eq_true.mp active v hv)
    obtain ⟨q,also,_⟩ := closed.2 l seen
    have sublist : l.Sublist k := by
      rw [also,isKey] at sub ⊢
      exact filter_order sub
    exact diff (sublist.eq_of_length (Nat.le_antisymm sublist.length_le (smallest l seen)))
  exact ⟨k.contains,model,(sum_single closed.1 hit other).trans selected⟩

theorem surviving_key_witness {f : CNF Nat} {base names : List Nat} {p : Polynomial}
    (found : normalize (keys (ctx f base names) p) ≠ []) :
    ∃ a, f.eval (flip base a) = true ∧ eval (normalize (keys (ctx f base names) p)) a = true :=
  closed_keys_witness (normalized_keys_closed _ _ _ _) found

private theorem odd_append (p q : Polynomial) (k : Monomial) :
    odd (p ++ q) k = odd p k + odd q k := by
  simp only [odd,List.map_append,List.sum_append]

private theorem odd_of_nodup {p : Polynomial} (distinct : p.Nodup) (k : Monomial) :
    odd p k = decide (k ∈ p) := by
  by_cases hit : k ∈ p
  · have isolated := sum_single (a := fun x => decide (x = k)) distinct hit
      (fun _ _ diff => decide_eq_false diff)
    simpa [odd,hit] using isolated
  · have all := bool_sum_zero p (a := fun x => decide (x = k)) fun x hx =>
      decide_eq_false (fun same => hit (same ▸ hx))
    simpa [odd,hit] using all

theorem normalize_of_nodup {p : Polynomial} (distinct : p.Nodup) : normalize p = p := by
  rw [normalize,List.dedup_eq_self.mpr distinct]
  exact List.filter_eq_self.mpr fun k hk => (odd_of_nodup distinct k).trans (decide_eq_true hk)

theorem closed_keys_perm {f : CNF Nat} {base names : List Nat} {p q : Polynomial}
    (hp : ClosedKeys f base names p) (hq : ClosedKeys f base names q)
    (agrees : ∀ a, f.eval (flip base a) = true → eval p a = eval q a) : p.Perm q := by
  have empty : normalize (p ++ q) = [] := by
    by_contra nonempty
    have closed : ClosedKeys f base names (normalize (p ++ q)) :=
      ⟨normalize_distinct _,fun k hit =>
        (List.mem_append.mp (normalize_member hit)).elim (hp.2 k) (hq.2 k)⟩
    obtain ⟨a,model,active⟩ := closed_keys_witness closed nonempty
    rw [normalize_exact] at active
    have combined : eval (p ++ q) a = eval p a + eval q a := by
      simp only [eval,List.map_append,List.sum_append]
    rw [combined,agrees a model] at active
    have impossible (b : Bool) : b + b ≠ true := by cases b <;> decide
    exact impossible _ active
  refine (List.perm_ext_iff_of_nodup hp.1 hq.1).mpr fun k => ?_
  have forbidden (seen : k ∈ p ++ q) (oddCount : odd (p ++ q) k = true) : False := by
    have hit : k ∈ normalize (p ++ q) := List.mem_filter.mpr ⟨List.mem_dedup.mpr seen,oddCount⟩
    simp [empty] at hit
  constructor
  · intro h
    by_contra missing
    exact forbidden (List.mem_append_left _ h) (by
      rw [odd_append,odd_of_nodup hp.1,odd_of_nodup hq.1,decide_eq_true h,decide_eq_false missing]
      rfl)
  · intro h
    by_contra missing
    exact forbidden (List.mem_append_right _ h) (by
      rw [odd_append,odd_of_nodup hp.1,odd_of_nodup hq.1,decide_eq_false missing,decide_eq_true h]
      rfl)

theorem decision_exact {f : CNF Nat} {base names : List Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (zero : f.eval base.contains = true) (covered : f.vars ⊆ names)
    (p : Polynomial) (scope : ∀ m ∈ p, m ⊆ names) :
    normalize (keys (ctx f base names) p) ≠ [] ↔ ∃ a, f.eval (flip base a) = true ∧ eval p a = true := by
  constructor
  · intro nonempty
    obtain ⟨a,model,found⟩ := surviving_key_witness nonempty
    rw [normalize_exact,keys_exact width zero covered p scope model] at found
    exact ⟨a,model,found⟩
  · rintro ⟨a,model,found⟩ empty
    rw [← keys_exact width zero covered p scope model,← normalize_exact,empty] at found
    exact Bool.noConfusion found

end CanonicalResidual.BinaryFrameMonomials
