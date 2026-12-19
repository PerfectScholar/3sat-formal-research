import ResidualConsequenceClosure

/-! Local partial assignments that survive a fixed number of decisions. -/
namespace CanonicalResidual.LocalRefutation

open Cslib.Logic.PL
open AffineCertificate (assumptions certifies assumptions_false)

def ClosedAssignment (f : CNF Nat) (domain : Finset Nat) (value : Nat → Bool) : Prop :=
  ∀ r ∈ f, (r.filter fun l => decide (l.1 ∉ domain)).length ≤ 1 →
    (∀ l ∈ r, l.1 ∈ domain) ∧ r.eval value = true

def Extends (domain : Finset Nat) (value : Nat → Bool)
    (larger : Finset Nat) (extended : Nat → Bool) : Prop :=
  domain ⊆ larger ∧ ∀ v ∈ domain, extended v = value v

def Survives : Nat → CNF Nat → Finset Nat → (Nat → Bool) → Prop
  | 0, f, domain, value => ClosedAssignment f domain value
  | d+1, f, domain, value =>
    ClosedAssignment f domain value ∧ ∀ v, ∃ larger extended,
      Extends domain value larger extended ∧ v ∈ larger ∧ Survives d f larger extended

theorem survives_closed {d : Nat} {f : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : Survives d f s a) : ClosedAssignment f s a := by
  cases d with
  | zero => exact safe
  | succ d => exact safe.1

private theorem only_outside {r : Clause Nat} {s : Finset Nat} {v : Nat}
    (inDomain : v ∈ s) (b : Bool) :
    ((r.filter (· ≠ (v,!b))).filter fun l => decide (l.1 ∉ s)) =
      r.filter (fun l => decide (l.1 ∉ s)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro l _
  by_cases known : l.1 ∈ s
  · simp [known]
  · have keep : l ≠ (v,!b) := fun eq => known (eq.symm ▸ inDomain)
    simp [known,keep]

theorem ClosedAssignment.restrict {f : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : ClosedAssignment f s a) {v : Nat} (inDomain : v ∈ s) :
    ClosedAssignment (f.restrict v (a v)) s a := by
  intro r hr almost
  obtain ⟨q,hq,_,rfl⟩ := CNF.mem_restrict.mp hr
  rw [only_outside inDomain] at almost
  obtain ⟨scope,model⟩ := safe q hq almost
  refine ⟨fun l hl => scope l (List.mem_filter.mp hl).1,?_⟩
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp model
  have keep : l ≠ (v,!(a v)) := by
    intro eq
    subst l
    change a v = !(a v) at value
    cases h : a v <;> simp [h] at value
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true keep⟩,value⟩

theorem Survives.restrict {d : Nat} {f : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : Survives d f s a) {v : Nat} (inDomain : v ∈ s) :
    Survives d (f.restrict v (a v)) s a := by
  induction d generalizing s a with
  | zero => exact ClosedAssignment.restrict safe inDomain
  | succ d ih =>
    refine ⟨safe.1.restrict inDomain,?_⟩
    intro w
    obtain ⟨t,b,extensions,contains,child⟩ := safe.2 w
    have next := ih child (extensions.1 inDomain)
    rw [extensions.2 v inDomain] at next
    exact ⟨t,b,extensions,contains,next⟩

theorem trace_excludes_survival {d : Nat} {f : CNF Nat} (trace : Probe.Trace d f) :
    ∀ s a, ¬ Survives d f s a := by
  induction trace with
  | empty hr =>
    intro s a safe
    have yes := (survives_closed safe [] hr (by simp)).2
    simp at yes
  | unit l hr _ ih =>
    intro s a safe
    have short : (List.filter (fun q : Literal Nat => decide (q.1 ∉ s)) [l]).length ≤ 1 :=
      List.length_filter_le _ _
    obtain ⟨inside,yes⟩ := survives_closed safe [l] hr short
    have same : a l.1 = l.2 := by simpa [Clause.eval_cons,Literal.eval] using yes
    have child := safe.restrict (inside l List.mem_cons_self)
    rw [same] at child
    exact ih _ _ child
  | split v _ _ ih0 ih1 =>
    intro s a safe
    obtain ⟨t,b,_,inside,next⟩ := safe.2 v
    have child := next.restrict inside
    cases chosen : b v
    · exact ih0 _ _ (chosen ▸ child)
    · exact ih1 _ _ (chosen ▸ child)

def KnownAssignments (g : CNF Nat) (s : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ r ∈ g, (∀ l ∈ r, l.1 ∈ s) ∧ r.eval a = true

private theorem known_extends {g : CNF Nat} {s t : Finset Nat} {a b : Nat → Bool}
    (set : KnownAssignments g s a) (grow : Extends s a t b) : KnownAssignments g t b := by
  intro r hr
  obtain ⟨scope,trueRow⟩ := set r hr
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp trueRow
  exact ⟨fun l hl => grow.1 (scope l hl), (Clause.eval_eq_true_iff ..).mpr
    ⟨l,hl,(grow.2 l.1 (scope l hl)).trans value⟩⟩

theorem Survives.prepend_known {d : Nat} {f g : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : Survives d f s a) (pinned : KnownAssignments g s a) :
    Survives d (g ++ f) s a := by
  have append {t : Finset Nat} {b : Nat → Bool} (left : KnownAssignments g t b)
      (right : ClosedAssignment f t b) : ClosedAssignment (g ++ f) t b :=
    fun r hr few => (List.mem_append.mp hr).elim (left r) (fun h => right r h few)
  induction d generalizing s a with
  | zero => exact append pinned safe
  | succ d ih =>
    refine ⟨append pinned safe.1,?_⟩
    intro v
    obtain ⟨t,b,extensions,contains,child⟩ := safe.2 v
    exact ⟨t,b,extensions,contains,ih child (known_extends pinned extensions)⟩

theorem certifies_false_of_local_assignment {f : CNF Nat} {r : Clause Nat}
    {s : Finset Nat} {a : Nat → Bool} (safe : Survives 2 f s a)
    (placed : ∀ l ∈ r, l.1 ∈ s) (bad : r.eval a = false) : certifies f r = false := by
  have pins : KnownAssignments (assumptions r) s a := by
    intro q hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    refine ⟨fun k hk => ?_,(CNF.eval_eq_true_iff ..).mp (assumptions_false bad) _
      (List.mem_map_of_mem hl)⟩
    obtain rfl := List.mem_singleton.mp hk
    exact placed l hl
  apply Bool.eq_false_iff.mpr
  intro yes
  exact trace_excludes_survival (Probe.scan_trace 2 _ yes) s a (safe.prepend_known pins)

end CanonicalResidual.LocalRefutation

#print axioms CanonicalResidual.LocalRefutation.trace_excludes_survival
#print axioms CanonicalResidual.LocalRefutation.certifies_false_of_local_assignment
