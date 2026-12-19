import ResidualAffineScopeTransport

/-! Completeness for an inconsistent collection of encoded small parity equations. -/
namespace CanonicalResidual.AffineScopes

open Cslib.Logic.PL Cslib.Complexity SupportBlindReduction
open AffineCertificate (assumptions certifies assumptions_relabel)

private theorem lift_template {f : CNF Nat} {r t : Clause Nat} (found : r ∈ f)
    (fn : Nat → Nat) (inj : Function.Injective fn) (eq : t.relabel fn = r)
    (trace : Probe.Trace 2 (assumptions (t.relabel nativeSource) ++ native [t])) :
    Probe.Trace 2 (assumptions (r.relabel nativeSource) ++ native f) := by
  obtain ⟨before,after,rfl,_⟩ := List.eq_append_cons_of_mem found
  let move := liftLabels fn before.length
  have projected : ((t.relabel nativeSource).relabel move) = (t.relabel fn).relabel nativeSource := by
    simp [Clause.relabel, List.map_map, Function.comp_def, move, liftLabels_source]
  have shifted := trace.relabel move (liftLabels_injective fn inj before.length)
  have distribute (a b : CNF Nat) : (a ++ b).relabel move = a.relabel move ++ b.relabel move :=
    List.map_append ..
  rw [distribute, assumptions_relabel, projected, eq] at shifted
  have sub := native_suffix_relabel [t] before fn
  change (native [t]).relabel move ⊆ native (before ++ [t.relabel fn]) at sub
  rw [eq] at sub
  have inWhole := native_prefix (before ++ [r]) after
  exact shifted.mono (fun q hq => by
    rcases List.mem_append.mp hq with pinned | old
    · exact List.mem_append_left _ pinned
    · exact List.mem_append_right _ (by
        simpa only [List.append_assoc, List.singleton_append] using inWhole (sub old)))

set_option maxRecDepth 16000 in
private theorem empty_template :
    Probe.Trace 2 (assumptions (Clause.relabel nativeSource []) ++ native [[]]) := by
  apply Probe.Trace.split 6
  all_goals apply Probe.Trace.split 7
  all_goals
    apply Probe.scan_trace 0
    decide

set_option maxRecDepth 16000 in
private theorem unit_template (a : Bool) :
    Probe.Trace 2 (assumptions (Clause.relabel nativeSource [(0,a)]) ++ native [[(0,a)]]) := by
  cases a
  all_goals apply Probe.Trace.split 6
  all_goals apply Probe.Trace.split 7
  all_goals exact Probe.scan_trace 0 _ (by decide)

set_option maxRecDepth 16000 in
private theorem pair_template (a b : Bool) :
    Probe.Trace 2 (assumptions (Clause.relabel nativeSource [(0,a),(1,b)]) ++ native [[(0,a),(1,b)]]) := by
  cases a <;> cases b
  all_goals apply Probe.Trace.split 6
  all_goals apply Probe.Trace.split 7
  all_goals exact Probe.scan_trace 0 _ (by decide)

private def putOne (x n : Nat) : Nat := if n = 0 then x else n + x + 1
private def putTwo (x y n : Nat) : Nat := if n = 0 then x else if n = 1 then y else n + x + y + 2

private theorem putOne_injective (x : Nat) : Function.Injective (putOne x) := by
  intro n m h
  unfold putOne at h
  split at h <;> split at h <;> omega

private theorem putTwo_injective {x y : Nat} (different : x ≠ y) : Function.Injective (putTwo x y) := by
  intro n m h
  unfold putTwo at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem native_small_trace {f : CNF Nat} {r : Clause Nat} (found : r ∈ f)
    (small : r.length ≤ 3) (distinct : (r.map Prod.fst).Nodup) :
    Probe.Trace 2 (assumptions (r.relabel nativeSource) ++ native f) := by
  rcases r with _ | ⟨⟨x,a⟩, _ | ⟨⟨y,b⟩, _ | ⟨⟨z,c⟩, rest⟩⟩⟩
  · exact lift_template (t := []) found id Function.injective_id rfl empty_template
  · exact lift_template found (putOne x) (putOne_injective x) rfl (unit_template a)
  · have xy : x ≠ y := by simpa using distinct
    exact lift_template found (putTwo x y) (putTwo_injective xy) rfl (pair_template a b)
  · have only : rest = [] := List.eq_nil_of_length_eq_zero (by simp at small; omega)
    subst rest
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, List.nodup_nil] at distinct
    exact AffineCertificate.native_triple_trace distinct.1.1 distinct.1.2 distinct.2 found

private theorem clauses_relabel (fn : Nat → Nat) (vs : List Nat) (b : Bool) :
    clauses (vs.map fn) b = (clauses vs b).relabel fn := by
  induction vs generalizing b with
  | nil => cases b <;> rfl
  | cons v vs ih =>
    simp only [List.map_cons, clauses, ih, CNF.relabel, prepend, List.map_append, List.map_map,
      Function.comp_def, Clause.relabel]
    rfl

private theorem scopes_native {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    SupportBlindRecovery.Scope.scopes (native f) = f.map (List.map (nativeSource ∘ Prod.fst)) := by
  rw [relabel_native, SupportBlindRecovery.Scope.scopes_relabel natLabel natLabel_injective,
    SupportBlindRecovery.Scope.scopes_encoded f width]
  simp [List.map_map, Function.comp_def, source, natLabel]

def nativeEquation (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.map nativeSource,e.rhs⟩

theorem normalized_checked {f : CNF Nat} {e : AffineEquation Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (distinct : e.vars.Nodup)
    (small : e.vars.length ≤ 3) (present : clauses e.vars e.rhs ⊆ f) :
    nativeEquation e ∈ extract (native f) := by
  apply mem_extract.mpr
  constructor
  · by_cases empty : e.vars = []
    · simp [supports, nativeEquation, empty]
    · obtain ⟨r,hr,same⟩ := clauses_nonempty e.vars e.rhs (.inl empty)
      have gone : e.vars.map nativeSource ∈ SupportBlindRecovery.Scope.scopes (native f) := by
        rw [scopes_native width]
        exact List.mem_map.mpr ⟨r,present hr,by rw [← same, List.map_map]⟩
      exact List.mem_cons_of_mem _ (List.mem_append_right _ gone)
  · apply checked_iff.mpr ⟨by simpa [nativeEquation],?_⟩
    intro q hq
    change q ∈ clauses (e.vars.map nativeSource) e.rhs at hq
    rw [clauses_relabel] at hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have names := scopes_of_clause hr
    have len : r.length = e.vars.length := by
      simpa only [List.length_map] using congrArg List.length names
    exact Probe.trace_scan 2 _ (native_small_trace (present hr)
      (by rwa [len])
      (names.symm ▸ distinct))

theorem reject_normalized {f : CNF Nat} {es : XORSAT.System}
    (width : ∀ r ∈ f, r.length ≤ 3)
    (blocks : ∀ e ∈ es, e.vars.Nodup ∧ e.vars.length ≤ 3 ∧ clauses e.vars e.rhs ⊆ f)
    (no : ¬ XORSAT.Satisfiable es) : reject (native f) = true := by
  have offered (e) (he : e ∈ es.map nativeEquation) : e ∈ extract (native f) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    obtain ⟨distinct,small,present⟩ := blocks q hq
    exact normalized_checked width distinct small present
  apply reject_of_certified (es := es.map nativeEquation)
    (fun e he => (mem_extract.mp (offered e he)).1)
    (fun e he => checked_iff.mp (mem_extract.mp (offered e he)).2)
  rintro ⟨a,ha⟩
  apply no
  refine ⟨a ∘ nativeSource, fun e he => ?_⟩
  simpa only [nativeEquation, AffineEquation.Holds, List.map_map] using
    ha (nativeEquation e) (List.mem_map_of_mem he)

theorem reject_signed_normalized {f g : CNF Nat} {es : XORSAT.System}
    (width : ∀ r ∈ f, r.length ≤ 3)
    (blocks : ∀ e ∈ es, e.vars.Nodup ∧ e.vars.length ≤ 3 ∧ clauses e.vars e.rhs ⊆ f)
    (no : ¬ XORSAT.Satisfiable es) (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (presentation : g.Perm (Probe.transform rename flip (native f))) :
    reject g = true :=
  reject_move rename flip inj presentation (reject_normalized width blocks no)

end CanonicalResidual.AffineScopes

#print axioms CanonicalResidual.AffineScopes.native_small_trace
#print axioms CanonicalResidual.AffineScopes.reject_signed_normalized
