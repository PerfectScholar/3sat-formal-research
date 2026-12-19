import ResidualAffineScopes

/-! Coordinate actions on checked affine consequences and their clause witnesses. -/
namespace CanonicalResidual.AffineScopes

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (assumptions certifies)
open SignedPropagationSubstitution (signedValue)

def moveLit (rename : Nat → Nat) (flip : Nat → Bool) (l : Literal Nat) : Literal Nat :=
  (rename l.1, signedValue l.2 (flip l.1))

def moveRow (rename : Nat → Nat) (flip : Nat → Bool) (r : Clause Nat) : Clause Nat :=
  r.map (moveLit rename flip)

def moveEquation (rename : Nat → Nat) (flip : Nat → Bool) (e : AffineEquation Nat) :
    AffineEquation Nat :=
  ⟨e.vars.map rename, e.rhs + (e.vars.map flip).sum⟩

private theorem map_prepend (rename : Nat → Nat) (flip : Nat → Bool)
    (v : Nat) (p : Bool) (rs : CNF Nat) :
    (prepend v p rs).map (moveRow rename flip) =
      prepend (rename v) (signedValue p (flip v)) (rs.map (moveRow rename flip)) := by
  simp only [prepend, moveRow, moveLit, List.map_map, Function.comp_def, List.map_cons]

private theorem neg_add (p q : Bool) : (!p) + q = !(p + q) := by cases p <;> cases q <;> rfl

private theorem add_left_bit (p m q : Bool) : p + (m + q) = signedValue (p + q) m := by
  cases p <;> cases m <;> cases q <;> rfl

theorem clauses_move (rename : Nat → Nat) (flip : Nat → Bool) (vs : List Nat) (b : Bool) :
    ((clauses vs b).map (moveRow rename flip)).Perm
      (clauses (vs.map rename) (b + (vs.map flip).sum)) := by
  induction vs generalizing b with
  | nil => cases b <;> exact List.Perm.refl _
  | cons v vs ih =>
    simp only [clauses, List.map_cons, List.sum_cons, add_left_bit, List.map_append, map_prepend]
    cases flip v
    · simp only [signedValue, Bool.false_eq_true, ite_false]
      rw [← neg_add]
      exact ((ih b).map _).append ((ih (!b)).map _)
    · simp only [signedValue, ite_true, Bool.not_true, Bool.not_false]
      rw [Bool.not_not, ← neg_add]
      exact (((ih b).map _).append ((ih (!b)).map _)).trans List.perm_append_comm

private theorem signed_add (b m : Bool) : signedValue b m = b + m := by
  cases b <;> cases m <;> rfl

theorem moveEquation_holds (rename : Nat → Nat) (flip : Nat → Bool)
    (e : AffineEquation Nat) (a : Nat → Bool) :
    (moveEquation rename flip e).Holds a ↔
      e.Holds (fun v => signedValue (a (rename v)) (flip v)) := by
  simp only [moveEquation, AffineEquation.Holds, List.map_map, Function.comp_def, signed_add, List.sum_map_add]
  generalize (e.vars.map (fun x => a (rename x))).sum = p
  generalize (e.vars.map flip).sum = m
  cases p <;> cases m <;> cases e.rhs <;> decide

theorem assumptions_move (rename : Nat → Nat) (flip : Nat → Bool) (r : Clause Nat) :
    Probe.transform rename flip (assumptions r) = assumptions (moveRow rename flip r) := by
  simp only [Probe.transform, assumptions, moveRow, List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨v,b⟩ _
  change [moveLit rename flip (v,!b)] =
    [((moveLit rename flip (v,b)).1, !(moveLit rename flip (v,b)).2)]
  cases h : flip v <;> cases b <;> simp [moveLit, signedValue, h]

theorem certifies_move {f g : CNF Nat} (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (included : Probe.transform rename flip f ⊆ g)
    {r : Clause Nat} (proof : certifies f r = true) :
    certifies g (moveRow rename flip r) = true := by
  have t := (Probe.scan_trace 2 _ proof).transform rename flip inj
  have same : Probe.transform rename flip (assumptions r ++ f) =
      assumptions (moveRow rename flip r) ++ Probe.transform rename flip f := by
    rw [← assumptions_move]
    exact List.map_append ..
  rw [same] at t
  exact Probe.trace_scan 2 _ (t.mono (fun q hq => by
    rcases List.mem_append.mp hq with left | right
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ (included right)))

theorem checked_move {f g : CNF Nat} (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (included : Probe.transform rename flip f ⊆ g)
    {e : AffineEquation Nat} (proof : checked f e = true) :
    checked g (moveEquation rename flip e) = true := by
  obtain ⟨small,checks⟩ := checked_iff.mp proof
  apply checked_iff.mpr ⟨by simpa [moveEquation],?_⟩
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((clauses_move rename flip e.vars e.rhs).mem_iff.mpr hq)
  exact certifies_move rename flip inj included (checks r hr)

theorem scopes_transform (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (f : CNF Nat) :
    SupportBlindRecovery.Scope.scopes (Probe.transform rename flip f) =
      (SupportBlindRecovery.Scope.scopes f).map (List.map rename) := by
  rw [Probe.transform_eq, SupportBlindRecovery.Scope.scopes_relabel rename inj]
  exact congrArg (List.map (List.map rename)) (SupportBlindRecovery.Scope.scopes_map
    (PolarityChange.lit flip) (fun _ => rfl) f)

theorem supports_of_move {f g : CNF Nat} (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (present : g.Perm (Probe.transform rename flip f))
    {vs : List Nat} (h : vs ∈ supports f) : vs.map rename ∈ supports g := by
  unfold supports at h ⊢
  have all : g.map (List.map Prod.fst) |>.Perm
      ((f.map (List.map Prod.fst)).map (List.map rename)) := by
    have right : (Probe.transform rename flip f).map (List.map Prod.fst) =
        (f.map (List.map Prod.fst)).map (List.map rename) := by
      simp [Probe.transform_eq, PolarityChange.formula, PolarityChange.row, PolarityChange.lit,
        CNF.relabel, Clause.relabel, List.map_map, Function.comp_def]
    rw [← right]
    exact present.map _
  have scopes := SupportBlindRecovery.Scope.scopes_perm present
  rw [scopes_transform rename flip inj] at scopes
  have offered := List.mem_map_of_mem (f := List.map rename) h
  simp only [List.map_cons, List.map_nil, List.map_append] at offered
  exact (List.Perm.cons [] (all.append scopes)).mem_iff.mpr offered

theorem extract_move {f g : CNF Nat} (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (present : g.Perm (Probe.transform rename flip f))
    {e : AffineEquation Nat} (h : e ∈ extract f) :
    moveEquation rename flip e ∈ extract g := by
  obtain ⟨offered,proof⟩ := mem_extract.mp h
  exact mem_extract.mpr ⟨supports_of_move rename flip inj present offered,
    checked_move rename flip inj (fun _ hr => present.mem_iff.mpr hr) proof⟩

theorem no_move {es : XORSAT.System} (rename : Nat → Nat) (flip : Nat → Bool)
    (no : ¬ XORSAT.Satisfiable es) :
    ¬ XORSAT.Satisfiable (es.map (moveEquation rename flip)) := by
  rintro ⟨a,model⟩
  exact no ⟨_,fun e he => (moveEquation_holds rename flip e a).mp
    (model _ (List.mem_map_of_mem he))⟩

theorem reject_move {f g : CNF Nat} (rename : Nat → Nat) (flip : Nat → Bool)
    (inj : Function.Injective rename) (present : g.Perm (Probe.transform rename flip f))
    (h : reject f = true) : reject g = true := by
  have no : ¬ XORSAT.Satisfiable (extract f) := by
    intro sat
    have yes := (XORSAT.solve_eq_true_iff _).mpr sat
    simp [reject, yes] at h
  apply reject_of_certified (es := (extract f).map (moveEquation rename flip))
  · intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact (mem_extract.mp (extract_move rename flip inj present hq)).1
  · intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact checked_iff.mp (mem_extract.mp (extract_move rename flip inj present hq)).2
  · exact no_move rename flip no

end CanonicalResidual.AffineScopes

#print axioms CanonicalResidual.AffineScopes.checked_move
#print axioms CanonicalResidual.AffineScopes.reject_move
