import ResidualAffineNormalized
import ResidualAffineParity

/-! Small affine consequences certified in a presentation-independent manner. -/
namespace CanonicalResidual.AffineScopes

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (assumptions certifies certifies_sound)
open SignedPropagationSubstitution (signedValue)

def prepend (v : Nat) (b : Bool) (f : CNF Nat) : CNF Nat :=
  f.map fun r => (v,b) :: r

def constantRows (b : Bool) : CNF Nat := if b then [[]] else []

def clauses : List Nat → Bool → CNF Nat
  | [], b => constantRows b
  | v :: vs, b => prepend v true (clauses vs b) ++ prepend v false (clauses vs (!b))

def boundedClauses : Nat → List Nat → Bool → CNF Nat
  | 0, _, b => constantRows b
  | k+1, vs, b =>
    if vs.isEmpty then constantRows b
    else prepend (vs.headD 0) true (boundedClauses k vs.tail b) ++
      prepend (vs.headD 0) false (boundedClauses k vs.tail (!b))

theorem boundedClauses_eq (k : Nat) (vs : List Nat) (b : Bool) :
    boundedClauses k vs b = clauses (vs.take k) b := by
  induction k generalizing vs b with
  | zero => rfl
  | succ k ih => cases vs <;> simp [boundedClauses, clauses, ih]

private theorem prepend_eval (v : Nat) (b : Bool) (f : CNF Nat) (a : Nat → Bool) :
    (prepend v b f).eval a = (decide (a v = b) || f.eval a) := by
  induction f with
  | nil => simp [prepend]
  | cons r rest ih =>
    simp only [prepend, List.map_cons, CNF.eval_cons, Clause.eval_cons, Literal.eval] at ih ⊢
    rw [ih]
    cases a v <;> cases b <;> cases r.eval a <;> cases CNF.eval a rest <;> rfl

theorem clauses_eval (vs : List Nat) (b : Bool) (a : Nat → Bool) :
    (clauses vs b).eval a = true ↔ (AffineEquation.mk vs b).Holds a := by
  induction vs generalizing b with
  | nil => cases b <;> simp [clauses, constantRows, AffineEquation.Holds, ← Bool.zero_eq_false]
  | cons v vs ih =>
    simp only [clauses, CNF.eval_append, prepend_eval, AffineEquation.Holds,
      List.map_cons, List.sum_cons]
    simp only [AffineEquation.Holds] at ih
    cases h : a v <;> cases b <;> cases total : (vs.map a).sum <;> simp_all [Bool.add_eq_xor]

theorem scopes_of_clause {vs : List Nat} {b : Bool} {r : Clause Nat} (h : r ∈ clauses vs b) :
    r.map Prod.fst = vs := by
  induction vs generalizing r b with
  | nil =>
    cases b
    · simp [clauses, constantRows] at h
    · simp [clauses, constantRows] at h
      simp [h]
  | cons v vs ih =>
    rcases List.mem_append.mp h with pos | neg
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp pos
      exact congrArg (v :: ·) (ih hq)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp neg
      exact congrArg (v :: ·) (ih hq)

theorem clauses_nonempty (vs : List Nat) (b : Bool) (h : vs ≠ [] ∨ b = true) :
    ∃ r ∈ clauses vs b, r.map Prod.fst = vs := by
  induction vs generalizing b with
  | nil => have yes : b = true := h.resolve_left (by simp)
           exact ⟨[],by simp [clauses, constantRows, yes],rfl⟩
  | cons v vs ih =>
    by_cases empty : vs = []
    · subst vs
      cases b
      · exact ⟨[(v,false)],by simp [clauses, constantRows, prepend],rfl⟩
      · exact ⟨[(v,true)],by simp [clauses, constantRows, prepend],rfl⟩
    · obtain ⟨r,hr,eq⟩ := ih b (.inl empty)
      exact ⟨(v,true) :: r,List.mem_append_left _ (List.mem_map_of_mem hr),congrArg (v :: ·) eq⟩

def checked (f : CNF Nat) (e : AffineEquation Nat) : Bool :=
  (decide (e.vars.length ≤ 3)) && (boundedClauses 3 e.vars e.rhs).all (certifies f)

theorem checked_iff {f : CNF Nat} {e : AffineEquation Nat} :
    checked f e = true ↔ e.vars.length ≤ 3 ∧ ∀ r ∈ clauses e.vars e.rhs, certifies f r = true := by
  unfold checked
  by_cases small : e.vars.length ≤ 3
  · simp [small, boundedClauses_eq, List.take_of_length_le small, List.all_eq_true]
  · simp [small]

theorem checked_holds {f : CNF Nat} {e : AffineEquation Nat} {a : Nat → Bool}
    (model : f.eval a = true) (pass : checked f e = true) : e.Holds a := by
  apply (clauses_eval e.vars e.rhs a).mp
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => certifies_sound ((checked_iff.mp pass).2 r hr) model

/-- Try both charges on supports observed directly or recovered by unsigned incidence. -/
def supports (f : CNF Nat) : List (List Nat) :=
  [] :: f.map (List.map Prod.fst) ++ SupportBlindRecovery.Scope.scopes f

def alternatives (vs : List Nat) : XORSAT.System := [⟨vs,false⟩, ⟨vs,true⟩]

def extract (f : CNF Nat) : XORSAT.System :=
  ((supports f).flatMap alternatives).filter (checked f)

theorem mem_extract {f : CNF Nat} {e : AffineEquation Nat} :
    e ∈ extract f ↔ e.vars ∈ supports f ∧ checked f e = true := by
  rw [extract, List.mem_filter, List.mem_flatMap]
  apply and_congr_left'
  constructor
  · rintro ⟨vs,hvs,eq⟩
    rcases (show e = ⟨vs,false⟩ ∨ e = ⟨vs,true⟩ by simpa [alternatives] using eq) with rfl | rfl
    all_goals exact hvs
  · intro h
    cases e with
    | mk vs b => cases b <;> exact ⟨vs,h,by simp [alternatives]⟩

theorem extract_holds {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (extract f).Holds a :=
  fun _ h => checked_holds model (mem_extract.mp h).2

def reject (f : CNF Nat) : Bool := !XORSAT.solve (extract f)

theorem reject_sound {f : CNF Nat} (yes : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have sat := (XORSAT.solve_eq_true_iff _).mpr ⟨a,extract_holds model⟩
  simp [reject, sat] at yes

theorem reject_of_certified {f : CNF Nat} {es : XORSAT.System}
    (sup : ∀ e ∈ es, e.vars ∈ supports f)
    (proofs : ∀ e ∈ es, e.vars.length ≤ 3 ∧ ∀ r ∈ clauses e.vars e.rhs, certifies f r = true)
    (no : ¬ XORSAT.Satisfiable es) : reject f = true := by
  unfold reject
  cases sat : XORSAT.solve (extract f)
  · rfl
  · exfalso
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp sat
    exact no ⟨a,fun e he => model e (mem_extract.mpr ⟨sup e he,checked_iff.mpr (proofs e he)⟩)⟩

end CanonicalResidual.AffineScopes
