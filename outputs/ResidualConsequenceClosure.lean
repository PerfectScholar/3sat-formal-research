import ResidualAffineScopeRestriction

/-! Close a fixed set of short clauses under local refutation and affine implication. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (certifies certifies_sound assumptions assumptions_false)

def signedNames (names : List Nat) : List (Literal Nat) :=
  names.flatMap fun v => [(v,false),(v,true)]

def shortWords (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | d+1 =>
    let suffixes := shortWords alphabet d
    [] :: alphabet.flatMap fun x => suffixes.map (x :: ·)

theorem mem_shortWords {alphabet : List A} {r : List A} {d : Nat} :
    r ∈ shortWords alphabet d ↔ r.length ≤ d ∧ r ⊆ alphabet := by
  induction d generalizing r with
  | zero =>
    cases r <;> simp [shortWords, List.nil_subset]
  | succ d ih =>
    cases r with
    | nil => simp [shortWords, List.nil_subset]
    | cons x xs =>
      constructor
      · intro used
        have placed := (List.mem_cons.mp used).resolve_left (by simp)
        obtain ⟨y,hy,occurs⟩ := List.mem_flatMap.mp placed
        obtain ⟨rest,hrest,eq⟩ := List.mem_map.mp occurs
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨small,inside⟩ := ih.mp hrest
        exact ⟨Nat.succ_le_succ small,fun z hz => (List.mem_cons.mp hz).elim
          (fun same => same.symm ▸ hy) (inside ·)⟩
      · rintro ⟨small,inside⟩
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,inside List.mem_cons_self,
          List.mem_map_of_mem (ih.mpr ⟨Nat.le_of_succ_le_succ small,
            fun _ hz => inside (List.mem_cons_of_mem _ hz)⟩)⟩)

theorem length_shortWords_succ (alphabet : List A) (d : Nat) :
    (shortWords alphabet (d+1)).length = 1 + alphabet.length * (shortWords alphabet d).length := by
  have total (ws : List A) (n : Nat) : (ws.map (fun _ => n)).sum = ws.length * n := by
    induction ws with
    | nil => simp
    | cons _ ws ih => simp [Nat.succ_mul, Nat.add_comm]
  simp only [shortWords, List.length_cons, List.length_flatMap, List.length_map, total]
  omega

abbrev Input := CNF Nat × (CNF Nat × XORSAT.System)

def prepare (f : CNF Nat) : Input :=
  let names := f.distinctVars
  (f, shortWords (signedNames names) 3, (shortWords names 3).flatMap AffineScopes.alternatives)

theorem signedNames_mem {names : List Nat} {v : Nat} {b : Bool} :
    (v,b) ∈ signedNames names ↔ v ∈ names := by
  simp only [signedNames, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,h⟩
    exact h.elim (fun eq => eq.1 ▸ hx) (fun eq => eq.1 ▸ hx)
  · intro h
    cases b <;> exact ⟨v,h,by simp⟩

theorem row_offered {f : CNF Nat} {r : Clause Nat} (width : r.length ≤ 3)
    (live : ∀ l ∈ r, l.1 ∈ f.distinctVars) : r ∈ (prepare f).2.1 :=
  mem_shortWords.mpr ⟨width,fun ⟨_,_⟩ h => signedNames_mem.mpr (live _ h)⟩

theorem equation_offered {f : CNF Nat} {e : AffineEquation Nat} (width : e.vars.length ≤ 3)
    (live : e.vars ⊆ f.distinctVars) : e ∈ (prepare f).2.2 := by
  cases e with
  | mk vs b =>
    apply List.mem_flatMap.mpr
    refine ⟨vs,mem_shortWords.mpr ⟨width,live⟩,?_⟩
    cases b <;> simp [AffineScopes.alternatives]

def inferred (pool : XORSAT.System) (f : CNF Nat) : XORSAT.System :=
  pool.filter (AffineScopes.checked f)

theorem inferred_holds {pool : XORSAT.System} {f : CNF Nat} {a : Nat → Bool}
    (model : f.eval a = true) : (inferred pool f).Holds a :=
  fun _ h => AffineScopes.checked_holds model (List.mem_filter.mp h).2

def falsifyingEquations (r : Clause Nat) : XORSAT.System := r.map fun ℓ => ⟨[ℓ.1],!ℓ.2⟩

theorem falsifyingEquations_holds {r : Clause Nat} {a : Nat → Bool} (no : r.eval a = false) :
    (falsifyingEquations r).Holds a := by
  intro e he
  obtain ⟨ℓ,hℓ,rfl⟩ := List.mem_map.mp he
  have pinned := (CNF.eval_eq_true_iff ..).mp (assumptions_false no) [(ℓ.1,!ℓ.2)]
    (List.mem_map_of_mem (f := fun l => [(l.1,!l.2)]) hℓ)
  simpa [AffineEquation.Holds, Clause.eval_cons, Literal.eval, ← Bool.zero_eq_false] using pinned

def affineImplies (es : XORSAT.System) (r : Clause Nat) : Bool :=
  !XORSAT.solve (es ++ falsifyingEquations r)

theorem affineImplies_sound {es : XORSAT.System} {r : Clause Nat} {a : Nat → Bool}
    (pass : affineImplies es r = true) (model : es.Holds a) : r.eval a = true := by
  cases value : r.eval a
  · have hold : (es ++ falsifyingEquations r).Holds a := fun e he =>
      (List.mem_append.mp he).elim (model e) (falsifyingEquations_holds value e)
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,hold⟩
    simp [affineImplies,yes] at pass
  · rfl

theorem affineImplies_mono {es gs : XORSAT.System} (sub : es ⊆ gs) {r : Clause Nat}
    (answer : affineImplies es r = true) : affineImplies gs r = true := by
  unfold affineImplies at answer ⊢
  cases result : XORSAT.solve (gs ++ falsifyingEquations r)
  · rfl
  · exfalso
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp result
    have em : (es ++ falsifyingEquations r).Holds a := fun e he =>
      model e ((List.mem_append.mp he).elim
        (fun h => List.mem_append_left _ (sub h)) (List.mem_append_right _))
    simp [(XORSAT.solve_eq_true_iff _).mpr ⟨a,em⟩] at answer

theorem certifies_mono {f g : CNF Nat} (sub : f ⊆ g) {r : Clause Nat}
    (answer : certifies f r = true) : certifies g r = true :=
  Probe.trace_scan 2 _ ((Probe.scan_trace 2 _ answer).mono fun _ hr =>
    (List.mem_append.mp hr).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (sub h)))

def keepRow (current : CNF Nat) (old : CNF Nat) (es : XORSAT.System) (r : Clause Nat) : Bool :=
  old.contains r || certifies current r || affineImplies es r

def step (p : Input) (old : CNF Nat) : CNF Nat :=
  let current := p.1 ++ old
  let es := inferred p.2.2 current
  p.2.1.filter (keepRow current old es)

theorem step_sublist (p : Input) (old : CNF Nat) : (step p old).Sublist p.2.1 :=
  List.filter_sublist

theorem step_keeps (p : Input) {old : CNF Nat} (sub : old.Sublist p.2.1) :
    old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,sub,(List.filter_eq_self.mpr ?_).symm⟩
  intro r hr
  simp [keepRow, hr]

theorem step_probed {p : Input} {old : CNF Nat} {r : Clause Nat}
    (offer : r ∈ p.2.1) (proof : certifies (p.1 ++ old) r = true) : r ∈ step p old := by
  apply List.mem_filter.mpr ⟨offer,?_⟩
  simp [keepRow, proof]

theorem step_affine {p : Input} {old : CNF Nat} {r : Clause Nat}
    (offer : r ∈ p.2.1) (proof : affineImplies (inferred p.2.2 (p.1 ++ old)) r = true) :
    r ∈ step p old := by
  apply List.mem_filter.mpr ⟨offer,?_⟩
  simp [keepRow, proof]

theorem step_eval {p : Input} {old : CNF Nat} (sub : old.Sublist p.2.1) (a : Nat → Bool) :
    (p.1 ++ step p old).eval a = (p.1 ++ old).eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply (CNF.eval_eq_true_iff ..).mp model
    exact (List.mem_append.mp hr).elim (List.mem_append_left _)
      (fun ho => List.mem_append_right _ ((step_keeps p sub).subset ho))
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_append.mp hr with base | new
    · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_left _ base)
    · have proof := (List.mem_filter.mp new).2
      change keepRow (p.1 ++ old) old (inferred p.2.2 (p.1 ++ old)) r = true at proof
      simp only [keepRow, Bool.or_eq_true, List.contains_iff_mem] at proof
      rcases proof with (prior | probe) | affine
      · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_right _ prior)
      · exact certifies_sound probe model
      · exact affineImplies_sound affine (inferred_holds model)

def atRound (p : Input) (i : Nat) : CNF Nat := (step p)^[i] []

theorem atRound_succ (p : Input) (i : Nat) : atRound p (i+1) = step p (atRound p i) :=
  Function.iterate_succ_apply' ..

theorem atRound_sublist (p : Input) (i : Nat) : (atRound p i).Sublist p.2.1 := by
  cases i with
  | zero => exact List.nil_sublist _
  | succ i => rw [atRound_succ]; exact step_sublist ..

theorem atRound_mono (p : Input) {i j : Nat} (h : i ≤ j) : (atRound p i).Sublist (atRound p j) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | @step k _ ih => rw [atRound_succ]; exact ih.trans (step_keeps p (atRound_sublist p k))

theorem atRound_eval (p : Input) (i : Nat) (a : Nat → Bool) :
    (p.1 ++ atRound p i).eval a = p.1.eval a := by
  induction i with
  | zero => simp [atRound]
  | succ i ih => rw [atRound_succ, step_eval (atRound_sublist p i), ih]

private theorem length_of_unfixed (p : Input) (i : Nat)
    (h : step p (atRound p i) ≠ atRound p i) : i ≤ (atRound p i).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    have different : step p (atRound p i) ≠ atRound p i := by
      intro eq
      apply h
      rw [atRound_succ, eq, eq]
    have grow := step_keeps p (atRound_sublist p i)
    have size : (atRound p i).length < (step p (atRound p i)).length :=
      Nat.lt_of_not_ge (fun le => different (grow.eq_of_length_le le).symm)
    rw [atRound_succ]
    exact Nat.lt_of_le_of_lt (ih different) size

def close (p : Input) : CNF Nat := atRound p p.2.1.length

theorem close_fixed (p : Input) : step p (close p) = close p := by
  by_contra h
  have full := length_of_unfixed p p.2.1.length h
  have room := (step_sublist p (close p)).length_le
  exact h ((step_keeps p (atRound_sublist p p.2.1.length)).eq_of_length_le
    (room.trans full)).symm

def closedFormula (f : CNF Nat) : CNF Nat := f ++ close (prepare f)

theorem closedFormula_eval (f : CNF Nat) (a : Nat → Bool) : (closedFormula f).eval a = f.eval a :=
  atRound_eval (prepare f) (prepare f).2.1.length a

theorem closedFormula_member (f : CNF Nat) : closedFormula f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ closedFormula f, r.length ≤ 3) ∧ (closedFormula f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  constructor
  · rintro ⟨width, a, model⟩
    exact ⟨fun r hr => width r (List.mem_append_left _ hr), a, (closedFormula_eval f a).symm.trans model⟩
  · rintro ⟨width, a, model⟩
    refine ⟨?_, a, (closedFormula_eval f a).trans model⟩
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact width r old
    · have allowed := mem_shortWords.mp ((atRound_sublist (prepare f) _).subset new)
      exact allowed.1

def reject (f : CNF Nat) : Bool := Probe.emptyRow (close (prepare f))

theorem reject_sound {f : CNF Nat} (h : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have yes : (f ++ close (prepare f)).eval a = true :=
    (atRound_eval (prepare f) (prepare f).2.1.length a).trans model
  have no := (CNF.eval_eq_true_iff ..).mp yes []
    (List.mem_append_right _ ((Probe.emptyRow_iff _).mp h))
  simp at no

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.close_fixed
#print axioms CanonicalResidual.ConsequenceClosure.atRound_eval
#print axioms CanonicalResidual.ConsequenceClosure.reject_sound
