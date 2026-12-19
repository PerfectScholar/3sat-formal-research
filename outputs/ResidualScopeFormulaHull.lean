import ResidualScopeClauseHull
import AffineUnionRecognition

/-! The affine readout of an entire formula factors through the common scope of its effective clauses. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula

open Cslib.Logic.PL
open Partial (HasHit)
open AffineUnionRecognition (Closed InCover xorThree)

def models (f : CNF Nat) : Set (Nat → Bool) := {a | f.eval a = true}

def Readable (f : CNF Nat) : Prop :=
  ∃ read : AffineSubspace Field (Bits Nat) → Prop, ∀ rows,
    read (summary raw rows) ↔ HasHit rows (models f)

theorem cover_complement (f : CNF Nat) :
    (models f)ᶜ = {a | InCover f a} := by
  ext a
  change (¬ f.eval a = true) ↔ f.eval a = false
  cases f.eval a <;> decide

private theorem eval_xor (a b c : Nat → Bool) :
    raw (xorThree a b c) = raw a - raw b + raw c := by
  have law : ∀ x y z : Bool, encodeBit ((x ^^ y) ^^ z) =
      encodeBit x - encodeBit y + encodeBit z := by decide
  exact funext fun v => law (a v) (b v) (c v)

theorem closed_iff_readable (f : CNF Nat) : Closed f ↔ Readable f := by
  unfold Readable
  rw [raw_read_iff_span,cover_complement]
  constructor
  · intro closed
    let flat : AffineSubspace Field (Bits Nat) := {
      carrier := raw '' {a | InCover f a}
      smul_vsub_vadd_mem' := by
        intro k _ _ _ hx hy hz
        obtain ⟨a,ha,rfl⟩ := hx
        obtain ⟨b,hb,rfl⟩ := hy
        obtain ⟨c,hc,rfl⟩ := hz
        have two : ∀ v : Field, v = 0 ∨ v = 1 := by decide
        rcases two k with rfl | rfl
        · exact ⟨c,hc,by simp⟩
        · exact ⟨xorThree a b c,closed a b c ha hb hc,by
            simpa only [one_smul,vsub_eq_sub,vadd_eq_add] using eval_xor a b c⟩ }
    change (↑(affineSpan Field (↑flat : Set (Bits Nat))) : Set (Bits Nat)) = ↑flat
    rw [AffineSubspace.affineSpan_coe]
  · intro exact_ a b c ha hb hc
    let hull := summary raw {a | InCover f a}
    have put (x : Nat → Bool) (yes : InCover f x) : raw x ∈ hull :=
      subset_affineSpan Field _ ⟨x,yes,rfl⟩
    have closed := hull.smul_vsub_vadd_mem (1 : Field) (put a ha) (put b hb) (put c hc)
    have inner : raw (xorThree a b c) ∈ hull := by
      rw [eval_xor]
      simpa only [one_smul,vsub_eq_sub,vadd_eq_add] using closed
    obtain ⟨x,yes,eq⟩ := Eq.mp (congrArg (fun S : Set (Bits Nat) => raw (xorThree a b c) ∈ S) exact_) inner
    exact raw_injective eq ▸ yes

def effective (f : CNF Nat) : CNF Nat := f.filter (fun r => !(taut r))

theorem effective_mem {f : CNF Nat} {r : Clause Nat} :
    r ∈ effective f ↔ r ∈ f ∧ taut r = false := by
  simp [effective]

theorem effective_eval (f : CNF Nat) (a : Nat → Bool) : (effective f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro good r used
    cases ht : taut r
    · exact good r (effective_mem.mpr ⟨used,ht⟩)
    · cases h : r.eval a
      · have present : a ∈ bad r := h
        rw [taut_bad_empty ht] at present
        exact False.elim present
      · rfl
  · intro good r used
    exact good r (effective_mem.mp used).1

theorem effective_closed (f : CNF Nat) : Closed (effective f) ↔ Closed f := by
  simp only [Closed,InCover,effective_eval]

theorem cover_row (f : CNF Nat) (a : Nat → Bool) :
    InCover f a ↔ ∃ r ∈ f, a ∈ bad r := by
  change f.eval a = false ↔ _
  have answer : f.eval a = false ↔ ¬ f.eval a = true := by cases f.eval a <;> decide
  rw [answer,CNF.eval_eq_true_iff]
  push Not
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  change (¬ r.eval a = true) ↔ r.eval a = false
  cases r.eval a <;> decide

theorem hasName_iff {r : Clause Nat} {v : Nat} :
    hasName r v = true ↔ v ∈ names r := by
  simp [hasName,List.any_eq_true,mem_names]

def common (f : CNF Nat) (v : Nat) : Bool := f.all (fun r => hasName r v)

theorem common_iff {f : CNF Nat} {v : Nat} :
    common f v = true ↔ ∀ r ∈ f, v ∈ names r := by
  simp [common,List.all_eq_true,hasName_iff]

theorem bad_respects {r : Clause Nat} {a b : Nat → Bool}
    (same : ∀ i ∈ names r, a i = b i) (badRow : a ∈ bad r) : b ∈ bad r := by
  apply (bad_iff r b).mpr
  intro l used
  rw [← same l.1 (mem_names.mpr ⟨l,used,rfl⟩)]
  exact (bad_iff r a).mp badRow l used

theorem base_bad {r : Clause Nat} (clean : taut r = false) : base r ∈ bad r :=
  (bad_iff r (base r)).mpr (fun _ => base_at_lit clean)

/-- One falsifying cube gives all changes outside its scope, including simultaneous changes. -/
theorem move_outside_clause {f : CNF Nat} (closed : Closed f)
    {r : Clause Nat} (used : r ∈ f) (clean : taut r = false)
    {a b : Nat → Bool} (in_ : InCover f a) (match_ : ∀ i ∈ names r, a i = b i) :
    InCover f b := by
  let u := base r
  let w : Nat → Bool := fun i => if i ∈ names r then u i else (b i ^^ a i) ^^ u i
  have h₁ : u ∈ bad r := base_bad clean
  have h₂ : w ∈ bad r := bad_respects (fun i hi => by simp [w,hi]) h₁
  have comb := closed w u a ((cover_row f w).mpr ⟨r,used,h₂⟩)
    ((cover_row f u).mpr ⟨r,used,h₁⟩) in_
  have same : xorThree w u a = b := by
    funext i
    by_cases hi : i ∈ names r
    · have cancel : ∀ x y : Bool, ((x ^^ x) ^^ y) = y := by decide
      simpa only [xorThree,w,hi,ite_true,cancel] using match_ i hi
    · have cancel : ∀ x y z : Bool, ((((x ^^ y) ^^ z) ^^ z) ^^ y) = x := by decide
      simp only [xorThree,w,hi,ite_false,cancel]
  rwa [same] at comb

private theorem free_changes {f : CNF Nat} (closed : Closed f)
    (clean : ∀ r ∈ f, taut r = false) (S : Finset Nat)
    (except : ∀ i ∈ S, common f i = false) {a : Nat → Bool} (in_ : InCover f a) (b : Nat → Bool) :
    InCover f (fun i => if i ∈ S then b i else a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using in_
  | @insert i S absent ih =>
    have earlier := ih (fun j hj => except j (Finset.mem_insert_of_mem hj))
    have no := except i (Finset.mem_insert_self i S)
    have notAll : ¬ ∀ r ∈ f, i ∈ names r := by
      intro all
      have hit := common_iff.mpr all
      rw [no] at hit
      contradiction
    push Not at notAll
    obtain ⟨r,used,free⟩ := notAll
    apply move_outside_clause closed used (clean r used) earlier
    intro j hj
    have distinct : j ≠ i := fun eq => free (by simpa only [← eq] using hj)
    simp [Finset.mem_insert,distinct]

theorem closed_common_cylinders {f : CNF Nat} (closed : Closed f)
    (clean : ∀ r ∈ f, taut r = false) (nonempty : f ≠ []) {a b : Nat → Bool}
    (in_ : InCover f a) (agree : ∀ i, common f i = true → a i = b i) : InCover f b := by
  classical
  obtain ⟨r,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  let S := (names r).filter (fun i => common (r :: tail) i = false)
  -- Make the finitely many noncommon changes inside the first clause's scope first.
  have patched := free_changes closed clean S (fun _ h => (Finset.mem_filter.mp h).2) in_ b
  apply move_outside_clause closed List.mem_cons_self (clean r List.mem_cons_self) patched
  intro i hi
  cases flag : common (r :: tail) i
  · have inside : i ∈ S := Finset.mem_filter.mpr ⟨hi,flag⟩
    simp [inside]
  · have outside : i ∉ S := by simp [S,flag]
    simpa only [outside,ite_false] using agree i flag

theorem no_common_closed_iff_unsat {f : CNF Nat} (clean : ∀ r ∈ f, taut r = false)
    (nonempty : f ≠ []) (noCommon : ∀ v, common f v = false) : Closed f ↔ ¬ f.Satisfiable := by
  constructor
  · intro closed sat
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil f nonempty
    have start := (cover_row f (base r)).mpr ⟨r,used,base_bad (clean r used)⟩
    obtain ⟨a,yes⟩ := sat
    have bad := closed_common_cylinders closed clean nonempty start
      (b := a) (fun v h => by rw [noCommon v] at h; contradiction)
    exact Bool.false_ne_true (bad.symm.trans yes)
  · intro no _ _ _ _ _ _
    unfold InCover
    cases result : f.eval _
    · rfl
    · exact False.elim (no ⟨_,result⟩)

theorem empty_closed : Closed ([] : CNF Nat) := by
  intro _ _ _ h
  simp [InCover] at h

end CanonicalResidual.PinSummary.ClauseHull.Formula
