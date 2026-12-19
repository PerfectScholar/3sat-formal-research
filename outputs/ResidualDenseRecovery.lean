import ResidualDenseCoreRelation

/-! Recover crossing clauses, then verify the proposed partial assignment. -/
namespace CanonicalResidual.DenseRecovery

open Cslib.Logic.PL

def hasName (v : Nat) (r : Clause Nat) : Bool := r.any fun l => decide (l.1 = v)

theorem hasName_iff (v : Nat) (r : Clause Nat) : hasName v r = true ↔ ∃ l ∈ r, l.1 = v := by
  simp [hasName,List.any_eq_true]

def triple (h u v : Nat) (r : Clause Nat) : Bool :=
  hasName h r && hasName u r && hasName v r

theorem triple_iff (h u v : Nat) (r : Clause Nat) :
    triple h u v r = true ↔ (∃ l ∈ r, l.1 = h) ∧ (∃ l ∈ r, l.1 = u) ∧ (∃ l ∈ r, l.1 = v) := by
  simp [triple,Bool.and_eq_true,hasName_iff,and_assoc]

def hubTest (f : CNF Nat) (h : Nat) : Bool :=
  let ns := f.distinctVars
  ns.all fun u => ns.all fun v =>
    (u == h) || (v == h) || (u == v) || f.any (triple h u v)

theorem hubTest_iff (f : CNF Nat) (h : Nat) :
    hubTest f h = true ↔ ∀ u ∈ f.vars, ∀ v ∈ f.vars, u ≠ h → v ≠ h → u ≠ v →
      ∃ r ∈ f, triple h u v r = true := by
  classical
  simp only [hubTest,List.all_eq_true,List.any_eq_true,CNF.mem_distinctVars,
    Bool.or_eq_true,beq_iff_eq,or_assoc]
  constructor
  · intro yes u hu v hv uh vh uv
    exact (((yes u hu v hv).resolve_left uh).resolve_left vh).resolve_left uv
  · intro yes u hu v hv
    by_cases uh : u = h
    · exact Or.inl uh
    by_cases vh : v = h
    · exact Or.inr (Or.inl vh)
    by_cases uv : u = v
    · exact Or.inr (Or.inr (Or.inl uv))
    · exact Or.inr (Or.inr (Or.inr (yes u hu v hv uh vh uv)))

def locate (f : CNF Nat) : Option Nat := f.distinctVars.find? (hubTest f)

def negative (r : Clause Nat) : Bool := r.all fun l => !l.2

theorem negative_iff (r : Clause Nat) : negative r = true ↔ ∀ l ∈ r, l.2 = false := by
  simp [negative,List.all_eq_true]

def edge (f : CNF Nat) (h u v : Nat) : Bool :=
  (u != h) && (v != h) && (u != v) && f.any (fun r => triple h u v r && negative r)

theorem edge_iff (f : CNF Nat) (h u v : Nat) :
    edge f h u v = true ↔ u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
      ∃ r ∈ f, triple h u v r = true ∧ negative r = true := by
  simp [edge,Bool.and_eq_true,List.any_eq_true,and_assoc]

def sameBlock (f : CNF Nat) (h u v : Nat) : Bool :=
  (u == v) || edge f h u v ||
    f.distinctVars.any (fun p => edge f h u p && edge f h v p)

theorem sameBlock_iff (f : CNF Nat) (h u v : Nat) :
    sameBlock f h u v = true ↔ u = v ∨ edge f h u v = true ∨
      ∃ w ∈ f.vars, edge f h u w = true ∧ edge f h v w = true := by
  simp [sameBlock,List.any_eq_true,CNF.mem_distinctVars,Bool.or_eq_true,Bool.and_eq_true,or_assoc]

def center (f : CNF Nat) (h u : Nat) : Bool :=
  decide (2 ≤ (f.distinctVars.filter (edge f h u)).length)

def crosses (f : CNF Nat) (h : Nat) (r : Clause Nat) : Bool :=
  !hasName h r &&
    r.all (fun l => r.all (fun q => (l.1 == q.1) || !sameBlock f h l.1 q.1))

theorem crosses_iff (f : CNF Nat) (h : Nat) (r : Clause Nat) :
    crosses f h r = true ↔ (∀ l ∈ r, l.1 ≠ h) ∧
      (∀ l ∈ r, ∀ q ∈ r, l.1 ≠ q.1 → sameBlock f h l.1 q.1 = false) := by
  have avoids : (!hasName h r) = true ↔ ∀ l ∈ r, l.1 ≠ h := by
    constructor
    · intro no l hl e
      simp [(hasName_iff h r).mpr ⟨l,hl,e⟩] at no
    · intro no
      cases hit : hasName h r
      · rfl
      · obtain ⟨l,hl,e⟩ := (hasName_iff h r).mp hit
        exact (no l hl e).elim
  simp only [crosses,Bool.and_eq_true,avoids,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',or_iff_not_imp_left]

def crossingRows (f : CNF Nat) (h : Nat) : CNF Nat := f.filter (crosses f h)

def value (f : CNF Nat) (h v : Nat) : Bool := (v == h) || !center f h v

def pays (f g : CNF Nat) (h : Nat) (r : Clause Nat) : Bool :=
  r.any (fun l => !g.vars.contains l.1 && (value f h l.1 == l.2))

theorem pays_iff (f g : CNF Nat) (h : Nat) (r : Clause Nat) :
    pays f g h r = true ↔ ∃ l ∈ r, l.1 ∉ g.vars ∧ value f h l.1 = l.2 := by
  simp [pays,List.any_eq_true,Bool.and_eq_true]

def verified (f g : CNF Nat) (h : Nat) : Bool :=
  f.all fun r => g.contains r || pays f g h r

def recoverAt (f : CNF Nat) (h : Nat) : Option (CNF Nat) :=
  let g := crossingRows f h
  if verified f g h then some g else none

def recover (f : CNF Nat) : Option (CNF Nat) := (locate f).bind (recoverAt f)

theorem verifies_sat {f g : CNF Nat} {h : Nat} (sub : g ⊆ f)
    (proof : verified f g h = true) : g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    let b (v : Nat) := if v ∈ g.vars then a v else value f h v
    have same : g.eval b = true := by
      rw [CNF.eval_congr (fun v hv => show b v = a v by simp [b,hv])]
      exact model
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp proof r hr) with inside | out
    · exact (CNF.eval_eq_true_iff ..).mp same r (List.contains_iff_mem.mp inside)
    · obtain ⟨l,hl,away,yes⟩ := (pays_iff f g h r).mp out
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [b,away,yes]⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (sub hr)⟩

theorem recover_sound {f g : CNF Nat} (hit : recover f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  cases found : locate f with
  | none => simp [recover,found] at hit
  | some h =>
    rw [recover,found] at hit
    change recoverAt f h = some g at hit
    change (if verified f (crossingRows f h) h then some (crossingRows f h) else none) = some g at hit
    split at hit
    · rename_i checked
      obtain rfl := Option.some.inj hit
      exact verifies_sat (fun _ hr => (List.mem_filter.mp hr).1) checked
    · contradiction

def RowEq (r s : Clause Nat) : Prop := ∀ l, l ∈ r ↔ l ∈ s

def View (g f : CNF Nat) : Prop :=
  (∀ r ∈ g, ∃ s ∈ f, RowEq r s) ∧ (∀ s ∈ f, ∃ r ∈ g, RowEq r s)

theorem View.vars_iff {g f : CNF Nat} (h : View g f) (v : Nat) : v ∈ g.vars ↔ v ∈ f.vars := by
  constructor
  · intro live
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp live
    obtain ⟨s,hs,same⟩ := h.1 r hr
    exact CNF.mem_vars.mpr ⟨s,hs,b,(same _).mp lit⟩
  · intro live
    obtain ⟨s,hs,b,lit⟩ := CNF.mem_vars.mp live
    obtain ⟨r,hr,same⟩ := h.2 s hs
    exact CNF.mem_vars.mpr ⟨r,hr,b,(same _).mpr lit⟩

theorem View.sat_iff {g f : CNF Nat} (h : View g f) : g.Satisfiable ↔ f.Satisfiable := by
  have equal (r s : Clause Nat) (same : RowEq r s) (a : Nat → Bool) : r.eval a = true ↔ s.eval a = true := by
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    exact exists_congr (fun l => and_congr_left' (same l))
  constructor
  · rintro ⟨a,model⟩
    apply Exists.intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro s hs
    obtain ⟨r,hr,eq⟩ := h.2 s hs
    exact (equal r s eq a).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  · rintro ⟨a,model⟩
    apply Exists.intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨s,hs,eq⟩ := h.1 r hr
    exact (equal r s eq a).mpr ((CNF.eval_eq_true_iff ..).mp model s hs)

end CanonicalResidual.DenseRecovery

#print axioms CanonicalResidual.DenseRecovery.recover_sound
