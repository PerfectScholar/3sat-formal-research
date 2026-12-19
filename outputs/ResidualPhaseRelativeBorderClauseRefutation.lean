import ResidualPhaseRelativeBorderForcedBatchNative

/-! Strengthen a row by refuting its remaining literals in a restricted 2-CNF. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PhaseSubclause (removeLiteral)

def refutes (f : CNF Nat) (pins : Clause Nat) : Bool :=
  !TwoSAT.solve (HornHull.binaryPart (f.restrictList pins))

theorem refutes_single (f : CNF Nat) (l : Literal Nat) :
    refutes f [Unate.flip l] = ForcedBatch.rejects f l := rfl

private theorem apply_same {pins : Clause Nat} {a : Nat → Bool} (agrees : ∀ l∈pins, a l.1 = l.2) :
    CNF.applyAssignList pins a = a := by
  induction pins with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.applyAssignList_cons,ih (fun v hv => agrees v (List.mem_cons_of_mem _ hv)),
      ← agrees l List.mem_cons_self,Function.update_eq_self]

theorem refutes_sound {f : CNF Nat} {pins : Clause Nat} (no : refutes f pins=true)
    {a : Nat → Bool} (model : f.eval a=true) : ¬ ∀ l∈pins, a l.1=l.2 := by
  intro agrees
  have restricted : (f.restrictList pins).eval a=true := by
    rw [CNF.eval_restrictList,apply_same agrees,model]
  let binary := HornHull.binaryPart (f.restrictList pins)
  have yes : binary.eval a=true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp restricted r (List.mem_filter.mp hr).1
  have decides : TwoSAT.solve binary=true := (TwoSAT.solve_eq_true_iff_mem binary).mpr
    ⟨Obstruction.binary_width _,a,yes⟩
  change (!TwoSAT.solve binary)=true at no
  simp [decides] at no

def canDrop (f : CNF Nat) (r : Clause Nat) (l : Literal Nat) : Bool :=
  if Learn.canDrop f r l then true else refutes f ((removeLiteral r l).map Unate.flip)

theorem accepts_previous {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hit : Learn.canDrop f r l=true) : canDrop f r l=true := by simp [canDrop,hit]

theorem accepts_refutation {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (hit : refutes f ((removeLiteral r l).map Unate.flip)=true) : canDrop f r l=true := by
  simp [canDrop,hit]

theorem drop_exact {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (used : r∈f)
    (hit : canDrop f r l=true) {a : Nat → Bool} (model : f.eval a=true) :
    (removeLiteral r l).eval a=true := by
  by_cases localHit : Learn.canDrop f r l=true
  · exact Learn.drop_exact used localHit model
  · have no : refutes f ((removeLiteral r l).map Unate.flip)=true := by
      simpa [canDrop,localHit] using hit
    apply Bool.eq_true_of_not_eq_false
    intro fails
    apply refutes_sound no model
    intro q hq
    obtain ⟨⟨v,b⟩,used,rfl⟩ := List.mem_map.mp hq
    have opposite : a v ≠ b := by
      intro on
      have yes := (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),used,on⟩
      rw [fails] at yes
      contradiction
    change a v=(!b)
    cases b <;> cases av : a v <;> simp_all

def shorten (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  (r.find? (canDrop f r)).elim r (removeLiteral r)

theorem shorten_sublist (f : CNF Nat) (r : Clause Nat) : (shorten f r).Sublist r := by
  cases hit : r.find? (canDrop f r) with
  | none => simp [shorten,hit]
  | some l =>
    rw [shorten,hit]
    exact List.filter_sublist

theorem shorten_sound {f : CNF Nat} {r : Clause Nat} (used : r∈f) {a : Nat → Bool}
    (model : f.eval a=true) : (shorten f r).eval a=true := by
  cases hit : r.find? (canDrop f r) with
  | none => simpa [shorten,hit] using (CNF.eval_eq_true_iff ..).mp model r used
  | some l => simpa [shorten,hit] using drop_exact used (List.find?_some hit) model

def sweep (f : CNF Nat) : CNF Nat := f.map (shorten f)

theorem sweep_eval (f : CNF Nat) (a : Nat → Bool) : (sweep f).eval a=f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro valid r hr
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp (valid _ (List.mem_map_of_mem hr))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(shorten_sublist f r).subset hl,on⟩
  · intro valid r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact shorten_sound hc ((CNF.eval_eq_true_iff ..).mpr valid)

private theorem row_bits (f : CNF Nat) (r : Clause Nat) :
    (BatchBinary.encRow (shorten f r)).length ≤ (BatchBinary.encRow r).length :=
  length_encList_sublist BatchBinary.encLit (shorten_sublist f r)

theorem sweep_bits (f : CNF Nat) : Minimum.bits (sweep f) ≤ Minimum.bits f :=
  length_encList_map_le BatchBinary.encRow BatchBinary.encRow (fun r _ => row_bits f r)

theorem sweep_strict {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (used : r∈f) (inside : l∈r)
    (hit : canDrop f r l=true) : Minimum.bits (sweep f) < Minimum.bits f := by
  cases choice : r.find? (canDrop f r) with
  | none =>
    have no := List.find?_eq_none.mp choice l inside
    rw [hit] at no
    contradiction
  | some v =>
    apply Learn.map_bits_strict BatchBinary.encRow (fun c _ => row_bits f c)
    refine ⟨r,used,Learn.sublist_bits_strict BatchBinary.encLit (shorten_sublist f r) ?_⟩
    have off : v∉shorten f r := by simp [shorten,choice,removeLiteral]
    intro eq
    exact off (eq.symm ▸ List.mem_of_find?_eq_some choice)

def Ready (f : CNF Nat) : Prop := ∀ r∈f, ∀ l∈r, canDrop f r l=false

theorem sweep_fixed_iff (f : CNF Nat) : sweep f=f ↔ Ready f := by
  constructor
  · intro same r hr l hl
    apply Bool.eq_false_of_not_eq_true
    intro hit
    have less := sweep_strict hr hl hit
    rw [same] at less
    omega
  · intro ready
    have same : f.map (shorten f)=f.map id := List.map_congr_left (fun r hr => by
      have no : r.find? (canDrop f r) = none :=
        List.find?_eq_none.mpr (fun l hl => by simp [ready r hr l hl])
      simp [shorten,no])
    exact same.trans (List.map_id f)

theorem sweep_width {f : CNF Nat} (wide : ∀ r∈f, r.length≤3) : ∀ r∈sweep f, r.length≤3 := by
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact (shorten_sublist f c).length_le.trans (wide c hc)

theorem sweep_vars (f : CNF Nat) : (sweep f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,b,(shorten_sublist f c).subset lit⟩)

theorem denied_width {r : Clause Nat} {l : Literal Nat} (wide : r.length≤3) (inside : l∈r) :
    ((removeLiteral r l).map Unate.flip).length≤2 := by
  rw [List.length_map]
  have distinct : removeLiteral r l ≠ r := by
    intro same
    have off : l∉removeLiteral r l := by simp [removeLiteral]
    exact off (same.symm ▸ inside)
  have sub : (removeLiteral r l).Sublist r := List.filter_sublist
  have shorter := lt_of_le_of_ne sub.length_le (fun eq => distinct (sub.eq_of_length eq))
  omega

end CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation
