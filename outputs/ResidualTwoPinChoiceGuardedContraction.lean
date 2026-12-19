import ResidualTwoPinChoiceChainsNative

/-! Eliminate private head and tail names before assigning either selector.
The signed constraints on a private name can be read directly from the query. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)

set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

abbrev Gated := Pair × Packet
abbrev Pins := Clause Nat

def lookup (pins : Pins) (n : Nat) : Option Bool :=
  (pins.find? (fun l => l.1 == n)).map Prod.snd

def unitRows (pins : Pins) : CNF Nat := pins.map fun l => [l]

theorem unitRows_exact (pins : Pins) (a : Assignment) :
    (unitRows pins).eval a = true ↔ ∀ l ∈ pins,a l.1 = l.2 := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro fit l used
    have hit := fit [l] (List.mem_map.mpr ⟨l,used,rfl⟩)
    simpa [Clause.eval_cons,Literal.eval] using hit
  · intro fit r used
    obtain ⟨l,present,rfl⟩ := List.mem_map.mp used
    simp [Clause.eval_cons,Literal.eval,fit _ present]

theorem lookup_agrees {pins : Pins} {a : Assignment} (fit : (unitRows pins).eval a = true)
    (n : Nat) : (lookup pins n).getD (a n) = a n := by
  unfold lookup
  cases hit : pins.find? (fun l => l.1 == n) with
  | none => rfl
  | some l =>
    have atKey := beq_iff_eq.mp (List.find?_some (p := fun l : Literal Nat => l.1 == n) hit)
    have bit := (unitRows_exact _ _).mp fit l (List.mem_of_find?_eq_some hit)
    rw [atKey] at bit
    exact bit.symm

theorem lookup_pinned {pins : Pins} {a : Assignment} (fit : (unitRows pins).eval a = true)
    {n : Nat} {b : Bool} (fixed : lookup pins n = some b) : a n = b := by
  simpa only [fixed,Option.getD_some] using (lookup_agrees fit n).symm

theorem lookup_eq_some_of_mem {pins : Pins} {a : Assignment} (fit : (unitRows pins).eval a = true)
    {l : Literal Nat} (used : l ∈ pins) : lookup pins l.1 = some l.2 := by
  cases hit : lookup pins l.1 with
  | some b =>
    rw [← lookup_pinned fit hit,(unitRows_exact _ _).mp fit _ used]
  | none =>
    unfold lookup at hit
    cases found : pins.find? (fun q => q.1 == l.1) with
    | none => exact ((List.find?_eq_none.mp found) l used (beq_self_eq_true _)).elim
    | some q => simp [found] at hit

def guard (p : Pair) : Clause Nat := [(p.1,false),(p.2,false)]

def suffix (k : Packet) : Clause Nat := [k.2.2.1,k.2.2.2]

def emit (g : Gated) (h t : Option Bool) : CNF Nat :=
  if h == some false then
    if t == some true then [guard g.1,suffix g.2] else [guard g.1]
  else if t == some true then [suffix g.2]
  else if t == some false then
    if h == some true then [[g.2.2.1]] else [guard g.1 ++ [g.2.2.1]]
  else if h == some true then [clause g.2] else [guard g.1 ++ clause g.2]

def active (p : Pair) (a : Assignment) : Bool := a p.1 && a p.2

def residualBit (on first last : Bool) (h t : Option Bool) : Bool :=
  if h == some false then
    if t == some true then !on && last else !on
  else if t == some true then last
  else if t == some false then
    if h == some true then first else !on || first
  else if h == some true then first || last else !on || (first || last)

def chainBit (on first last h t : Bool) : Bool :=
  (!on || h) && ((!h || first || t) && (!t || last))

def headChoice (on : Bool) (h : Option Bool) : Bool := h.getD on

def tailChoice (on first : Bool) (h t : Option Bool) : Bool :=
  t.getD (headChoice on h && !first)

private theorem boolean_forward :
    ∀ (on first last : Bool) (h t : Option Bool) (x y : Bool),
      h.getD x = x → t.getD y = y → chainBit on first last x y = true →
        residualBit on first last h t = true := by decide +kernel

private theorem boolean_backward :
    ∀ (on first last : Bool) (h t : Option Bool),
      residualBit on first last h t = true →
        chainBit on first last (headChoice on h) (tailChoice on first h t) = true := by decide +kernel

theorem emit_width (g : Gated) (h t : Option Bool) :
    ∀ r ∈ emit g h t,r.length ≤ 5 := by
  rcases g with ⟨p,k⟩
  rcases h with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    simp [emit,guard,suffix,clause]

theorem emit_eval (g : Gated) (h t : Option Bool) (a : Assignment) :
    (emit g h t).eval a = residualBit (active g.1 a) (g.2.2.1.eval a)
      ((suffix g.2).eval a) h t := by
  rcases h with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    cases p : a g.1.1 <;> cases q : a g.1.2 <;>
      simp [emit,residualBit,guard,clause,suffix,active,CNF.eval_cons,Clause.eval_cons,
        Literal.eval,p,q]

theorem chain_eval (g : Gated) (a : Assignment) :
    (gadgetRows g.1 g.2).eval a = chainBit (active g.1 a) (g.2.2.1.eval a)
      ((suffix g.2).eval a) (a g.2.1.1) (a g.2.1.2) := by
  cases p : a g.1.1 <;> cases q : a g.1.2 <;> cases x : a g.2.1.1 <;>
    cases y : a g.2.1.2 <;>
      simp [gadgetRows,top,middle,bottom,CNF.eval_cons,Clause.eval_cons,Literal.eval,suffix,
        chainBit,active,p,q,x,y]

theorem emit_from_chain (g : Gated) (pins : Pins) {a : Assignment}
    (fixed : (unitRows pins).eval a = true)
    (found : (gadgetRows g.1 g.2).eval a = true) :
    (emit g (lookup pins g.2.1.1) (lookup pins g.2.1.2)).eval a = true := by
  rw [chain_eval] at found
  rw [emit_eval]
  exact boolean_forward _ _ _ _ _ _ _ (lookup_agrees fixed _) (lookup_agrees fixed _) found

theorem emit_choices (g : Gated) (pins : Pins) {a : Assignment}
    (found : (emit g (lookup pins g.2.1.1) (lookup pins g.2.1.2)).eval a = true) :
    let on := active g.1 a
    let first := g.2.2.1.eval a
    let h := lookup pins g.2.1.1
    let t := lookup pins g.2.1.2
    chainBit on first ((suffix g.2).eval a) (headChoice on h) (tailChoice on first h t) = true := by
  rw [emit_eval] at found
  exact boolean_backward _ _ _ _ _ found

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction
