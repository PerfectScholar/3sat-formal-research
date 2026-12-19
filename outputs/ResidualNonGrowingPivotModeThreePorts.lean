import ResidualNonGrowingPivotModeInterfaces

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreePorts

open Cslib.Logic.PL

/-- The union of the two possible extensions over the fourth literal. -/
def relation (a b c : Bool) : Prop :=
  ∃ d : Bool, weight a + weight b + weight c + weight d = 2

theorem relation_iff (a b c : Bool) :
    relation a b c ↔ a ≠ b ∨ b ≠ c := by
  cases a <;> cases b <;> cases c <;> simp [relation,Bool.exists_bool,weight]

theorem packet_projection (p q r v : Lit)
    (outside : p.1 ≠ v.1 ∧ q.1 ≠ v.1 ∧ r.1 ≠ v.1) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (∀ n ≠ v.1, b n = a n) ∧ (packet (p,q,r) v).eval b = true) ↔
      relation (p.eval a) (q.eval a) (r.eval a) := by
  constructor
  · rintro ⟨b,agree,mod⟩
    have h := (packet_count (p,q,r) v b).mp mod
    refine ⟨v.eval b,?_⟩
    have eq (l : Lit) (away : l.1 ≠ v.1) : l.eval b = l.eval a := by
      simp [Literal.eval,agree l.1 away]
    simpa only [eq p outside.1,eq q outside.2.1,eq r outside.2.2] using h
  · rintro ⟨d,h⟩
    let b := Function.update a v.1 (if d then v.2 else !v.2)
    have eq (l : Lit) (away : l.1 ≠ v.1) : l.eval b = l.eval a := by
      simp [b,Literal.eval,Function.update_of_ne away]
    have here : v.eval b = d := by
      cases d <;> cases hb : v.2 <;> simp [b,Literal.eval,hb]
    refine ⟨b,fun _ other => Function.update_of_ne other _ _,(packet_count (p,q,r) v b).mpr ?_⟩
    simpa only [eq p outside.1,eq q outside.2.1,eq r outside.2.2,here] using h

private theorem mapSum_three (ls : List (Fin 3)) (a b c : Fin 3 → Bool) :
    (ls.map fun v => a v + b v + c v).sum =
      (ls.map a).sum + (ls.map b).sum + (ls.map c).sum := by
  induction ls with
  | nil => rfl
  | cons v ls ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

private theorem closed_three (F : AffineSystem (Fin 3)) {a b c : Fin 3 → Bool}
    (ha : F.Holds a) (hb : F.Holds b) (hc : F.Holds c) :
    F.Holds (fun v => a v + b v + c v) := by
  intro row used
  have x := ha row used
  have y := hb row used
  have z := hc row used
  unfold AffineEquation.Holds at x y z ⊢
  rw [mapSum_three,x,y,z,BooleanRing.add_self,zero_add]

def three (a : Fin 3 → Bool) : Prop := relation (a 0) (a 1) (a 2)

theorem no_exact_XOR : ¬ ∃ F : AffineSystem (Fin 3), ∀ a : Fin 3 → Bool, F.Holds a ↔ three a := by
  rintro ⟨F,exact⟩
  let a (i : Fin 3) : Bool := i == 0
  let b (i : Fin 3) : Bool := i == 1
  let c (i : Fin 3) : Bool := i == 2
  have ha := (exact a).mpr (show three a from ⟨true,by decide +kernel⟩)
  have hb := (exact b).mpr (show three b from ⟨true,by decide +kernel⟩)
  have hc := (exact c).mpr (show three c from ⟨true,by decide +kernel⟩)
  have notThree : ¬ three (fun v => a v + b v + c v) := by
    unfold three
    rw [relation_iff]
    decide +kernel
  exact notThree ((exact _).mp (closed_three F ha hb hc))

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreePorts
