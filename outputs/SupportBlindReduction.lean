import DistinctSupportPins

/-! Preserve witnesses using an occurrence variable for each of the three clause slots. -/
namespace SupportBlindReduction

open Cslib.Logic.PL DistinctSupportPins

abbrev Labels (m : Nat) (V : Type) := V ⊕ ((Fin m × Fin 3) ⊕ Fin 8)

variable {V : Type} {m : Nat}

def source (v : V) : Labels m V := .inl v
def copy (i : Fin m) (j : Fin 3) : Labels m V := .inr (.inl (i, j))
def pad (v : Fin 8) : Labels m V := .inr (.inr v)

def slot (f : CNF V) (i : Fin f.length) (j : Fin 3) : Option (Literal V) :=
  (f.get i)[j.val]?

def buildMain (f : CNF V) (i : Fin f.length) : Clause (Labels f.length V) :=
  [(copy i 0, ((slot f i 0).map Prod.snd).getD true),
   (copy i 1, ((slot f i 1).map Prod.snd).getD true),
   (copy i 2, ((slot f i 2).map Prod.snd).getD true)]

def linksAt (i : Fin m) (j : Fin 3) : Option (Literal V) → CNF (Labels m V)
  | none => [[(copy i j, false), (pad 3, true), (pad 4, true)]]
  | some l =>
    [[(copy i j, false), (source l.1, true), (pad 3, true)],
     [(copy i j, true), (source l.1, false), (pad 4, true)]]

def main (f : CNF V) : CNF (Labels f.length V) :=
  (List.finRange f.length).map (buildMain f)

def wires (f : CNF V) : CNF (Labels f.length V) :=
  (List.finRange f.length).flatMap fun i =>
    (List.finRange 3).flatMap fun j => linksAt i j (slot f i j)

def encoded (f : CNF V) : CNF (Labels f.length V) :=
  (main f ++ wires f) ++ pins.relabel pad

def project (a : Labels m V → Bool) : V → Bool := a ∘ source

def slotValue (a : V → Bool) (l : Option (Literal V)) : Bool :=
  (l.map (fun lit => a lit.1)).getD false

def lift (f : CNF V) (a : V → Bool) : Labels f.length V → Bool
  | .inl v => a v
  | .inr (.inl (i, j)) => slotValue a (slot f i j)
  | .inr (.inr v) => pinWitness v

theorem link_exact (i : Fin m) (j : Fin 3) (l : Option (Literal V)) (a : Labels m V → Bool)
    (p0 : a (pad 3) = false) (p1 : a (pad 4) = false) :
    (linksAt i j l).eval a = true ↔ a (copy i j) = slotValue (project a) l := by
  cases l with
  | none => simp [linksAt, slotValue, p0, p1]
  | some l =>
    cases hc : a (copy i j) <;> cases hs : a (source l.1) <;>
      simp [linksAt, slotValue, project, hc, hs, p0, p1]

private theorem eval_slot (c : Clause V) (a : V → Bool) (j : Nat) :
    (slotValue a c[j]? == (c[j]?.map Prod.snd).getD true) =
      (c[j]?.map (Literal.eval a)).getD false := by
  cases c[j]? <;> simp [slotValue, Literal.eval]

private theorem three_slots (c : Clause V) (a : V → Bool) (width : c.length ≤ 3) :
    ((c[0]?.map (Literal.eval a)).getD false ||
      ((c[1]?.map (Literal.eval a)).getD false ||
        (c[2]?.map (Literal.eval a)).getD false)) = Clause.eval a c := by
  cases c with
  | nil => rfl
  | cons a0 c =>
    cases c with
    | nil => simp
    | cons a1 c =>
      cases c with
      | nil => simp
      | cons a2 c =>
        cases c with
        | nil => simp
        | cons a3 tail =>
          simp at width
          omega

theorem main_exact (f : CNF V) (i : Fin f.length) (a : Labels f.length V → Bool)
    (width : (f.get i).length ≤ 3)
    (agrees : ∀ j : Fin 3, a (copy i j) = slotValue (project a) (slot f i j)) :
    Clause.eval a (buildMain f i) = Clause.eval (project a) (f.get i) := by
  simp only [buildMain, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, agrees]
  change ((slotValue (project a) (f.get i)[0]? == ((f.get i)[0]?.map Prod.snd).getD true) ||
     ((slotValue (project a) (f.get i)[1]? == ((f.get i)[1]?.map Prod.snd).getD true) ||
      (slotValue (project a) (f.get i)[2]? == ((f.get i)[2]?.map Prod.snd).getD true))) = _
  rw [eval_slot, eval_slot, eval_slot]
  exact three_slots _ _ width

theorem lifted_model (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3)
    (a : V → Bool) (model : f.eval a = true) : (encoded f).eval (lift f a) = true := by
  have p0 : lift f a (pad 3) = false := rfl
  have p1 : lift f a (pad 4) = false := rfl
  have sub : project (lift f a) = a := rfl
  have agreeing (i : Fin f.length) (j : Fin 3) :
      lift f a (copy i j) = slotValue (project (lift f a)) (slot f i j) := rfl
  simp only [encoded, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [main, CNF.eval_map_eq_true_iff]
    intro i _
    rw [main_exact f i _ (width _ (List.get_mem f i)) (agreeing i), sub]
    exact (CNF.eval_eq_true_iff _ _).mp model _ (List.get_mem f i)
  · simp only [wires, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies]
    intro i j
    exact (link_exact i j _ _ p0 p1).mpr (agreeing i j)
  · rw [CNF.eval_relabel]
    exact witness_holds

theorem projected_model (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3)
    (a : Labels f.length V → Bool) (model : (encoded f).eval a = true) :
    f.eval (project a) = true := by
  simp only [encoded, CNF.eval_append, Bool.and_eq_true] at model
  obtain ⟨⟨mains, links⟩, gadget⟩ := model
  rw [CNF.eval_relabel] at gadget
  have ⟨p0, p1, _⟩ := pins_force (a ∘ pad) gadget
  have wired (i : Fin f.length) (j : Fin 3) :
      a (copy i j) = slotValue (project a) (slot f i j) := by
    apply (link_exact i j _ _ p0 p1).mp
    simp only [wires, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies] at links
    exact links i j
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c member
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  have good := (CNF.eval_map_eq_true_iff _ _ _).mp mains i (List.mem_finRange _)
  rw [main_exact f i a (width _ (List.get_mem f i)) (wired i)] at good
  exact good

theorem encoding_exact (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3) (a : V → Bool) :
    f.eval a = true ↔ ∃ b, (encoded f).eval b = true ∧ project b = a := by
  constructor
  · intro model
    exact ⟨lift f a, lifted_model f width a model, rfl⟩
  · rintro ⟨b, model, same⟩
    rw [← same]
    exact projected_model f width b model

theorem equisatisfiable (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 3) :
    (encoded f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, model⟩
    exact ⟨project a, projected_model f width a model⟩
  · rintro ⟨a, model⟩
    exact ⟨lift f a, lifted_model f width a model⟩

private theorem flatMap_length_le {A B : Type} (items : List A) (expand : A → List B) (k : Nat)
    (bound : ∀ a ∈ items, (expand a).length ≤ k) :
    (items.flatMap expand).length ≤ items.length * k := by
  induction items with
  | nil => simp
  | cons a tail ih =>
    have head := bound a (by simp)
    have rest := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem encoded_clause_bound (f : CNF V) : (encoded f).length ≤ 7 * f.length + 13 := by
  have wir : (wires f).length ≤ f.length * 6 := by
    unfold wires
    have bounds (i : Fin f.length) :
        ((List.finRange 3).flatMap (fun j => linksAt i j (slot f i j))).length ≤ 6 := by
      have inner := flatMap_length_le (List.finRange 3) (fun j => linksAt i j (slot f i j)) 2 (by
        intro j _
        cases slot f i j <;> simp [linksAt])
      simpa using inner
    have outer := flatMap_length_le (List.finRange f.length)
      (fun i => (List.finRange 3).flatMap (fun j => linksAt i j (slot f i j))) 6
      (fun a _ => bounds a)
    simpa using outer
  simp [encoded, main, CNF.relabel, pins_length]
  omega

end SupportBlindReduction

#print axioms SupportBlindReduction.encoding_exact
#print axioms SupportBlindReduction.equisatisfiable
#print axioms SupportBlindReduction.encoded_clause_bound
