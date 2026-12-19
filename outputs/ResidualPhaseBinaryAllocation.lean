import ResidualPhaseImplicateBasis

namespace CanonicalResidual.ProjectionWidth.Allocation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Group := Nat × (Clause Nat × Clause Nat)
abbrev Plan := Clause Nat × List Group

def requires (ls : Clause Nat) (a : Nat → Bool) : Prop := ∀ l ∈ ls, l.eval a = true

def viable (p : Plan) : Prop := ∃ a choose : Nat → Bool, requires p.1 a ∧
  ∀ g ∈ p.2, requires (if choose g.1 then g.2.2 else g.2.1) a

def dataName (n : Nat) : Nat := 2 * n

def choiceName (n : Nat) : Nat := 2 * n + 1

def lit (l : Literal Nat) : Literal Nat := (dataName l.1, l.2)

def linked (g : Group) (side : Bool) : CNF Nat :=
  (if side then g.2.2 else g.2.1).map fun l => [(choiceName g.1, !side), lit l]

def encode (p : Plan) : CNF Nat :=
  (p.1.map fun l => [lit l]) ++ p.2.flatMap (fun g => linked g false ++ linked g true)

theorem width (p : Plan) : ∀ r ∈ encode p, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with single | double
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp single
    simp
  · obtain ⟨g, _, row⟩ := List.mem_flatMap.mp double
    have each (b : Bool) (used : r ∈ linked g b) : r.length ≤ 2 := by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp used
      simp
    exact (List.mem_append.mp row).elim (each false) (each true)

theorem size (p : Plan) :
    (encode p).length = p.1.length + (p.2.map (fun g => g.2.1.length + g.2.2.length)).sum := by
  simp only [encode, List.length_append, List.length_map, List.length_flatMap, linked, Bool.false_eq_true,
    ↓reduceIte]

private theorem linked_iff (g : Group) (b : Bool) (a : Nat → Bool) :
    (linked g b).eval a = true ↔ a (choiceName g.1) = b →
      requires (if b then g.2.2 else g.2.1) (a ∘ dataName) := by
  simp only [linked, CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, lit,
    Function.comp_apply, Bool.or_eq_true, beq_iff_eq, requires]
  cases b <;> cases a (choiceName g.1) <;> simp

theorem eval_encode (p : Plan) (a : Nat → Bool) : (encode p).eval a = true ↔
    requires p.1 (a ∘ dataName) ∧
    ∀ g ∈ p.2, requires (if a (choiceName g.1) then g.2.2 else g.2.1) (a ∘ dataName) := by
  rw [encode, CNF.eval_append, Bool.and_eq_true]
  apply and_congr
  · simp only [CNF.eval_map_eq_true_iff, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, lit,
      Function.comp_apply, requires]
  · rw [CNF.eval_eq_true_iff]
    simp only [List.mem_flatMap, forall_exists_index, and_imp]
    constructor
    · intro all g hg
      have block := (CNF.eval_eq_true_iff ..).mpr fun r hr => all r g hg hr
      obtain ⟨a0, a1⟩ := Bool.and_eq_true_iff.mp (show ((linked g false).eval a && (linked g true).eval a) = true by
        rwa [← CNF.eval_append])
      cases use : a (choiceName g.1)
      · exact (linked_iff g false a).mp a0 use
      · exact (linked_iff g true a).mp a1 use
    · intro all r g hg hr
      have block := all g hg
      refine (List.mem_append.mp hr).elim (fun h => ?_) (fun h => ?_)
      · apply (CNF.eval_eq_true_iff ..).mp ((linked_iff g false a).mpr ?_) r h
        intro take
        simpa only [take] using block
      · apply (CNF.eval_eq_true_iff ..).mp ((linked_iff g true a).mpr ?_) r h
        intro take
        simpa only [take] using block

def check (p : Plan) : Bool := TwoSAT.solve (encode p)

theorem check_spec (p : Plan) : check p = true ↔ viable p := by
  rw [check, TwoSAT.solve_eq_true_iff_mem, mem_TwoSAT, and_iff_right (width p)]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ dataName, a ∘ choiceName, (eval_encode p a).mp ha⟩
  · rintro ⟨a, choose, units, groups⟩
    let set (n : Nat) := if n % 2 = 0 then a (n/2) else choose (n/2)
    have data : set ∘ dataName = a := funext fun n => by
      change set (2*n) = a n
      have div : 2*n/2 = n := by omega
      have even : (2*n)%2 = 0 := by omega
      simp [set, div, even]
    have selector : ∀ n, set (choiceName n) = choose n := fun n => by
      change set (2*n+1) = choose n
      have div : (2*n+1)/2 = n := by omega
      simp [set, div]
    refine ⟨set, (eval_encode p set).mpr ?_⟩
    simpa only [data, selector] using And.intro units groups

abbrev encLit := BatchBinary.encLit
abbrev encRow := BatchBinary.encRow
abbrev encGroup := encPair encNat (encPair encRow encRow)
abbrev encPlan := encPair encRow (encList encGroup)

private theorem lit_poly : ComputableInPolyTime lit encLit encLit := by
  have scale : ComputableInPolyTime dataName encNat encNat := binary_mul' (const 2) id'
  exact (scale.comp (fst encNat encBool)).prod (snd encNat encBool)

private theorem linked_poly (b : Bool) : ComputableInPolyTime (fun g => linked g b) encGroup encCNF := by
  let ctx := fst encGroup encLit
  have key := binary_add' (binary_mul' (const 2) ctx.fst') (const 1)
  have tagged := key.prod (const (!b) (encOut := encBool))
  have row := cons' tagged (cons' (lit_poly.comp (snd encGroup encLit)) (const ([] : Clause Nat)))
  cases b
  · exact mapWithInput (f := fun (g : Group) (l : Literal Nat) => [(choiceName g.1, true), lit l])
      (snd encNat (encPair encRow encRow)).fst' row
  · exact mapWithInput (f := fun (g : Group) (l : Literal Nat) => [(choiceName g.1, false), lit l])
      (snd encNat (encPair encRow encRow)).snd' row

theorem encode_poly : ComputableInPolyTime encode encPlan encCNF := by
  have row := cons' lit_poly (const ([] : Clause Nat))
  have units := (map row).comp (fst encRow (encList encGroup))
  have each := listAppend' (linked_poly false) (linked_poly true)
  have groups := flatMapWithInput (f := fun (_ : Plan) g => linked g false ++ linked g true)
    (snd encRow (encList encGroup)) (each.comp (snd encPlan encGroup))
  exact (listAppend' units groups).of_enc_eq (fun _ => rfl)

theorem check_poly : ComputableInPolyTime check encPlan encBool :=
  TwoSAT.computableInPolyTime_solve.comp encode_poly

end CanonicalResidual.ProjectionWidth.Allocation

#print axioms CanonicalResidual.ProjectionWidth.Allocation.check_spec
#print axioms CanonicalResidual.ProjectionWidth.Allocation.check_poly
