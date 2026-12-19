import ResidualParallelProjection

/-! A connected two-terminal region can hide a 3-SAT instance in one phase. -/
namespace CanonicalResidual.TwoTerminalHardPhase

open Cslib.Logic.PL

def terminals : TwoTerminal.Ends := (0,1)

def liftedName (v : Nat) : Nat := 4*v + 4

def selector (l : Literal Nat) : Nat := 4*l.1 + (if l.2 then 6 else 5)

def moved (l : Literal Nat) : Literal Nat := (liftedName l.1,l.2)

def switchRow : Clause Nat := [(0,true),(1,true),(2,false)]

def packet : Clause Nat → CNF Nat
  | [] => [[(2,true)]]
  | l :: tail => [[(2,true),moved l,(selector l,true)],(selector l,false) :: tail.map moved]

def build (f : CNF Nat) : CNF Nat := switchRow :: f.flatMap packet

private theorem moved_eval (a : Nat → Bool) (l : Literal Nat) :
    (moved l).eval a = l.eval (fun v => a (liftedName v)) := rfl

private theorem tail_eval (a : Nat → Bool) (tail : Clause Nat) :
    Clause.eval a (tail.map moved) = tail.eval (fun v => a (liftedName v)) := by
  induction tail with
  | nil => rfl
  | cons l rest ih => simp only [List.map_cons,Clause.eval_cons,moved_eval,ih]

private theorem packet_sound (a : Nat → Bool) (r : Clause Nat) (accepted : (packet r).eval a = true) :
    a 2 = true ∨ r.eval (fun v => a (liftedName v)) = true := by
  cases r with
  | nil => simpa [packet] using accepted
  | cons l tail =>
    cases enabled : a 2 <;> cases bit : a (selector l) <;>
      simp_all [packet,Clause.eval_cons,Literal.eval,moved,tail_eval]

private def witness (a : Nat → Bool) (x y : Bool) (n : Nat) : Bool :=
  if n = 0 then x else if n = 1 then y else if n = 2 then x || y else
  let value := a (n/4-1)
  if n % 4 = 0 then value else
    !((x || y) || (value == decide (n % 4 = 2)))

private theorem witness_name (a : Nat → Bool) (x y : Bool) (v : Nat) :
    witness a x y (liftedName v) = a v := by
  have high : 2 < liftedName v := by unfold liftedName; omega
  have div : liftedName v / 4 - 1 = v := by unfold liftedName; omega
  have mod : liftedName v % 4 = 0 := by unfold liftedName; omega
  have n0 : liftedName v ≠ 0 := by omega
  have n1 : liftedName v ≠ 1 := by omega
  have n2 : liftedName v ≠ 2 := by omega
  simp [witness,n0,n1,n2,mod,div]

private theorem witness_selector (a : Nat → Bool) (x y : Bool) (l : Literal Nat) :
    witness a x y (selector l) = !((x || y) || l.eval a) := by
  obtain ⟨v,b⟩ := l
  have high : 2 < selector (v,b) := by cases b <;> simp [selector]
  have div : selector (v,b) / 4 - 1 = v := by cases b <;> simp [selector] <;> omega
  have rem : selector (v,b) % 4 = if b then 2 else 1 := by cases b <;> simp [selector]
  have n0 : selector (v,b) ≠ 0 := by omega
  have n1 : selector (v,b) ≠ 1 := by omega
  have n2 : selector (v,b) ≠ 2 := by omega
  cases b <;> simp [witness,n0,n1,n2,rem,div,Literal.eval]

private theorem packet_lifts (a : Nat → Bool) (x y : Bool) (r : Clause Nat)
    (good : (x || y) = true ∨ r.eval a = true) : (packet r).eval (witness a x y) = true := by
  have agree : (fun v => witness a x y (liftedName v)) = a := funext (witness_name a x y)
  cases r with
  | nil => simpa [packet,witness] using good
  | cons l tail =>
    have ht := tail_eval (witness a x y) tail
    rw [agree] at ht
    have hx : witness a x y 2 = (x || y) := by simp [witness]
    have hl : (moved l).eval (witness a x y) = l.eval a := (moved_eval _ _).trans (by rw [agree])
    have hs := witness_selector a x y l
    simp only [packet,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
      Bool.and_true,Bool.or_false,hl,ht]
    change ((witness a x y 2 == true || (l.eval a || (witness a x y (selector l) == true))) &&
      (witness a x y (selector l) == false || Clause.eval a tail)) = true
    rw [hx,hs]
    cases enable : (x || y) <;> cases first : l.eval a <;> cases rest : Clause.eval a tail <;> simp_all [Clause.eval_cons]

theorem boundary_relation (f : CNF Nat) (x y : Bool) :
    (∃ a : Nat → Bool, a 0 = x ∧ a 1 = y ∧ (build f).eval a = true) ↔
      (x || y) = true ∨ f.Satisfiable := by
  constructor
  · rintro ⟨a,hx,hy,model⟩
    by_cases easy : (x || y) = true
    · exact Or.inl easy
    · apply Or.inr
      have switched := (CNF.eval_eq_true_iff ..).mp model switchRow (by simp [build])
      have g : a 2 = false := by
        cases x <;> cases y <;> simp_all [switchRow,Clause.eval_cons,Literal.eval]
      refine ⟨fun v => a (liftedName v),(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
      have tail : CNF.eval a (f.flatMap packet) = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro q hq
        exact (CNF.eval_eq_true_iff ..).mp model q (List.mem_cons_of_mem _ hq)
      exact (packet_sound a r ((CNF.eval_flatMap_eq_true_iff ..).mp tail r hr)).resolve_left (by simp [g])
  · intro available
    have every : ∃ a, ∀ r ∈ f, (x || y) = true ∨ r.eval a = true := by
      rcases available with easy | ⟨a,model⟩
      · exact ⟨fun _ => false,fun _ _ => Or.inl easy⟩
      · exact ⟨a,fun r hr => Or.inr ((CNF.eval_eq_true_iff ..).mp model r hr)⟩
    obtain ⟨a,all⟩ := every
    refine ⟨witness a x y,by simp [witness],by simp [witness],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r present
    rcases List.mem_cons.mp present with rfl | inPackets
    · cases x <;> cases y <;> simp [switchRow,witness,Clause.eval_cons,Literal.eval]
    · have tail : CNF.eval (witness a x y) (f.flatMap packet) = true :=
        (CNF.eval_flatMap_eq_true_iff ..).mpr (fun q used => packet_lifts a x y q (all q used))
      exact (CNF.eval_eq_true_iff ..).mp tail r inPackets

theorem built_satisfiable (f : CNF Nat) : (build f).Satisfiable := by
  obtain ⟨a,_,_,model⟩ := (boundary_relation f true false).mpr (Or.inl rfl)
  exact ⟨a,model⟩

theorem built_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ build f, r.length ≤ 3 := by
  intro r present
  rcases List.mem_cons.mp present with rfl | emitted
  · exact le_rfl
  · obtain ⟨q,hq,casesQ⟩ := List.mem_flatMap.mp emitted
    cases q with
    | nil =>
      obtain rfl : r = [(2,true)] := by simpa [packet] using casesQ
      decide
    | cons l tail =>
      have qWidth := width _ hq
      simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at casesQ
      rcases casesQ with rfl | rfl
      · exact le_rfl
      · simpa only [List.length_cons,List.length_map] using qWidth

end CanonicalResidual.TwoTerminalHardPhase

#print axioms CanonicalResidual.TwoTerminalHardPhase.boundary_relation
#print axioms CanonicalResidual.TwoTerminalHardPhase.built_satisfiable
