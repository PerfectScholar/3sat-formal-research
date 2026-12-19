import ResidualTernaryAffineHullSaturation

/-! Two independent affine consequences expose a link contradiction on the next round. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.Cascade

open Cslib.Logic.PL Cslib.Complexity

def frame : Equations := [⟨[1,2,5],false⟩,⟨[3,4,6],false⟩]

def first : Clause Nat := [(1,true),(2,true)]
def second : Clause Nat := [(1,false),(2,false)]
def third : Clause Nat := [(3,false),(4,true)]
def fourth : Clause Nat := [(3,true),(4,false)]
def leftLink : Clause Nat := [(5,false),(7,true)]
def rightLink : Clause Nat := [(7,false),(6,true)]

def rows : Form := [first,second,third,fourth,leftLink,rightLink]

def exampleInput : Context := (frame,rows)

private def indexed (i : Fin 6) : Clause Nat := rows[i.val]'(by simp [rows])

private theorem indexed_of_mem {c : Clause Nat} (used : c ∈ rows) : ∃ i : Fin 6, indexed i = c := by
  obtain ⟨i,small,eq⟩ := List.mem_iff_getElem.mp used
  exact ⟨⟨i,by simpa [rows] using small⟩,eq⟩

private def assignment (mask : Nat) : Assignment := fun v =>
  if v = 0 then false else mask.testBit (v-1)

private def certificate (i j : Fin 6) : Nat × Nat × Nat :=
  if i = 4 ∨ j = 4 then
    if i = 0 ∨ j = 0 then (3,67,81)
    else if i = 5 ∨ j = 5 then (0,100,117)
    else (0,64,81)
  else (17,17,17)

private def checked (i j : Fin 6) : Bool :=
  let w := certificate i j
  decide (Nat.xor (Nat.xor w.1 w.2.1) w.2.2 = 17) &&
    ([w.1,w.2.1,w.2.2] : List Nat).all fun m =>
      PhaseJoin.AffineRows.test frame (assignment m) &&
        ((indexed i).eval (assignment m) && (indexed j).eval (assignment m))

private theorem checked_all : ∀ i j : Fin 6, checked i j = true := by decide +kernel

private theorem mix_target (a b c : Nat) (eq : Nat.xor (Nat.xor a b) c = 17) :
    (fun v => assignment a v + assignment b v + assignment c v) = assignment 17 := by
  funext v
  by_cases zero : v = 0
  · simp [assignment,zero,Bool.add_eq_xor]
  · simp only [assignment,zero,ite_false,Bool.add_eq_xor]
    rw [← Nat.testBit_xor,← Nat.testBit_xor]
    exact congrArg (fun n => Nat.testBit n (v-1)) eq

private theorem first_support (ns : Names) (g : Equations)
    (equiv : ∀ a : Assignment, frame.Holds a → g.Holds a)
    {r s : Clause Nat} (hr : r ∈ rows) (hs : s ∈ rows) :
    (pairSummary ns (g,(r,s))).Holds (assignment 17) := by
  obtain ⟨i,rfl⟩ := indexed_of_mem hr
  obtain ⟨j,rfl⟩ := indexed_of_mem hs
  let w := certificate i j
  have ok : decide (Nat.xor (Nat.xor w.1 w.2.1) w.2.2 = 17) = true ∧
      ([w.1,w.2.1,w.2.2] : List Nat).all (fun m =>
        PhaseJoin.AffineRows.test frame (assignment m) &&
          ((indexed i).eval (assignment m) && (indexed j).eval (assignment m))) = true :=
    Bool.and_eq_true_iff.mp (checked_all i j)
  have point (m : Nat) (hm : m ∈ [w.1,w.2.1,w.2.2]) :
      (pairSummary ns (g,(indexed i,indexed j))).Holds (assignment m) := by
    obtain ⟨base,ins⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 m hm)
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ins
    exact pairSummary_preserves ns (g,(indexed i,indexed j)) (equiv _
      ((PhaseJoin.AffineRows.test_exact ..).mp base)) l r
  have theMix := PhaseJoin.AffineWidthTwo.mix3 (point w.1 (by simp)) (point w.2.1 (by simp))
    (point w.2.2 (by simp))
  rwa [mix_target _ _ _ (of_decide_eq_true ok.1)] at theMix

private theorem base_model : frame.Holds (assignment 17) :=
  (PhaseJoin.AffineRows.test_exact ..).mp (by decide +kernel)

theorem one_pass_lives : rejects exampleInput = false := by
  have model : (strengthen exampleInput).Holds (assignment 17) := by
    apply (holds_append _ _ _).mpr
    refine ⟨fun e used => ?_,base_model⟩
    obtain ⟨⟨r,s⟩,offered,clause⟩ := List.mem_flatMap.mp used
    obtain ⟨hr,hs⟩ := pairs_mem.mp offered
    exact first_support (namesFor exampleInput) frame (fun _ h => h) hr hs e clause
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨_,model⟩
  simp [rejects,live]

theorem first_round_lives : XORSAT.solve (rounds exampleInput 1) = true := by
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨assignment 17,(advance_exact _ _ _).mpr ⟨(initial_exact ..).mpr base_model,fun e used => ?_⟩⟩
  obtain ⟨⟨r,s⟩,offered,clause⟩ := List.mem_flatMap.mp used
  obtain ⟨hr,hs⟩ := pairs_mem.mp offered
  exact first_support (plan exampleInput).1 (initial frame) (fun _ => (initial_exact ..).mpr) hr hs e clause

private theorem first_consequence (e : Eqn) (scope : e.vars ⊆ (plan exampleInput).1)
    {r s : Clause Nat} (hr : r ∈ rows) (hs : s ∈ rows)
    (law : ∀ a : Assignment, frame.Holds a → r.eval a = true → s.eval a = true → e.Holds a)
    {a : Assignment} (model : (rounds exampleInput 1).Holds a) : e.Holds a := by
  have pool := ((advance_exact _ _ _).mp model).2
  apply (pairSummary_complete (plan exampleInput).1 (initial frame,(r,s)) e scope).mpr
    (fun x hx => law x ((initial_exact frame x).mp hx)) a
  exact fun k hk => pool k (List.mem_flatMap.mpr ⟨(r,s),pairs_mem.mpr ⟨hr,hs⟩,hk⟩)

private theorem learns_first :
    ask (compilePair [5] (frame,(first,second))) ⟨[5],true⟩ = true := by decide +kernel

private theorem learns_second :
    ask (compilePair [6] (frame,(third,fourth))) ⟨[6],false⟩ = true := by decide +kernel

private theorem positive_bit {a : Assignment} (alive : (rounds exampleInput 1).Holds a) : a 5 = true := by
  have sc : [5] ⊆ (plan exampleInput).1 := fun x hx => by
    have eq := List.mem_singleton.mp hx
    subst x
    decide +kernel
  have row := first_consequence ⟨[5],true⟩ sc (by simp [rows]) (by simp [rows])
    ((pair_pack_exact [5] (frame,(first,second)) ⟨[5],true⟩ (List.Subset.refl _)).mp learns_first) alive
  exact (Literal.eval_eq_true_iff ..).mp ((PhaseJoin.AffineClauseLearning.pin_exact (5,true) a).mp row)

private theorem negative_bit {a : Assignment} (alive : (rounds exampleInput 1).Holds a) : a 6 = false := by
  have sc : [6] ⊆ (plan exampleInput).1 := fun x hx => by
    have eq := List.mem_singleton.mp hx
    subst x
    decide +kernel
  have row := first_consequence ⟨[6],false⟩ sc (by simp [rows]) (by simp [rows])
    ((pair_pack_exact [6] (frame,(third,fourth)) ⟨[6],false⟩ (List.Subset.refl _)).mp learns_second) alive
  exact (Literal.eval_eq_true_iff ..).mp ((PhaseJoin.AffineClauseLearning.pin_exact (6,false) a).mp row)

theorem second_round_refutes : XORSAT.solve (rounds exampleInput 2) = false := by
  apply Bool.eq_false_iff.mpr
  intro sat
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp sat
  have second : (advance (plan exampleInput) (rounds exampleInput 1)).Holds a := model
  have combined := ((advance_exact _ _ _).mp second).2
  have localSummary : (pairSummary (plan exampleInput).1 (rounds exampleInput 1,(leftLink,rightLink))).Holds a := by
    intro e he
    apply combined
    exact List.mem_flatMap.mpr ⟨(leftLink,rightLink),pairs_mem.mpr
      ⟨by simp [plan,exampleInput,rows],by simp [plan,exampleInput,rows]⟩,he⟩
  have absurd_ := ((pairSummary_complete (plan exampleInput).1
    (rounds exampleInput 1,(leftLink,rightLink)) impossible (fun _ h => (List.not_mem_nil h).elim)).mpr
      (fun b prior left right => by
        have yes : b 7 = true := by simpa [leftLink,Clause.eval,Literal.eval,positive_bit prior] using left
        have no : b 7 = false := by simpa [rightLink,Clause.eval,Literal.eval,negative_bit prior] using right
        exact (Bool.noConfusion (no.symm.trans yes) : False).elim)) a localSummary
  simp [impossible,AffineEquation.Holds,Bool.zero_eq_false] at absurd_

theorem closure_refutes : reject exampleInput = true := by
  unfold reject
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro sat
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp sat
  have prior := (XORSAT.solve_eq_true_iff _).mpr ⟨a,close_refines_round _ 2 a model⟩
  exact Bool.noConfusion (second_round_refutes.symm.trans prior)

theorem separates :
    rejects exampleInput = false ∧ XORSAT.solve (rounds exampleInput 1) = true ∧
      XORSAT.solve (rounds exampleInput 2) = false ∧ reject exampleInput = true :=
  ⟨one_pass_lives,first_round_lives,second_round_refutes,closure_refutes⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.Cascade
