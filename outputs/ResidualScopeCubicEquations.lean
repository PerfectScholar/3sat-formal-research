import ResidualScopeCubicCoordinates

/-! Add the excluded all-true corner and the first variable multiples of the NAE equations. -/
namespace CanonicalResidual.NAE.CubicMoments

open Cslib.Logic.PL Cslib.Complexity
open SharedSelectors (Lit MixedRow)
open QuadraticMoments (atom pair)

abbrev SignedTriple := Lit × Lit × Lit

def args (r : Clause Nat) : SignedTriple :=
  (r.getD 0 SharedSelectors.placeholder,r.getD 1 SharedSelectors.placeholder,
    r.getD 2 SharedSelectors.placeholder)

def emit (b : Bool) (v : Nat) : List Nat := if b then [v] else []

def corner (t : SignedTriple) : AffineEquation Nat :=
  let x := t.1
  let y := t.2.1
  let z := t.2.2
  ⟨[triple x.1 y.1 z.1] ++
    emit (!x.2) (lower (pair y.1 z.1)) ++ emit (!y.2) (lower (pair x.1 z.1)) ++
    emit (!z.2) (lower (pair x.1 y.1)) ++
    emit (!y.2 && !z.2) (lower (atom x.1)) ++ emit (!x.2 && !z.2) (lower (atom y.1)) ++
    emit (!x.2 && !y.2) (lower (atom z.1)), !x.2 && !y.2 && !z.2⟩

def multiple (t : SignedTriple) (v : Nat) : AffineEquation Nat :=
  let x := t.1
  let y := t.2.1
  let z := t.2.2
  ⟨[triple v x.1 y.1,triple v x.1 z.1,triple v y.1 z.1] ++
    emit (y.2 == z.2) (lower (pair v x.1)) ++ emit (x.2 == z.2) (lower (pair v y.1)) ++
    emit (x.2 == y.2) (lower (pair v z.1)) ++ emit ((x.2 == y.2) && (y.2 == z.2)) (lower (atom v)),
    false⟩

def liftEquation (q : AffineEquation Nat) : AffineEquation Nat := ⟨q.vars.map lower,q.rhs⟩

theorem liftEquation_exact (q : AffineEquation Nat) (a : Nat → Bool) :
    (liftEquation q).Holds (realize a) ↔ q.Holds (QuadraticMoments.interpret a) := by
  simp only [liftEquation,AffineEquation.Holds,List.map_map,Function.comp_def,realize_lower]

theorem corner_exact (a : Nat → Bool) (l m n : Lit) :
    (corner (l,m,n)).Holds (realize a) ↔ ((l.eval a && m.eval a) && n.eval a) = false := by
  obtain ⟨x,b⟩ := l
  obtain ⟨y,c⟩ := m
  obtain ⟨z,d⟩ := n
  simp only [corner,AffineEquation.Holds,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,realize_triple]
  cases b <;> cases c <;> cases d <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [emit,Literal.eval,realize_atom,realize_pair,hx,hy,hz] <;> decide

set_option maxHeartbeats 700000 in
theorem multiple_exact (a : Nat → Bool) (l m n : Lit) (v : Nat) :
    (multiple (l,m,n) v).Holds (realize a) ↔ (a v = true → MixedRow a [l,m,n]) := by
  rw [SharedSelectors.mixed_three]
  obtain ⟨x,b⟩ := l
  obtain ⟨y,c⟩ := m
  obtain ⟨z,d⟩ := n
  simp only [multiple,AffineEquation.Holds,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,realize_triple]
  cases b <;> cases c <;> cases d <;> cases hv : a v <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [emit,Literal.eval,SharedSelectors.threeMixed,realize_atom,realize_pair,hv,hx,hy,hz] <;> decide

def consequences (vs : List Nat) (r : Clause Nat) : XORSAT.System :=
  let t := args r
  corner t :: vs.map (multiple t)

def equations (f : CNF Nat) : XORSAT.System :=
  (QuadraticMoments.equations f).map liftEquation ++ f.flatMap (consequences (CNF.distinctVars f))

theorem retains_quadratic {f : CNF Nat} {a : Nat → Bool} (ok : (equations f).Holds a) :
    (QuadraticMoments.equations f).Holds (a ∘ lower) := by
  intro q hq
  have one := ok (liftEquation q) (List.mem_append_left _ (List.mem_map_of_mem hq))
  simpa only [AffineEquation.Holds,liftEquation,List.map_map] using one

theorem equations_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) (a : Nat → Bool) :
    (equations f).Holds (realize a) ↔ f.evalNAE a = true := by
  constructor
  · intro ok
    have base := retains_quadratic ok
    have eq : realize a ∘ lower = QuadraticMoments.interpret a := funext (realize_lower a)
    rw [eq] at base
    exact (QuadraticMoments.equations_exact width a).mp base
  · intro good
    have base := (QuadraticMoments.equations_exact width a).mpr good
    intro e seen
    rcases List.mem_append.mp seen with old | extra
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp old
      exact (liftEquation_exact q a).mpr (base q hq)
    · obtain ⟨r,hr,back⟩ := List.mem_flatMap.mp extra
      have mixed := SharedSelectors.all_mixed.mp good r hr
      obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width r hr)
      change e ∈ corner (l,m,n) :: (CNF.distinctVars f).map (multiple (l,m,n)) at back
      rcases List.mem_cons.mp back with rfl | mult
      · apply (corner_exact ..).mpr
        have checked := (SharedSelectors.mixed_three ..).mp mixed
        cases hl : l.eval a <;> cases hm : m.eval a <;> cases hn : n.eval a <;>
          simp [SharedSelectors.threeMixed,hl,hm,hn] at checked ⊢
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp mult
        exact (multiple_exact ..).mpr (fun _ => mixed)

def refutes (f : CNF Nat) : Bool := !(XORSAT.solve (equations f))

theorem refutes_sound {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3)
    (bad : refutes f = true) : ¬ f.NAESatisfiable := by
  rintro ⟨a,ha⟩
  have model := (equations_exact width a).mpr ha
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨realize a,model⟩
  simp [refutes,yes] at bad

theorem system_count (f : CNF Nat) :
    (equations f).length = f.length * (2 + (CNF.distinctVars f).length) := by
  simp [equations,QuadraticMoments.equations,consequences,List.length_flatMap,Function.comp_def,
    Nat.mul_add,Nat.mul_comm,Nat.mul_succ]
  omega

end CanonicalResidual.NAE.CubicMoments
