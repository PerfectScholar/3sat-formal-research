import ResidualNAESharedSelectors

/-! Shared squarefree pair coordinates for signed ternary NAE. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity
open SharedSelectors (Lit MixedRow)

def atom (x : Nat) : Nat := 2*x

def pair (x y : Nat) : Nat :=
  if x = y then atom x else 2*Nat.pair (min x y) (max x y)+1

theorem pair_comm (x y : Nat) : pair x y = pair y x := by
  simp only [pair,eq_comm (a := x),min_comm x y,max_comm x y]
  split
  · rename_i h
    subst y
    rfl
  · rfl

def interpret (a : Nat → Bool) (i : Nat) : Bool :=
  if i % 2 = 0 then a (i / 2) else
    let p := Nat.unpair (i / 2)
    a p.1 && a p.2

theorem interpret_atom (a : Nat → Bool) (x : Nat) : interpret a (atom x) = a x := by
  simp [interpret,atom,show 2*x % 2 = 0 by omega,show 2*x / 2 = x by omega]

theorem interpret_pair (a : Nat → Bool) (x y : Nat) : interpret a (pair x y) = (a x && a y) := by
  by_cases h : x = y
  · subst y
    simp [pair,interpret_atom]
  · have code (n : Nat) : (2*n+1) % 2 ≠ 0 ∧ (2*n+1)/2 = n := by omega
    simp only [pair,h,ite_false,interpret,(code _).1,(code _).2,Nat.unpair_pair]
    rcases le_total x y with before | after
    · simp [min_eq_left before,max_eq_right before]
    · simp [min_eq_right after,max_eq_left after,Bool.and_comm]

def addAtom (l m n : Lit) : List Nat := if m.2 = n.2 then [atom l.1] else []

def triangle (l m n : Lit) : AffineEquation Nat :=
  ⟨[pair l.1 m.1,pair l.1 n.1,pair m.1 n.1] ++
    addAtom l m n ++ addAtom m l n ++ addAtom n l m,
    (l.2 == m.2) && (m.2 == n.2)⟩

theorem triangle_exact (a : Nat → Bool) (l m n : Lit) :
    (triangle l m n).Holds (interpret a) ↔ MixedRow a [l,m,n] := by
  rw [SharedSelectors.mixed_three]
  obtain ⟨x,b⟩ := l
  obtain ⟨y,c⟩ := m
  obtain ⟨z,d⟩ := n
  simp only [AffineEquation.Holds,triangle,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,interpret_pair]
  cases b <;> cases c <;> cases d <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [Literal.eval,SharedSelectors.threeMixed,addAtom,interpret_atom,hx,hy,hz] <;> decide

def row (r : Clause Nat) : AffineEquation Nat :=
  triangle (r.getD 0 SharedSelectors.placeholder) (r.getD 1 SharedSelectors.placeholder)
    (r.getD 2 SharedSelectors.placeholder)

def equations (f : CNF Nat) : XORSAT.System := f.map row

theorem equations_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) (a : Nat → Bool) :
    (equations f).Holds (interpret a) ↔ f.evalNAE a = true := by
  rw [SharedSelectors.all_mixed]
  simp only [equations,AffineSystem.Holds,List.forall_mem_map]
  apply forall₂_congr
  intro r used
  obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width r used)
  exact triangle_exact _ _ _ _

def Realizable (m : Nat → Bool) : Prop :=
  ∀ x y, m (pair x y) = (m (atom x) && m (atom y))

theorem realizable_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) :
    (∃ m, (equations f).Holds m ∧ Realizable m) ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨m,hm,law⟩
    let a := m ∘ atom
    refine ⟨a,(equations_exact width a).mp ?_⟩
    have values (l r s : Lit) (i : Nat) (used : i ∈ (triangle l r s).vars) :
        interpret a i = m i := by
      simp only [triangle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
      have unary (x y z : Lit) (hit : i ∈ addAtom x y z) : interpret a i = m i := by
        unfold addAtom at hit
        split at hit
        · obtain rfl := List.mem_singleton.mp hit
          exact interpret_atom _ _
        · simp at hit
      rcases used with (((pairUsed | hl) | hr) | hs)
      · rcases pairUsed with rfl | rfl | rfl <;> rw [interpret_pair,law] <;> rfl
      · exact unary _ _ _ hl
      · exact unary _ _ _ hr
      · exact unary _ _ _ hs
    intro e used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have holds := hm (row r) (List.mem_map_of_mem hr)
    obtain ⟨l,k,n,rfl⟩ := List.length_eq_three.mp (width r hr)
    change (triangle l k n).Holds (interpret a)
    change (triangle l k n).Holds m at holds
    unfold AffineEquation.Holds at holds ⊢
    rw [List.map_congr_left (fun i => values l k n i)]
    exact holds
  · rintro ⟨a,ha⟩
    exact ⟨interpret a,(equations_exact width a).mpr ha,fun x y => by
      rw [interpret_pair,interpret_atom,interpret_atom]⟩

def refutes (f : CNF Nat) : Bool := !(XORSAT.solve (equations f))

theorem refutes_sound {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3)
    (reject : refutes f = true) : ¬ f.NAESatisfiable := by
  rintro ⟨a,model⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨interpret a,(equations_exact width a).mpr model⟩
  simp [refutes,yes] at reject

end CanonicalResidual.NAE.QuadraticMoments
