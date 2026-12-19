import ResidualNAEChainProjection

/-! The ordered chain is printable by independent reads at a bounded set of positions. -/
namespace CanonicalResidual.NAEChain.Executable

open Cslib.Logic.PL

abbrev Input := Clause Nat × Nat

def fallback : Literal Nat := (0,true)

def atIndex (p : Input) (i : Nat) : Clause Nat :=
  [if i = 0 then p.1.getD 0 fallback else (p.2+i-1,false),
   p.1.getD (i+1) fallback,
   if i+3 = p.1.length then p.1.getD (i+2) fallback else (p.2+i,true)]

def print (p : Input) : CNF Nat := (List.range (p.1.length-2)).flatMap fun i => pair (atIndex p i)

private theorem index_succ (x y z : Literal Nat) (rest : Clause Nat) (start i : Nat) :
    atIndex (x::y::z::rest,start) (i+1) = atIndex ((start,false)::z::rest,start+1) i := by
  have last : i+1+3 = (x::y::z::rest).length ↔ i+3 = ((start,false)::z::rest).length := by
    simp only [List.length_cons]
    omega
  have helper : start+(i+1) = start+1+i := by omega
  simp only [atIndex,last,helper,Nat.succ_ne_zero,ite_false,List.getD_cons_succ]
  by_cases same : i = 0 <;> simp [same]

theorem print_eq (k start : Nat) (r : Clause Nat) (size : r.length = k+3) :
    print (r,start) = NAEChain.formula k start r := by
  induction k generalizing start r with
  | zero =>
    obtain ⟨x,y,z,rest,rfl⟩ := three_prefix r (by omega)
    have restEmpty : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at size
      omega
    subst rest
    rfl
  | succ k ih =>
    obtain ⟨x,y,z,rest,rfl⟩ := three_prefix r (by omega)
    have sizeTail : ((start,false)::z::rest).length = k+3 := by
      simp only [List.length_cons] at size ⊢
      omega
    have front : atIndex (x::y::z::rest,start) 0 = [x,y,(start,true)] := by
      have nonFinal : 3 ≠ (x::y::z::rest).length := by omega
      simp only [atIndex,Nat.zero_add,Nat.add_zero,ite_true,ite_eq_right nonFinal,
        List.getD_cons_zero,List.getD_cons_succ]
    rw [NAEChain.formula,← ih (start+1) _ sizeTail]
    have tailLen : ((start,false)::z::rest).length-2 = k+1 := by omega
    have fullLen : (x::y::z::rest).length-2 = (k+1)+1 := by omega
    simp only [print,fullLen,tailLen,List.range_succ_eq_map (n := k+1),List.flatMap_cons,List.flatMap_map,
      front,index_succ]

end CanonicalResidual.NAEChain.Executable

#print axioms CanonicalResidual.NAEChain.Executable.print_eq
