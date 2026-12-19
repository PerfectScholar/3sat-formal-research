import ResidualNAEQuadraticSignedBalanceWidePortPaddingBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def target (b : Bool) : Nat := if b then 1 else 0

def slots (n : Nat) (b : Bool) : Nat := n/2-target b

def admissible (n k c : Nat) : Prop :=
  ∃ j≤k,|2*((c+2*j:Nat):Int)-((n+2*k:Nat):Int)|≤1

theorem exact_count (n c : Nat) (b : Bool) (even : n%2=0) (enough : 2≤n) (bound : c≤n) :
    admissible n (slots n b) c↔c%2=target b := by
  cases b with
  | false =>
    simp only [slots,target,Bool.false_eq_true,ite_false,Nat.sub_zero]
    constructor
    · rintro ⟨j,jh,fit⟩
      have h := abs_le.mp fit
      omega
    · intro parity
      refine ⟨(n-c)/2,by omega,?_⟩
      apply abs_le.mpr
      omega
  | true =>
    simp only [slots,target,ite_true]
    constructor
    · rintro ⟨j,jh,fit⟩
      have h := abs_le.mp fit
      omega
    · intro parity
      refine ⟨(n-1-c)/2,by omega,?_⟩
      apply abs_le.mpr
      omega

theorem slots_minimal (n k : Nat) (b : Bool) (even : n%2=0) (enough : 2≤n)
    (correct : ∀ c≤n,admissible n k c↔c%2=target b) : slots n b≤k := by
  cases b with
  | false =>
    have yes := (correct 0 (by omega)).mpr (by rfl)
    obtain ⟨j,hj,fit⟩ := yes
    have h := abs_le.mp fit
    simp only [slots,target,Bool.false_eq_true,ite_false,Nat.sub_zero]
    omega
  | true =>
    have yes := (correct 1 (by omega)).mpr (by rfl)
    obtain ⟨j,hj,fit⟩ := yes
    have h := abs_le.mp fit
    simp only [slots,target,ite_true]
    omega

def doubled (base k : Nat) : Vertices := Padding.helpers base k++Padding.helpers base k

def row (r : Vertices) (base : Nat) (b : Bool) : Vertices := r++doubled base (slots r.length b)

theorem doubled_length (base k : Nat) : (doubled base k).length=2*k := by
  simp [doubled,Padding.helper_length,Nat.two_mul]

theorem doubled_count (a : Nat→Bool) (base k : Nat) :
    (doubled base k).countP (Literal.eval a)=2*(Padding.helpers base k).countP (Literal.eval a) := by
  simp [doubled,List.countP_append,Nat.two_mul]

theorem projected_exact (r : Vertices) (a : Nat→Bool) (base : Nat) (b : Bool)
    (even : r.length%2=0) (enough : 2≤r.length) (scope : ∀ l∈r,l.1<base) :
    (∃ c : Nat→Bool,(∀ x<base,c x=a x) ∧ |tally c (row r base b)|≤1)↔
      (r.countP (Literal.eval a))%2=target b := by
  rw [←exact_count r.length _ b even enough (List.countP_le_length ..)]
  constructor
  · rintro ⟨c,same,fit⟩
    have count := Padding.count_agree r c a (fun l lm=>same l.1 (scope l lm))
    refine ⟨(Padding.helpers base (slots r.length b)).countP (Literal.eval c),?_,?_⟩
    · simpa [Padding.helper_length] using
        (List.countP_le_length (p:=Literal.eval c) (l:=Padding.helpers base (slots r.length b)))
    · simpa [row,tally,List.countP_append,count,doubled_count,doubled_length] using fit
  · rintro ⟨j,hj,fit⟩
    let c := Padding.extend a base j
    have same : ∀ x<base,c x=a x := fun x hx=>by simp [c,Padding.extend,hx]
    have count := Padding.count_agree r c a (fun l lm=>same l.1 (scope l lm))
    have helpers := Padding.helper_count a base (slots r.length b) j hj
    exact ⟨c,same,by simpa [row,tally,List.countP_append,count,doubled_count,doubled_length,c,helpers] using fit⟩

theorem row_length (r : Vertices) (base : Nat) (b : Bool) :
    (row r base b).length≤2*r.length := by
  simp only [row,List.length_append,doubled_length,slots]
  omega

theorem row_scope (r : Vertices) (base : Nat) (b : Bool) (scope : ∀ l∈r,l.1<base)
    (l : Vertex) (lm : l∈row r base b) : l.1<base+slots r.length b := by
  rcases List.mem_append.mp lm with old|fresh
  · have h := scope l old
    omega
  · have used : l∈Padding.helpers base (slots r.length b) := by
      simpa [doubled] using fresh
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp used
    have h := List.mem_range.mp jm
    simp only
    omega

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev I := encPair R (encPair N B)

theorem row_poly : ComputableInPolyTime
    (fun q : Vertices×Nat×Bool=>row q.1 q.2.1 q.2.2) I R := by
  let r := fst R (encPair N B)
  let ctx := snd R (encPair N B)
  let half := unary_div' ((length_list L).comp r) (const 2)
  let amount := unary_sub' half (ctx.snd'.ite (const (encOut:=U) 1) (const 0))
  let hs := Padding.Bank.helpers_poly.comp (ctx.fst'.prod amount)
  exact listAppend' r (listAppend' hs hs)

#print axioms exact_count
#print axioms slots_minimal
#print axioms projected_exact
#print axioms row_length
#print axioms row_scope
#print axioms row_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow
