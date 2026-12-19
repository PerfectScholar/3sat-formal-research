import ResidualNAEQuadraticSignedBalanceWidePortParityRow

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def boundary (root : Nat) (ns : List Nat) : Vertices :=
  (if ns.length%2=0 then [] else [(root,true)])++ns.map fun x=>(x,true)

def row (root base : Nat) (ns : List Nat) (b : Bool) : Vertices :=
  ParityRow.row (boundary root ns) base b

def relation (root : Nat) (ns : List Nat) (b : Bool) (a : Nat→Bool) : Prop :=
  (ns.countP (Articulation.normalize root a))%2=target b

theorem boundary_length (root : Nat) (ns : List Nat) :
    (boundary root ns).length=ns.length+ns.length%2 := by
  by_cases even : ns.length%2=0
  · simp [boundary,even]
  · simp [boundary,even]
    omega

theorem boundary_even (root : Nat) (ns : List Nat) : (boundary root ns).length%2=0 := by
  rw [boundary_length]
  omega

theorem boundary_scope (root base : Nat) (ns : List Nat) (hr : root<base)
    (scope : ∀ x∈ns,x<base) (l : Vertex) (lm : l∈boundary root ns) : l.1<base := by
  rcases List.mem_append.mp lm with head|tail
  · by_cases even : ns.length%2=0
    · simp [even] at head
    · simp [even] at head
      subst l
      exact hr
  · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp tail
    exact scope x xm

theorem positive_count (ns : List Nat) (a : Nat→Bool) :
    (ns.map fun x=>(x,true)).countP (Literal.eval a)=ns.countP a := by
  rw [List.countP_map]
  have eq : Literal.eval a ∘ (fun x : Nat=>(x,true))=a := by
    funext x
    cases h : a x <;> simp [Literal.eval,h]
  rw [eq]

theorem boundary_count (root : Nat) (ns : List Nat) (a : Nat→Bool) :
    ((boundary root ns).countP (Literal.eval a))%2=
      (ns.countP (Articulation.normalize root a))%2 := by
  have complement := List.length_eq_countP_add_countP a (l:=ns)
  have negEq : (fun x=>decide (¬a x=true))=fun x=>!a x := by
    funext x
    cases a x <;> simp
  rw [negEq] at complement
  have normFalse (h : a root=false) : Articulation.normalize root a=a := by
    funext x
    simp [Articulation.normalize,h]
  have normTrue (h : a root=true) : Articulation.normalize root a=fun x=>!a x := by
    funext x
    simp [Articulation.normalize,h]
  by_cases even : ns.length%2=0
  · cases hr : a root with
    | false => rw [boundary,ite_eq_left even,List.nil_append,positive_count,normFalse hr]
    | true =>
      rw [boundary,ite_eq_left even,List.nil_append,positive_count,normTrue hr]
      omega
  · cases hr : a root with
    | false =>
      rw [boundary,ite_eq_right even,List.singleton_append,List.countP_cons,positive_count,normFalse hr]
      simp [Literal.eval,hr]
    | true =>
      rw [boundary,ite_eq_right even,List.singleton_append,List.countP_cons,positive_count,normTrue hr]
      simp [Literal.eval,hr]
      omega

theorem projected_exact (root base : Nat) (ns : List Nat) (a : Nat→Bool) (b : Bool)
    (nonempty : 0<ns.length) (hr : root<base) (scope : ∀ x∈ns,x<base) :
    (∃ c : Nat→Bool,(∀ x<base,c x=a x) ∧ |tally c (row root base ns b)|≤1)↔relation root ns b a := by
  have enough : 2≤(boundary root ns).length := by rw [boundary_length]; omega
  rw [row,ParityRow.projected_exact _ _ _ _ (boundary_even root ns) enough (boundary_scope root base ns hr scope)]
  exact Eq.congr_left (boundary_count root ns a)

theorem row_length (root base : Nat) (ns : List Nat) (b : Bool) :
    (row root base ns b).length≤2*(ns.length+1) := by
  have h := ParityRow.row_length (boundary root ns) base b
  rw [boundary_length] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem list_parity (ns : List Nat) (a : Nat→Bool) :
    (ns.countP a)%2=target (ns.map a).sum := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons,List.map_cons,List.sum_cons]
    cases h : a x <;> cases hs : (xs.map a).sum <;> simp [hs,target,Bool.add_eq_xor] at ih ⊢ <;> omega

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev R := encVertices
private abbrev J := encPair N Ns
private abbrev I := encPair N (encPair N (encPair Ns B))

theorem boundary_poly : ComputableInPolyTime
    (fun q : Nat×List Nat=>boundary q.1 q.2) J R := by
  let ns := snd N Ns
  let root := (fst N Ns).prod (const (encOut:=B) true)
  let literals := (map ((id' (encIn:=N)).prod (const (encOut:=B) true))).comp ns
  let even := beq (binary_mod' ((length_list_binary N).comp ns) (const 2)) (const 0)
  refine (even.ite literals (cons' root literals)).of_enc_eq ?_
  intro q
  by_cases h : q.2.length%2=0 <;> simp [boundary,h,Function.comp_apply]

theorem row_poly : ComputableInPolyTime
    (fun q : Nat×Nat×List Nat×Bool=>row q.1 q.2.1 q.2.2.1 q.2.2.2) I R := by
  let root := fst N (encPair N (encPair Ns B))
  let ctx := snd N (encPair N (encPair Ns B))
  let boundary' := boundary_poly.comp (root.prod ctx.snd'.fst')
  exact ParityRow.row_poly.comp (boundary'.prod (ctx.fst'.prod ctx.snd'.snd'))

#print axioms boundary_count
#print axioms projected_exact
#print axioms row_length
#print axioms list_parity
#print axioms row_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Relative
