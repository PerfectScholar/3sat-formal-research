import ResidualNAEQuadraticSignedBalanceArticulationClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryContract

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances encVertices)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def moveLit (p : Key) (b : Bool) (l : Vertex) : Vertex :=
  if l.1=p.2 then (p.1,l.2 ^^ b) else l

def moveRow (p : Key) (b : Bool) (r : Vertices) : Vertices := r.map (moveLit p b)
def contract (p : Key) (b : Bool) (rs : Balances) : Balances := rs.map (moveRow p b)

theorem move_eval (p : Key) (b : Bool) (a : Nat→Bool) (h : edgeBit a p=b) (l : Vertex) :
    (moveLit p b l).eval a=l.eval a := by
  by_cases eq : l.1=p.2
  · rcases l with ⟨x,s⟩
    change x=p.2 at eq
    subst x
    cases h1 : a p.1 <;> cases h2 : a p.2 <;> cases b <;> cases s <;>
      simp_all [edgeBit,moveLit,Literal.eval]
  · simp [moveLit,eq]

theorem move_tally (p : Key) (b : Bool) (a : Nat→Bool) (h : edgeBit a p=b) (r : Vertices) :
    tally a (moveRow p b r)=tally a r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    change tally a (moveLit p b l::moveRow p b ls)=_
    rw [tally_cons,tally_cons,ih]
    unfold sign
    rw [move_eval p b a h l]

theorem move_avoids (p : Key) (b : Bool) (different : p.1≠p.2) (l : Vertex) :
    (moveLit p b l).1≠p.2 := by
  unfold moveLit
  split <;> simp_all

def extend (p : Key) (b : Bool) (a : Nat→Bool) : Nat→Bool :=
  Function.update a p.2 (a p.1 ^^ b)

theorem extend_relation (p : Key) (b : Bool) (a : Nat→Bool) (different : p.1≠p.2) :
    edgeBit (extend p b a) p=b := by
  unfold extend edgeBit
  rw [Function.update_of_ne different,Function.update_self]
  cases a p.1 <;> cases b <;> rfl

theorem contract_exact (p : Key) (b : Bool) (different : p.1≠p.2) (rs : Balances) :
    (∃ a : Nat→Bool,HoldsBalances a (contract p b rs))↔
      ∃ a : Nat→Bool,HoldsBalances a rs ∧ edgeBit a p=b := by
  constructor
  · rintro ⟨a,fit⟩
    let t := extend p b a
    have rel := extend_relation p b a different
    refine ⟨t,?_,rel⟩
    intro r rm
    have moved : moveRow p b r∈contract p b rs := List.mem_map_of_mem rm
    have agree (l : Vertex) (lm : l∈moveRow p b r) : t l.1=a l.1 := by
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp lm
      exact Function.update_of_ne (move_avoids p b different q) _ _
    have eq := Components.tally_agree t a (moveRow p b r) agree
    rw [move_tally p b t rel r] at eq
    rw [eq]
    exact fit _ moved
  · rintro ⟨a,fit,rel⟩
    refine ⟨a,?_⟩
    intro r rm
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
    rw [move_tally p b a rel q]
    exact fit q qm

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev P := encPin

theorem move_lit_poly : ComputableInPolyTime (fun q : Pin×Vertex=>moveLit q.1.1 q.1.2 q.2)
    (encPair P L) L := by
  let p := fst P L
  let l := snd P L
  let same := beq l.fst' p.fst'.snd'
  let new := p.fst'.fst'.prod (bool_xor.comp (l.snd'.prod p.snd'))
  refine (same.ite new l).of_enc_eq ?_
  intro q
  by_cases h : q.2.1=q.1.1.2 <;> simp [moveLit,h,Function.comp_apply]

theorem move_row_poly : ComputableInPolyTime (fun q : Pin×Vertices=>moveRow q.1.1 q.1.2 q.2)
    (encPair P R) R :=
  mapWithInput (f:=fun (p : Pin×Vertices) l=>moveLit p.1.1 p.1.2 l) (snd P R)
    (move_lit_poly.comp ((fst (encPair P R) L).fst'.prod (snd (encPair P R) L)))

theorem contract_poly : ComputableInPolyTime (fun q : Pin×Balances=>contract q.1.1 q.1.2 q.2)
    (encPair P RS) RS :=
  mapWithInput (f:=fun (p : Pin×Balances) r=>moveRow p.1.1 p.1.2 r) (snd P RS)
    (move_row_poly.comp ((fst (encPair P RS) R).fst'.prod (snd (encPair P RS) R)))

#print axioms contract_exact
#print axioms contract_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryContract
