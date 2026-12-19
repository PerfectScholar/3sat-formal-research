import ResidualNAEQuadraticSignedBalanceWidePortPaddingBankNative
import BoundaryStates

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open BoundaryStates (Fits)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Cube := Vertices
abbrev Cover := List Cube

def Denied (root : Nat) (cs : Cover) (a : Nat→Bool) : Prop :=
  ∃ c∈cs,Fits (Articulation.normalize root a) c

def Clear (root : Nat) (cs : Cover) (a : Nat→Bool) : Prop := ¬Denied root cs a

def anchor (root : Nat) (c : Cube) : Vertices :=
  if c.isEmpty then [(root,true),(root,true),(root,true)]
  else if c.length=1 then [(root,true),(root,true)] else [(root,true)]

def flip (l : Vertex) : Vertex := (l.1,!l.2)

def row (root : Nat) (c : Cube) : Vertices := anchor root c++c.map flip

theorem mem_anchor (root : Nat) (c : Cube) (l : Vertex) :
    l∈anchor root c↔l=(root,true) := by
  by_cases empty : c.isEmpty
  · simp [anchor,empty]
  · by_cases one : c.length=1 <;> simp [anchor,empty,one]

theorem row_length (root : Nat) (c : Cube) : (row root c).length=max 3 (c.length+1) := by
  by_cases empty : c.isEmpty
  · have nil := List.isEmpty_iff.mp empty
    simp [row,anchor,nil]
  · by_cases one : c.length=1
    · simp [row,anchor,empty,one]
    · have pos : 0<c.length := by
        have ne : c≠[] := by simpa [List.isEmpty_iff] using empty
        exact List.length_pos_of_ne_nil ne
      simp [row,anchor,empty,one]
      omega

theorem row_scope (root base : Nat) (c : Cube) (hr : root<base)
    (scope : ∀ l∈c,l.1<base) (l : Vertex) (lm : l∈row root c) : l.1<base := by
  rcases List.mem_append.mp lm with head|tail
  · rw [(mem_anchor root c l).mp head]
    exact hr
  · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp tail
    exact scope q qm

theorem mixed_anchor (a : Nat→Bool) (r : Vertices) (root : Nat) (used : (root,true)∈r) :
    Padding.Bank.Mixed a r↔¬∀ l∈r,l.eval a=a root := by
  unfold Padding.Bank.Mixed
  have rootEval : Literal.eval a (root,true)=a root := by
    cases h : a root <;> simp [Literal.eval,h]
  constructor
  · rintro ⟨pos,short⟩ same
    cases h : a root with
    | false =>
      have zero : r.countP (Literal.eval a)=0 := List.countP_eq_zero.mpr
        (fun l lm=>by rw [same l lm,h]; decide)
      omega
    | true =>
      have all : r.countP (Literal.eval a)=r.length := List.countP_eq_length.mpr
        (fun l lm=>(same l lm).trans h)
      omega
  · intro no
    have live : 0<r.countP (Literal.eval a) := by
      by_contra h
      have zero : r.countP (Literal.eval a)=0 := by omega
      have all := List.countP_eq_zero.mp zero
      have rootFalse : a root=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact all (root,true) used (rootEval.trans h)
      exact no (fun l lm=>(Bool.eq_false_iff.mpr (all l lm)).trans rootFalse.symm)
    have short : r.countP (Literal.eval a)<r.length := by
      by_contra h
      have le := List.countP_le_length (p:=Literal.eval a) (l:=r)
      have eq : r.countP (Literal.eval a)=r.length := by omega
      have all := List.countP_eq_length.mp eq
      have rootTrue : a root=true := rootEval.symm.trans (all _ used)
      exact no (fun l lm=>(all l lm).trans rootTrue.symm)
    exact ⟨live,short⟩

theorem flip_same (root : Nat) (a : Nat→Bool) (l : Vertex) :
    (flip l).eval a=a root↔Articulation.normalize root a l.1=l.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases hv : a v <;> cases hr : a root <;>
    simp [flip,Literal.eval,Articulation.normalize,hv,hr]

theorem row_exact (root : Nat) (c : Cube) (a : Nat→Bool) :
    Padding.Bank.Mixed a (row root c)↔¬Fits (Articulation.normalize root a) c := by
  have used : (root,true)∈row root c := List.mem_append_left _ ((mem_anchor _ _ _).mpr rfl)
  rw [mixed_anchor a _ root used]
  have same : (∀ l∈row root c,l.eval a=a root)↔Fits (Articulation.normalize root a) c := by
    constructor
    · intro all l lm
      exact (flip_same root a l).mp (all _ (List.mem_append_right _ (List.mem_map_of_mem lm)))
    · intro fit l lm
      rcases List.mem_append.mp lm with head|tail
      · rw [(mem_anchor root c l).mp head]
        cases h : a root <;> simp [Literal.eval,h]
      · obtain ⟨v,vm,rfl⟩ := List.mem_map.mp tail
        exact (flip_same root a v).mpr (fit v vm)
  rw [same]

def bank (root : Nat) (cs : Cover) : Balances := cs.map (row root)

def compile (root base : Nat) (cs : Cover) : Balances :=
  Padding.Bank.compile base (bank root cs)

theorem compile_exact (root base : Nat) (cs : Cover) (a : Nat→Bool) (hr : root<base)
    (scope : ∀ c∈cs,∀ l∈c,l.1<base) :
    (∃ b : Nat→Bool,(∀ x<base,b x=a x) ∧ HoldsBalances b (compile root base cs))↔Clear root cs a := by
  unfold compile
  rw [Padding.Bank.compile_exact]
  · simp only [bank,List.forall_mem_map,row_exact,Clear,Denied,not_exists,not_and]
  · intro r rm
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp rm
    rw [row_length]
    exact le_max_left _ _
  · intro r rm l lm
    obtain ⟨c,cm,rfl⟩ := List.mem_map.mp rm
    exact row_scope root base c hr (scope c cm) l lm

theorem compile_count (root base : Nat) (cs : Cover) : (compile root base cs).length=cs.length := by
  simp [compile,bank,Padding.Bank.compile_count]

theorem private_count (root : Nat) (cs : Cover) :
    Padding.Bank.privateCount (bank root cs)=(cs.map fun c=>c.length-2).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ((row root c).length-3)+Padding.Bank.privateCount (bank root cs)=
      c.length-2+(cs.map fun c=>c.length-2).sum
    rw [ih,row_length]
    omega

#print axioms row_exact
#print axioms compile_exact
#print axioms compile_count
#print axioms private_count

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Cubes
