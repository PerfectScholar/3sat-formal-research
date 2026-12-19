import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open Direction (TallyRow encVector encTallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev M := encList N
private abbrev V := encVector
private abbrev W := encPair N I
private abbrev T := encTallyRow
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev X := encPair U T

theorem frequency_length (cap : Nat) (m : Mask) (v : Vector) (t : Frequency.Table) (phase : Bool) :
    (Frequency.seek cap m v t phase).length≤v.length := by
  induction v generalizing t phase with
  | nil => simp [Frequency.seek]
  | cons p v ih =>
    cases h : Frequency.active cap m v (Frequency.update cap t p.2 false) phase <;>
      simp only [Frequency.seek,h,Bool.false_eq_true,ite_false,ite_true,List.length_cons]
    · exact Nat.succ_le_succ (ih _ _)
    · exact (ih _ _).trans (Nat.le_succ _)

theorem offer_shape (cap : Nat) (r : TallyRow) (g : Equations) (f : Mask) (found : offer cap r g=some f) :
    f.length≤r.1.length ∧ f⊆TallyProject.names r.1 := by
  obtain ⟨m,_,sep⟩ := Option.bind_eq_some_iff.mp found
  unfold Frequency.separate at sep
  split at sep
  · contradiction
  · obtain rfl := Option.some.inj sep
    exact ⟨frequency_length _ _ _ _ _,Frequency.seek_scope _ _ _ _ _⟩

def Shape (r : TallyRow) (g : Equations) : Prop :=
  ∀ e∈g,e.vars.length≤r.1.length ∧ e.vars⊆TallyProject.names r.1

theorem step_shape (cap : Nat) (r : TallyRow) (g : Equations) (shape : Shape r g) : Shape r (step cap r g) := by
  cases found : offer cap r g with
  | none => simpa [step,found] using shape
  | some f =>
    rw [step,found]
    intro e em
    rcases List.mem_cons.mp em with rfl|old
    · exact offer_shape cap r g f found
    · exact shape e old

theorem storage_shape (cap : Nat) (r : TallyRow) (i : Nat) :
    ((step cap r)^[i] []).length ≤ i ∧ Shape r ((step cap r)^[i] []) := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step_length cap r _).trans (Nat.succ_le_succ ih.1),step_shape cap r _ ih.2⟩

private def capacity (n : Nat) : Nat := (n+1)*(2*(2*(n*(2*n+1))+2)+1)

theorem storage_bound (cap : Nat) (r : TallyRow) (i : Nat) (room : i≤r.1.length+1) :
    (G ((step cap r)^[i] [])).length≤capacity (X (cap,r)).length := by
  let n := (X (cap,r)).length
  let g := (step cap r)^[i] []
  obtain ⟨count,shape⟩ := storage_shape cap r i
  have vectorBits : (V r.1).length≤n :=
    (length_le_encPair_left V Is r).trans (length_le_encPair_right U T (cap,r))
  have countR : r.1.length≤n := (length_le_length_encList W r.1).trans vectorBits
  have countG : g.length≤n+1 := count.trans (room.trans (Nat.succ_le_succ countR))
  have nameBits (v : Nat) (vm : v∈TallyProject.names r.1) : (N v).length≤n := by
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp vm
    rw [←eq]
    exact (length_le_encPair_left N I p).trans ((length_le_encList_of_mem W pm).trans vectorBits)
  have eqnBits (e : Eqn) (em : e∈g) : (E e).length≤2*(n*(2*n+1))+2 := by
    have scope := shape e em
    have vars := (length_encList_le N e.vars (fun v vm=>nameBits v (scope.2 vm))).trans
      (Nat.mul_le_mul_right _ (scope.1.trans countR))
    change (encList encNat e.vars).length≤n*(2*n+1) at vars
    rw [encAffineEquation_apply,length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  exact (length_encList_le E g eqnBits).trans (Nat.mul_le_mul_right _ countG)

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>close p.1 p.2) X G := by
  let fuel := unary_add' ((length_list W).comp (snd U T).fst') (const 1)
  have n : PolyBounded (fun p : Nat×TallyRow=>(X p).length) (fun p=>(X p).length) := .self
  let names := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  let eqn := ((PolyBounded.const 2).mul names).add (.const 2)
  have size : PolyBounded (fun p : Nat×TallyRow=>(X p).length) (fun p=>capacity (X p).length) :=
    (n.add (.const 1)).mul (((PolyBounded.const 2).mul eqn).add (.const 1))
  have next : ComputableInPolyTime (fun z : (Nat×TallyRow)×Equations=>step z.1.1 z.1.2 z.2) (encPair X G) G :=
    step_poly.comp ((fst X G).fst'.prod ((fst X G).snd'.prod (snd X G)))
  exact iterateWith (par:=id) (step:=fun p=>step p.1 p.2) (id' (encIn:=X)) fuel (const (encOut:=G) []) next size
    (fun p i hi=>storage_bound p.1 p.2 i hi)

#print axioms frequency_length
#print axioms storage_shape
#print axioms storage_bound
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

