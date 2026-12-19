import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
open Gram (Vector)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 2500000

def dense (ns : List Nat) (v : Vector) : List Int := ns.map (JointReach.coeffAt v)

def compileRow (ns : List Nat) (v : Vector) : Row :=
  let row := dense ns v
  if row.sum%2=0 then (row,row.sum/2) else ([],1)

def compile (vs : System) : Rows := vs.map (compileRow (names vs))

def bits (ns : List Nat) (a : Nat→Bool) (i : Nat) : Int := PrimitiveModFour.truth (a (ns.getD i 0))

theorem dense_read (ns : List Nat) (v : Vector) (a : Nat→Bool) :
    value ns.length (dense ns v,0) (bits ns a)=
      PrimitiveModFour.truthSum a (ns.map fun x=>(x,JointReach.coeffAt v x)) := by
  unfold value PrimitiveModFour.truthSum
  rw [List.map_map]
  have form : (∑ i∈Finset.range ns.length,coeff (dense ns v,0) i*bits ns a i)=
      ∑ i : Fin ns.length,JointReach.coeffAt v ns[i.val]*PrimitiveModFour.truth (a ns[i.val]) := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [coeff,dense,bits]
  rw [form,←List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map ns (fun x=>JointReach.coeffAt v x*PrimitiveModFour.truth (a x))]
  rfl

theorem compile_row_sound (ns : List Nat) (v : Vector) (nd : ns.Nodup)
    (cover : TallyProject.names v⊆ns) (a : Nat→Bool) (fit : Gram.read a v=0) :
    value ns.length (compileRow ns v) (bits ns a)=(compileRow ns v).2 := by
  let d : Vector := ns.map fun x=>(x,JointReach.coeffAt v x)
  have read : Gram.read a d=0 := by
    unfold d Gram.read
    simp only [List.map_map]
    exact (JointReach.read_reindex v ns nd cover a).trans fit
  have eq := PrimitiveModFour.read_split a d
  rw [read] at eq
  have sum : PrimitiveModFour.weightSum d=(dense ns v).sum := by
    simp [PrimitiveModFour.weightSum,d,dense,List.map_map,Function.comp_def]
  rw [sum] at eq
  have even : (dense ns v).sum%2=0 := by omega
  have readTruth := dense_read ns v a
  simp only [compileRow,even,ite_true]
  change value ns.length (dense ns v,0) (bits ns a)=(dense ns v).sum/2
  rw [readTruth]
  exact show PrimitiveModFour.truthSum a d=(dense ns v).sum/2 from by omega

theorem compile_sound (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) :
    ∀ r∈compile vs,value (names vs).length r (bits (names vs) a)=r.2 := by
  intro r rm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp rm
  exact compile_row_sound _ _ (List.nodup_dedup _) (names_cover vs v vm) a (fit v vm)

def relabel (ns : List Nat) (e : Eqn) : Eqn := ⟨e.vars.map fun i=>ns.getD i 0,e.rhs⟩

def newRows (vs : System) : Equations :=
  let ns := names vs
  Saturation.normalize ns ((completeBoard ns.length (compile vs)).map (relabel ns))

theorem relabel_exact (ns : List Nat) (e : Eqn) (a : Nat→Bool) :
    (relabel ns e).Holds a↔e.Holds (fun i=>a (ns.getD i 0)) := by
  simp only [relabel,AffineEquation.Holds,List.map_map]
  rfl

theorem board_scope (n : Nat) (rs : Rows) (e : Eqn) (em : e∈completeBoard n rs) :
    ∀ i∈e.vars,i<n := by
  have fit := iterate_bounded n (precision n rs) rs (n+precision n rs)
  change BoundedOption n (precision n rs) rs.length (finish n (precision n rs) rs) at fit
  unfold completeBoard board at em
  cases h : finish n (precision n rs) rs with
  | none =>
    simp only [h,Option.elim_none,List.mem_singleton] at em
    subst e
    simp
  | some s =>
    rw [h] at fit
    change Bounded n (precision n rs) rs.length s at fit
    simp only [h,Option.elim_some] at em
    exact (fit.2.2.2.2.2 e em).2

theorem relabel_scope (ns : List Nat) (rs : Rows) (e : Eqn)
    (em : e∈(completeBoard ns.length rs).map (relabel ns)) : e.vars⊆ns := by
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp em
  intro x xm
  obtain ⟨i,im,rfl⟩ := List.mem_map.mp xm
  have bound := board_scope ns.length rs old om i im
  rw [List.getD_eq_getElem _ _ bound]
  exact List.getElem_mem bound

theorem new_rows_sound (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) : (newRows vs).Holds a := by
  apply Saturation.normalize_sound _ _ (List.nodup_dedup _) (relabel_scope _ _) a
  have model : (completeBoard (names vs).length (compile vs)).Holds (fun i=>a ((names vs).getD i 0)) := by
    apply (board_exact _ _ _ _).mpr
    refine ⟨bits (names vs) a,fun _=>Int.ModEq.rfl,?_⟩
    intro r rm
    simp [Holds,compile_sound vs a fit r rm]
  intro e em
  obtain ⟨old,om,rfl⟩ := List.mem_map.mp em
  exact (relabel_exact _ old a).mpr (model old om)

def initial (vs : System) : Equations := Saturation.extend (Echelon.initial vs) (newRows vs)

theorem initial_invariant (vs : System) : Saturation.Invariant vs (initial vs) := by
  have prior := Echelon.initial_invariant vs
  refine ⟨?_,Saturation.extend_scoped _ _ _ prior.2.1 (Saturation.normalize_scoped _ _ (List.nodup_dedup _)),
    Saturation.extend_compact _ _ prior.2.2⟩
  intro a fit
  exact (Saturation.extend_exact _ _ a).mpr ⟨prior.1 a fit,new_rows_sound vs a fit⟩

def close (vs : System) : Option Equations :=
  (Saturation.tick vs)^[(names vs).length+2] (some (initial vs))

theorem close_valid (vs : System) : Saturation.Valid vs (close vs) :=
  Saturation.iterate_valid _ _ _ (initial_invariant vs)

theorem close_fixed (vs : System) : Saturation.tick vs (close vs)=close vs :=
  Saturation.iterate_fixed _ _ _ (initial_invariant vs) (by simp [Saturation.measure])

def runSystem (k : Nat) (vs : System) : Option Bool :=
  match close vs with
  | none => some false
  | some g => Kernel.runSystem k (Saturation.quotient vs g)

theorem run_exact (k : Nat) (vs : System) (b : Bool) (hit : runSystem k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  have inv := close_valid vs
  cases h : close vs with
  | none =>
    rw [h] at inv
    have eq : b=false := by simpa [runSystem,h] using hit.symm
    subst b
    exact iff_of_false (by decide) inv
  | some g =>
    rw [h] at inv
    have report : Kernel.runSystem k (Saturation.quotient vs g)=some b := by simpa [runSystem,h] using hit
    exact (Kernel.run_exact k _ b report).trans (Saturation.quotient_exact vs g inv.1)

#print axioms dense_read
#print axioms compile_row_sound
#print axioms compile_sound
#print axioms relabel_exact
#print axioms board_scope
#print axioms new_rows_sound
#print axioms initial_invariant
#print axioms close_fixed
#print axioms run_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision



