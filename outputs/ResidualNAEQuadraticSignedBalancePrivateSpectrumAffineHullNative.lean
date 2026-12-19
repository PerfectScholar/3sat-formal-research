import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow encVector encTallyRow)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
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
private abbrev O := encOption M
private abbrev A := encPair U (encPair T M)
private abbrev X := encPair U (encPair T (encPair M G))
private abbrev Y := encPair U (encPair T (encPair M M))
private abbrev H := encPair T (encPair M M)

theorem visible_poly : ComputableInPolyTime (fun p : TallyRow×Mask=>visible p.1 p.2) (encPair T M) M := by
  let data := TallyProject.names_poly.comp (fst T M).fst'
  let ctx := fst (encPair T M) N
  exact filterWithInput (test:=fun (p : TallyRow×Mask) v=>p.2.contains v) data (contains ctx.snd' (snd (encPair T M) N))

theorem difference_poly : ComputableInPolyTime (fun p : TallyRow×Mask×Mask=>difference p.1 p.2.1 p.2.2.contains) H M := by
  let data := TallyProject.names_poly.comp (fst T (encPair M M)).fst'
  let ctx := (fst H N).snd'
  let v := snd H N
  exact filterWithInput (test:=fun (p : TallyRow×Mask×Mask) v=>p.2.2.contains v ^^ p.2.1.contains v) data
    (bool_xor.comp ((contains ctx.snd' v).prod (contains ctx.fst' v)))

theorem linear_poly : ComputableInPolyTime (fun p : Mask×Mask=>linear p.1 p.2.contains) (encPair M M) B := by
  let bits := mapToBitsWithInput (f:=fun (p : Mask×Mask) v=>p.2.contains v)
    (fst M M) (contains (fst (encPair M M) N).snd' (snd (encPair M M) N))
  exact XORSAT.computableInPolyTime_sum.comp bits

theorem opposite_poly : ComputableInPolyTime (fun p : TallyRow×Mask×Mask=>opposite p.1 p.2.1 p.2.2) H B := by
  let p := snd T (encPair M M)
  let vs := visible_poly.comp ((fst T (encPair M M)).prod p.snd')
  exact bool_not.comp (linear_poly.comp (vs.prod p.fst'))

theorem test_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Mask=>test p.1 p.2.1 p.2.2.1 p.2.2.2) Y B := by
  let p := snd U H
  let mask := visible_poly.comp (p.fst'.prod p.snd'.snd')
  exact AffineObservation.possible_poly.comp ((fst U H).prod (p.fst'.prod (mask.prod (opposite_poly.comp p))))

attribute [local irreducible] test in
theorem bad_mask_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Equations=>badMask p.1 p.2.1 p.2.2.1 p.2.2.2) X O := by
  let p := snd U (encPair T (encPair M G))
  let data := Period.Learn.generators_poly.comp (Period.Learn.display_poly.comp (p.fst'.prod p.snd'.snd'))
  let ctx := fst X M
  let query := test_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.fst'.prod (snd X M))))
  exact findWithInput (test:=fun (p : Nat×TallyRow×Mask×Equations) m=>test p.1 p.2.1 p.2.2.1 m) data query

attribute [local irreducible] difference in
theorem observe_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Mask=>observe p.1 p.2.1 p.2.2.1 p.2.2.2) Y O := by
  let p := snd U H
  let mask := visible_poly.comp (p.fst'.prod p.snd'.snd')
  let wit := AffineObservation.witness_poly.comp ((fst U H).prod (p.fst'.prod (mask.prod (opposite_poly.comp p))))
  let ctx := (fst Y M).snd'
  let out := difference_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (snd Y M)))
  exact optionMapWithInput (f:=fun (p : Nat×TallyRow×Mask×Mask) (w : Mask)=>difference p.2.1 p.2.2.1 (List.contains w)) wit out

attribute [local irreducible] observe badMask in
theorem offer_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Equations=>offer p.1 p.2.1 p.2.2.1 p.2.2.2) X O := by
  let ctx := fst X M
  let next := observe_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.fst'.prod (snd X M))))
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow×Mask×Equations) m=>observe p.1 p.2.1 p.2.2.1 m)
    bad_mask_poly (const (encOut:=O) none) next).of_enc_eq
  intro p
  cases h : badMask p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [offer,h]

attribute [local irreducible] offer in
theorem step_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Equations=>step p.1 p.2.1 p.2.2.1 p.2.2.2) X G := by
  let old := (snd U (encPair T (encPair M G))).snd'.snd'
  let add := cons' (Period.Learn.equation_poly.comp (snd X M)) (fst X M).snd'.snd'.snd'
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow×Mask×Equations) f=>Period.Learn.equation f::p.2.2.2)
    offer_poly old add).of_enc_eq
  intro p
  cases h : offer p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [step,h]

theorem offer_shape (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations) (f : Mask)
    (found : offer cap r anchor g=some f) : f.length≤r.1.length ∧ f⊆TallyProject.names r.1 := by
  obtain ⟨m,_,obs⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp obs
  refine ⟨?_,fun v vm=>(List.mem_filter.mp vm).1⟩
  exact (List.length_filter_le ..).trans (by simp [TallyProject.names])

theorem step_shape (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations)
    (shape : Period.Learn.Shape r g) : Period.Learn.Shape r (step cap r anchor g) := by
  cases found : offer cap r anchor g with
  | none => simpa [step,found] using shape
  | some f =>
    rw [step,found]
    intro e em
    rcases List.mem_cons.mp em with rfl|old
    · exact offer_shape cap r anchor g f found
    · exact shape e old

theorem storage_shape (cap : Nat) (r : TallyRow) (anchor : Mask) (i : Nat) :
    ((step cap r anchor)^[i] []).length ≤ i ∧ Period.Learn.Shape r ((step cap r anchor)^[i] []) := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step_length cap r anchor _).trans (Nat.succ_le_succ ih.1),step_shape cap r anchor _ ih.2⟩

private def capacity (n : Nat) : Nat := (n+1)*(2*(2*(n*(2*n+1))+2)+1)

theorem storage_bound (cap : Nat) (r : TallyRow) (anchor : Mask) (i : Nat) (room : i≤r.1.length+1) :
    (G ((step cap r anchor)^[i] [])).length≤capacity (A (cap,r,anchor)).length := by
  let n := (A (cap,r,anchor)).length
  let g := (step cap r anchor)^[i] []
  obtain ⟨count,shape⟩ := storage_shape cap r anchor i
  have rowBits : (T r).length≤n :=
    (length_le_encPair_left T M (r,anchor)).trans (length_le_encPair_right U (encPair T M) (cap,r,anchor))
  have vectorBits : (V r.1).length≤n := (length_le_encPair_left V Is r).trans rowBits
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
theorem close_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>close p.1 p.2.1 p.2.2) A G := by
  let fuel := unary_add' ((length_list W).comp (snd U (encPair T M)).fst'.fst') (const 1)
  have n : PolyBounded (fun p : Nat×TallyRow×Mask=>(A p).length) (fun p=>(A p).length) := .self
  let names := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  let eqn := ((PolyBounded.const 2).mul names).add (.const 2)
  have size : PolyBounded (fun p : Nat×TallyRow×Mask=>(A p).length) (fun p=>capacity (A p).length) :=
    (n.add (.const 1)).mul (((PolyBounded.const 2).mul eqn).add (.const 1))
  have next : ComputableInPolyTime (fun z : (Nat×TallyRow×Mask)×Equations=>step z.1.1 z.1.2.1 z.1.2.2 z.2) (encPair A G) G :=
    step_poly.comp ((fst A G).fst'.prod ((fst A G).snd'.fst'.prod ((fst A G).snd'.snd'.prod (snd A G))))
  exact iterateWith (par:=id) (step:=fun p=>step p.1 p.2.1 p.2.2) (id' (encIn:=A)) fuel (const (encOut:=G) []) next size
    (fun p i hi=>storage_bound p.1 p.2.1 p.2.2 i hi)

theorem initial_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>initial p.1 p.2) (encPair U T) O :=
  AffineObservation.witness_poly.comp ((fst U T).prod ((snd U T).prod ((const (encOut:=M) []).prod (const false))))

#print axioms visible_poly
#print axioms difference_poly
#print axioms linear_poly
#print axioms test_poly
#print axioms observe_poly
#print axioms offer_poly
#print axioms storage_bound
#print axioms close_poly
#print axioms initial_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull
