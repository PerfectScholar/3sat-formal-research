import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareFeedbackSolver

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open WidePortObstruction.ParityRow (target)
set_option maxHeartbeats 3000000

def mask (key : Nat) : List Nat :=
  let p := Nat.unpair key
  if p.1=0 then [] else
    let q := Nat.unpair p.2
    [q.1,q.2]

theorem paint_mask (a : Nat→Bool) (key : Nat) :
    productPaint a key= !((mask key).map a).sum := by
  unfold productPaint mask
  by_cases h : (Nat.unpair key).1=0
  · simp [h,Bool.zero_eq_false]
  · simp only [h,ite_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [Bool.add_eq_xor]
    cases a (Nat.unpair (Nat.unpair key).2).1 <;> cases a (Nat.unpair (Nat.unpair key).2).2 <;> decide

theorem mask_pair (x y : Nat) : mask (pairKey x y)⊆[x,y] := by
  by_cases h : x=y
  · subst y
    simp [pair_diagonal,mask,anchor,Nat.unpair_pair]
  · rcases le_total x y with le|le
    · simp [pairKey,h,mask,Nat.unpair_pair,min_eq_left le,max_eq_right le]
    · intro z zm
      simp [pairKey,h,mask,Nat.unpair_pair,min_eq_right le,max_eq_left le] at zm
      simpa [or_comm] using zm

theorem mask_source (vs : System) (key : Nat) (km : key∈names (liftSystem vs)) :
    mask key⊆names vs := by
  obtain ⟨x,xm,part⟩ := List.mem_flatMap.mp (pair_names vs km)
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp part
  intro z zm
  rcases List.mem_cons.mp (mask_pair x y zm) with rfl|tail
  · exact xm
  · obtain rfl := List.mem_singleton.mp tail
    exact ym

def pairEquation (ctx : Context) (key : Nat) : Eqn :=
  let p := binding ctx key
  ⟨mask key++mask (ctx.1.getD p.1 0),p.2⟩

def pairRows (ctx : Context) : Equations := ctx.1.map (pairEquation ctx)

theorem pair_equation_sound (vs : System) (key : Nat) (km : key∈names (liftSystem vs))
    (a : Nat→Bool) (fit : Satisfies vs a) :
    (pairEquation (Kernel.prepare (liftSystem vs)) key).Holds a := by
  let ls := liftSystem vs
  let ctx := (names ls,basis ls)
  let p := binding ctx key
  let z := ctx.1.getD p.1 0
  have eq := lift_solution ls (productPaint a) (lift_model vs a fit) key km
  change (if p.2 then !(productPaint a z) else productPaint a z)=productPaint a key at eq
  rw [paint_mask,paint_mask] at eq
  change ((mask key++mask z).map a).sum=p.2
  rw [List.map_append,List.sum_append,Bool.add_eq_xor]
  cases h : p.2 <;> cases x : ((mask key).map a).sum <;> cases y : ((mask z).map a).sum <;>
    simp [h,x,y] at eq ⊢

theorem pair_equation_scope (vs : System) (key : Nat) (km : key∈names (liftSystem vs)) :
    (pairEquation (Kernel.prepare (liftSystem vs)) key).vars⊆names vs := by
  let ls := liftSystem vs
  let i := (names ls).idxOf key
  have ilt : i<(names ls).length := List.idxOf_lt_length_of_mem km
  have jlt := (representative_sound (basis ls) (names ls).length i ilt).1
  let j := (representative (basis ls) (names ls).length i).1
  have jm : (names ls).getD j 0∈names ls := by
    rw [List.getD_eq_getElem _ _ jlt]
    exact List.getElem_mem jlt
  intro x xm
  change x∈mask key++mask ((names ls).getD j 0) at xm
  rcases List.mem_append.mp xm with one|two
  · exact mask_source vs key km one
  · exact mask_source vs _ jm two

theorem pair_rows_sound (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) :
    (pairRows (Kernel.prepare (liftSystem vs))).Holds a := by
  intro e em
  obtain ⟨key,km,rfl⟩ := List.mem_map.mp em
  exact pair_equation_sound vs key km a fit

theorem pair_rows_scope (vs : System) (e : Eqn) (em : e∈pairRows (Kernel.prepare (liftSystem vs))) :
    e.vars⊆names vs := by
  obtain ⟨key,km,rfl⟩ := List.mem_map.mp em
  exact pair_equation_scope vs key km

theorem pair_rows_count (ctx : Context) : (pairRows ctx).length=ctx.1.length := by simp [pairRows]

theorem pair_rows_width (ctx : Context) (e : Eqn) (em : e∈pairRows ctx) : e.vars.length≤4 := by
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp em
  have small (x : Nat) : (mask x).length≤2 := by unfold mask; dsimp only; split <;> simp
  change (mask key++mask (ctx.1.getD (binding ctx key).1 0)).length≤4
  rw [List.length_append]
  exact Nat.add_le_add (small _) (small _)

def rowEquation (v : Vector) : Eqn :=
  if PrimitiveModFour.weightSum v%2=0 then
    TallyAffine.equation v (PrimitiveModFour.weightSum v%4==2)
  else ⟨[],true⟩

theorem row_equation_sound (v : Vector) (a : Nat→Bool) (fit : Gram.read a v=0) :
    (rowEquation v).Holds a := by
  have split := PrimitiveModFour.read_split a v
  rw [fit] at split
  have even : PrimitiveModFour.weightSum v%2=0 := by omega
  unfold rowEquation
  rw [ite_eq_left even]
  apply (TallyAffine.residue_exact _ _ _).mp
  rw [fit]
  unfold TallyAffine.residue
  simp only [zero_add,beq_iff_eq]
  by_cases rem : PrimitiveModFour.weightSum v%4=2
  · simp [rem,target]
  · simp [rem,target]
    omega

def rowRows (vs : System) : Equations := vs.map rowEquation

theorem row_rows_sound (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) : (rowRows vs).Holds a := by
  intro e em
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp em
  exact row_equation_sound v a (fit v vm)

def board (vs : System) (ctx : Context) : Equations := rowRows vs++pairRows ctx

theorem board_sound (vs : System) (a : Nat→Bool) (fit : Satisfies vs a) :
    (board vs (Kernel.prepare (liftSystem vs))).Holds a := by
  intro e em
  rcases List.mem_append.mp em with original|higher
  · exact row_rows_sound vs a fit e original
  · exact pair_rows_sound vs a fit e higher

def pin (x y : Nat) (b : Bool) : Eqn := ⟨[x,y],b⟩

theorem pin_exact (x y : Nat) (b : Bool) (a : Nat→Bool) :
    (pin x y b).Holds a↔a x=if b then !(a y) else a y := by
  unfold pin AffineEquation.Holds
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  cases b <;> cases a x <;> cases a y <;> decide

def forced (g : Equations) (x y : Nat) : Option Bool :=
  if XORSAT.solve (pin x y false::g) then
    if XORSAT.solve (pin x y true::g) then none else some false
  else some true

theorem forced_sound (g : Equations) (x y : Nat) (b : Bool) (hit : forced g x y=some b)
    (a : Nat→Bool) (fit : g.Holds a) : a x=(if b then !(a y) else a y) := by
  have any (k : Bool) (hp : (pin x y k).Holds a) : XORSAT.solve (pin x y k::g)=true := by
    apply (XORSAT.solve_eq_true_iff _).mpr
    refine ⟨a,fun e em=>?_⟩
    rcases List.mem_cons.mp em with rfl|tail
    · exact hp
    · exact fit e tail
  unfold forced at hit
  split at hit
  · split at hit
    · contradiction
    · rename_i no
      have eq : b=false := (Option.some.inj hit).symm
      subst b
      by_contra notSame
      have opposite : a x= !(a y) := by
        cases hx : a x <;> cases hy : a y <;> simp [hx,hy] at notSame ⊢
      have yes := any true ((pin_exact x y true a).mpr opposite)
      simp [no] at yes
  · rename_i no
    have eq : b=true := (Option.some.inj hit).symm
    subst b
    by_contra notOpp
    have same : a x=a y := by
      cases hx : a x <;> cases hy : a y <;> simp [hx,hy] at notOpp ⊢
    have yes := any false ((pin_exact x y false a).mpr same)
    simp [no] at yes

def choose (ns : List Nat) (g : Equations) : Option Feedback.Link :=
  match (Feedback.candidates ns).find? (fun p=>p.1 != p.2 && (forced g p.1 p.2).isSome) with
  | none=>none
  | some p=>(forced g p.1 p.2).map fun flip=>(p.1,p.2,flip)

theorem choose_sound (ns : List Nat) (g : Equations) (link : Feedback.Link) (h : choose ns g=some link) :
    link.1∈ns ∧ link.2.1∈ns ∧ link.1≠link.2.1 ∧
      (∀ a,g.Holds a→a link.1=(if link.2.2 then !(a link.2.1) else a link.2.1)) := by
  unfold choose at h
  split at h
  · contradiction
  · rename_i p hp
    have members := (Feedback.candidates_exact ns p.1 p.2).mp (List.mem_of_find?_eq_some hp)
    have check := List.find?_some (p:=fun p : Nat×Nat=>p.1 != p.2 && (forced g p.1 p.2).isSome) hp
    have ne : p.1≠p.2 := by simpa using (Bool.and_eq_true_iff.mp check).1
    cases hread : forced g p.1 p.2 with
    | none => simp [hread] at h
    | some bit =>
      simp only [hread,Option.map_some,Option.some.injEq] at h
      subst link
      exact ⟨members.1,members.2,ne,fun a fit=>forced_sound g _ _ _ hread a fit⟩

#print axioms paint_mask
#print axioms pair_equation_sound
#print axioms pair_equation_scope
#print axioms pair_rows_sound
#print axioms pair_rows_scope
#print axioms pair_rows_count
#print axioms pair_rows_width
#print axioms row_equation_sound
#print axioms board_sound
#print axioms forced_sound
#print axioms choose_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

