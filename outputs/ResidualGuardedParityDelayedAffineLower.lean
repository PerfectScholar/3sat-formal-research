import ResidualGuardedParityDelayed
import ResidualGuardedParityStreamsOrderLower
import ResidualGuardedParityDelayedAffine
import AffineUnionBounds

/-! A stream can force an exponential cover of the pending relation at one accepting state. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.AffineLower

open Cofactor (Assignment)
open Delayed (Event)
open AffinePivotDefect (F₂ bit_cases)
open AffineProjectionBlowup (PairBits Word Goal both)
open AffineUnionProjection (Flat)
open OrderLower (leftName rightName)
open Cslib.Logic.PL
open AffineRows (Equations Eqn)

def block {n : Nat} (i : Fin n) : List Event :=
  [(false,leftName i,false,false,true),(false,rightName i,false,true,true)]

def first (n : Nat) : List Event := (List.finRange n).flatMap block

def second (n : Nat) : List Event :=
  (first n).reverse.map fun ev => (true,ev.2)

theorem lengths (n : Nat) : (first n).length = 2*n ∧ (second n).length = 2*n := by
  have expanded (xs : List (Fin n)) : (xs.flatMap block).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,block,List.length_cons,List.length_nil,ih]
      omega
  have base : (first n).length = 2*n := by simpa only [first,List.length_finRange] using expanded (List.finRange n)
  exact ⟨base,by simpa only [second,List.length_map,List.length_reverse] using base⟩

def good : Joint := ((true,false),start)

def GoodPairs {n : Nat} (x : Word n) : Prop := ∀ i, x i ≠ 0

def assignment {n : Nat} (x : Word n) : Assignment :=
  OrderLower.word (fun i => decide ((x i).1 = 1)) (fun i => decide ((x i).2 = 1))

private theorem present {n : Nat} (i : Fin n) (b : Bool) :
    (if b then rightName i else leftName i) ∈ Delayed.pending (first n) (second n) := by
  have firstName : (if b then rightName i else leftName i) ∈ Delayed.names (first n) := by
    have one : (false,leftName i,false,false,true) ∈ first n :=
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_self⟩
    have two : (false,rightName i,false,true,true) ∈ first n :=
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp [block]⟩
    cases b
    · exact List.mem_map_of_mem one
    · exact List.mem_map_of_mem two
  obtain ⟨e,he,key⟩ := List.mem_map.mp firstName
  have again : (true,e.2) ∈ second n :=
    List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩
  refine Delayed.mem_pending.mpr ⟨firstName,?_⟩
  exact List.mem_map.mpr ⟨(true,e.2),again,key⟩

private theorem scan {n : Nat} (is : List (Fin n)) (a : Assignment) (b : Bool) :
    Delayed.history (is.flatMap block) a ((b,false),start) =
      ((b && is.all (fun i => a (leftName i) || a (rightName i)),false),start) := by
  induction is generalizing b with
  | nil => simp [Delayed.history]
  | cons i rest ih =>
    simp only [List.flatMap_cons,Delayed.history,List.foldl_append]
    change Delayed.history (rest.flatMap block) a (((b && (a (leftName i) || a (rightName i))),false),start) = _
    rw [ih]
    simp [Bool.and_assoc]

theorem points {n : Nat} (x : Word n) (i : Fin n) :
    (assignment x (leftName i) || assignment x (rightName i)) = true ↔ x i ≠ 0 := by
  simp only [assignment,OrderLower.word_left,OrderLower.word_right]
  rcases bit_cases (x i).1 with h | h <;> rcases bit_cases (x i).2 with g | g <;>
    simp [h,g,Prod.ext_iff]

def AtCut {n : Nat} (x : Word n) : Prop :=
  ∃ a : Assignment, Delayed.history (first n) a = good ∧
    ∀ v ∈ Delayed.pending (first n) (second n), a v = assignment x v

theorem cut_exact {n : Nat} (x : Word n) : AtCut x ↔ GoodPairs x := by
  constructor
  · rintro ⟨a,run,agree⟩ i
    have accept : ((List.finRange n).all (fun j => a (leftName j) || a (rightName j))) = true := by
      change Delayed.history ((List.finRange n).flatMap block) a ((true,false),start) = good at run
      rw [scan] at run
      simpa [good] using congrArg (fun s : Joint => s.1.1) run
    have here := List.all_eq_true.mp accept i (List.mem_finRange _)
    have onL : leftName i ∈ Delayed.pending (first n) (second n) := by simpa using present i false
    have onR : rightName i ∈ Delayed.pending (first n) (second n) := by simpa using present i true
    rw [agree _ onL,agree _ onR] at here
    exact (points x i).mp here
  · intro holds
    refine ⟨assignment x,?_,fun _ _ => rfl⟩
    change Delayed.history ((List.finRange n).flatMap block) (assignment x) ((true,false),start) = good
    have all : ((List.finRange n).all (fun i => assignment x (leftName i) || assignment x (rightName i))) = true :=
      List.all_eq_true.mpr (fun i _ => (points x i).mpr (holds i))
    rw [scan,all]
    rfl

private def shift (n : Nat) : Word n := fun _ => both

private theorem shift_iff {n : Nat} (x : Word n) : GoodPairs (shift n+x) ↔ ¬ Goal x := by
  simp only [GoodPairs,Goal,not_exists,shift,Pi.add_apply]
  apply forall_congr'
  intro i
  have atZero : both + x i = 0 ↔ x i = both := by
    have neutral : both + both = (0 : PairBits) := by decide
    rw [← neutral,add_right_inj]
  exact not_congr atZero

theorem cover_lower {n : Nat} (pieces : List (Flat (Word n)))
    (exactOn : ∀ x, AffineUnionProjection.Covers pieces x ↔ AtCut x) :
    3^n ≤ pieces.length * 2^n := by
  let shifted := pieces.map fun p => AffineUnionBounds.shiftFlat p (shift n)
  have exactShift (x : Word n) : AffineUnionProjection.Covers shifted x ↔ ¬ Goal x := by
    rw [← shift_iff,← cut_exact,← exactOn]
    constructor
    · rintro ⟨p,hp,inside⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨q,hq,(AffineUnionBounds.shiftFlat_exact q _ _).mp inside⟩
    · rintro ⟨q,hq,inside⟩
      exact ⟨_,List.mem_map_of_mem hq,(AffineUnionBounds.shiftFlat_exact q _ _).mpr inside⟩
  simpa only [shifted,List.length_map] using AffineUnionBounds.triangle_cover_lower shifted exactShift

def bit (b : Bool) : F₂ := if b then 1 else 0

theorem bit_add (x y : Bool) : bit (x+y) = bit x + bit y := by cases x <;> cases y <;> decide

theorem bit_injective : Function.Injective bit := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit]

theorem bit_decode (b : F₂) : bit (decide (b=1)) = b := by
  rcases bit_cases b with rfl | rfl <;> decide

def read (n v : Nat) : Word n →ₗ[F₂] F₂ :=
  if h : v/2<n then
    if v%2=0 then (LinearMap.fst F₂ F₂ F₂).comp (LinearMap.proj ⟨v/2,h⟩)
    else (LinearMap.snd F₂ F₂ F₂).comp (LinearMap.proj ⟨v/2,h⟩)
  else 0

theorem read_exact {n : Nat} (x : Word n) (v : Nat) : read n v x = bit (assignment x v) := by
  by_cases scope : v/2<n
  · by_cases even : v%2=0 <;> simp [read,assignment,OrderLower.word,scope,even,bit_decode]
  · simp [read,assignment,OrderLower.word,scope,bit]

private def row {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂) (vs : List Nat) : Word n →ₗ[F₂] F₂ :=
  (vs.map coordinate).sum

private theorem row_exact {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂)
    (a : Assignment) (vs : List Nat) (x : Word n) (exactAt : ∀ v, coordinate v x = bit (a v)) :
    row coordinate vs x = bit (vs.map a).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    change (coordinate v + row coordinate rest) x = bit (a v + (rest.map a).sum)
    rw [LinearMap.add_apply,exactAt,ih,bit_add]

private def evalRows {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂)
    (F : Equations) : Word n →ₗ[F₂] (Fin F.length → F₂) :=
  LinearMap.pi fun i => row coordinate F[i].vars

private def targets (F : Equations) : Fin F.length → F₂ := fun i => bit F[i].rhs

private theorem equations_exact {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂)
    (F : Equations) (x : Word n) (a : Assignment) (exactAt : ∀ v, coordinate v x = bit (a v)) :
    evalRows coordinate F x = targets F ↔ F.Holds a := by
  constructor
  · intro eq e he
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp he
    have one : row coordinate F[i].vars x = bit F[i].rhs := congrFun eq ⟨i,h⟩
    exact bit_injective ((row_exact coordinate a F[i].vars x exactAt).symm.trans one)
  · intro sat
    funext i
    change row coordinate F[i].vars x = bit F[i].rhs
    rw [row_exact coordinate a F[i].vars x exactAt,show (List.map a F[i].vars).sum = F[i].rhs
      from sat _ (List.getElem_mem i.isLt)]

noncomputable def asFlatBy {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂)
    (F : Equations) : Option (Flat (Word n)) := by
  classical
  exact if h : ∃ x : Word n, evalRows coordinate F x = targets F
  then some ⟨h.choose,LinearMap.ker (evalRows coordinate F)⟩ else none

theorem asFlatBy_exact {n : Nat} (coordinate : Nat → Word n →ₗ[F₂] F₂)
    (F : Equations) (x : Word n) (a : Assignment) (exactAt : ∀ v, coordinate v x = bit (a v)) :
    (∃ f, asFlatBy coordinate F = some f ∧ f.Has x) ↔ F.Holds a := by
  rw [← equations_exact coordinate F x a exactAt]
  classical
  unfold asFlatBy
  split
  · rename_i h
    simp only [Option.some.injEq, exists_eq_left']
    change x - h.choose ∈ LinearMap.ker (evalRows coordinate F) ↔ _
    rw [LinearMap.mem_ker,map_sub,h.choose_spec,sub_eq_zero]
  · rename_i h
    exact ⟨fun ⟨_,no,_⟩ => by contradiction,fun yes => (h ⟨x,yes⟩).elim⟩

private noncomputable def asFlat (n : Nat) (F : Equations) : Option (Flat (Word n)) :=
  asFlatBy (read n) F

private theorem asFlat_exact {n : Nat} (F : Equations) (x : Word n) :
    (∃ f, asFlat n F = some f ∧ f.Has x) ↔ F.Holds (assignment x) :=
  asFlatBy_exact (read n) F x (assignment x) (read_exact x)

theorem concrete_lower {n : Nat} (ps : List Affine.Piece)
    (exactOn : Affine.Represents (first n) (second n) ps) :
    3^n ≤ (ps.filter fun z => decide (z.1 = good)).length * 2^n := by
  let kept := ps.filter fun z => decide (z.1 = good)
  let flats := kept.filterMap fun z => asFlat n z.2
  have fits (x : Word n) : AffineUnionProjection.Covers flats x ↔ AtCut x := by
    rw [AtCut,← exactOn good (assignment x)]
    constructor
    · rintro ⟨f,hf,valid⟩
      obtain ⟨p,hp,generated⟩ := List.mem_filterMap.mp hf
      have original := List.mem_filter.mp hp
      exact ⟨p,original.1,of_decide_eq_true original.2,(asFlat_exact p.2 x).mp ⟨f,generated,valid⟩⟩
    · rintro ⟨p,hp,key,model⟩
      obtain ⟨f,makes,valid⟩ := (asFlat_exact p.2 x).mpr model
      exact ⟨f,List.mem_filterMap.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true key⟩,makes⟩,valid⟩
  exact (cover_lower flats fits).trans (Nat.mul_le_mul_right _ (List.length_filterMap_le _ _))

theorem at_least_as_many (n : Nat) :
    let pre := first n
    let rest := second n
    let pieces := Affine.reached ((Delayed.stages [] (pre++rest)).take pre.length)
    3^n ≤ (pieces.filter fun z => decide (z.1 = good)).length * 2^n :=
  concrete_lower _ (Affine.reached_prefix (first n) (second n))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.AffineLower

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.AffineLower.cut_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.AffineLower.cover_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.AffineLower.concrete_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.AffineLower.at_least_as_many
