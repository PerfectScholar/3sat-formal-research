import ResidualSeedDomainClauseClosure
import ResidualSeedDomainImplicationCoverNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ImplicationCover (Oracle base falsifiable)
open BranchAgreement (Lit)

set_option maxHeartbeats 750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev O := GuardImplicationTable.encOracle
private abbrev W := encPair B C
private abbrev Q := encPair O R
private abbrev H := encPair (encPair O L) L

private theorem small_poly : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 2)) R B :=
  unary_le' (length_list L) (const 2)

theorem narrow_poly : ComputableInPolyTime narrow C B :=
  computableInPolyTime_all_length_le 2

theorem live_poly : ComputableInPolyTime (fun p : Oracle × Lit => live p.1 p.2) (encPair O L) B := by
  let l := snd O L
  have self := ProjectedPins.Shared.compatible_poly.comp ((fst O L).prod (l.prod l))
  exact (bool_and' (bool_not.comp (fst O L).fst') self).of_enc_eq (fun _ => by
    simp [live,ProjectedPins.Shared.check])

private theorem better_poly : ComputableInPolyTime (fun p : (Oracle × Lit) × Lit =>
    better p.1.1 p.1.2 p.2) H B := by
  let first := fst (encPair O L) L
  let l := first.snd'
  let m := snd (encPair O L) L
  let o := first.fst'
  let forward := GuardImplicationTable.precedes_poly.comp (o.prod (l.prod m))
  let reverse := GuardImplicationTable.precedes_poly.comp (o.prod (m.prod l))
  let scoreM := Hardness.flags_poly.comp m
  let scoreL := Hardness.flags_poly.comp l
  exact bool_and' forward (bool_or' (bool_not.comp reverse) (binary_lt' scoreM scoreL))

theorem minimum_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => minimum p.1 p.2) Q R := by
  let first := fst Q L
  let row := encPair Q L
  let candidate := snd Q L
  let possible := live_poly.comp (first.fst'.prod candidate)
  let q := fst row L
  let dominates := better_poly.comp ((q.fst'.fst'.prod q.snd').prod (snd row L))
  let any := anyWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) m => better p.1.1 p.2 m)
    first.snd' dominates
  let alphabet := (AutarkyProfile.dedup_poly L).comp (snd O R)
  exact filterWithInput alphabet (bool_and' possible (bool_not.comp any))

theorem reduceRow_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => reduceRow p.1 p.2) Q (encOption R) := by
  let accept := (optionSome R).comp (snd O R)
  let drop := ImplicationCover.falsifiable_poly.ite ((optionSome R).comp minimum_poly) (const none)
  exact ((small_poly.comp (snd O R)).ite accept drop).of_enc_eq (fun p => by
    by_cases h : p.2.length ≤ 2 <;> simp [reduceRow,h])

attribute [local irreducible] reduceRow ComputableInPolyTime in
theorem scan_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat => scan p.1 p.2) (encPair O C) C := by
  let X := encPair O C
  let code := reduceRow_poly.comp ((fst X R).fst'.prod (snd X R))
  let emit := optionElimWithInput (body := fun (_ : (Oracle × CNF Nat) × Clause Nat) c => [c])
    code (const []) (cons' (snd (encPair X R) R) (const []))
  have one : ComputableInPolyTime (fun p : (Oracle × CNF Nat) × Clause Nat =>
      (reduceRow p.1.1 p.2).toList) (encPair X R) (encList R) := by
    refine emit.of_enc_eq ?_
    intro p
    cases h : reduceRow p.1.1 p.2 <;> simp [Function.comp_apply,h]
  exact (flatMapWithInput (encB := R) (f := fun p r => (reduceRow p.1 r).toList)
    (snd O C) one).of_enc_eq (fun p => by rw [scan,List.filterMap_eq_flatMap_toList]; rfl)

attribute [local irreducible] narrow scan GuardImplicationTable.build ComputableInPolyTime in
theorem stage_poly : ComputableInPolyTime stage C C :=
  narrow_poly.ite id' (scan_poly.comp
    ((GuardImplicationTable.build_poly.comp (filter small_poly)).prod id'))

private theorem row_cons_size (r : Clause Nat) (rs : CNF Nat) :
    (C (r::rs)).length = 2 * (R r).length + 1 + (C rs).length := by
  change (encList R (r::rs)).length = 2 * (R r).length + 1 + (encList R rs).length
  simp only [length_encList,List.map_cons,List.sum_cons]

private theorem scan_encoding (o : Oracle) (f : CNF Nat) : (C (scan o f)).length ≤ (C f).length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [row_cons_size]
    cases h : reduceRow o r with
    | none =>
      have shape : scan o (r::rs) = scan o rs := by simp [scan,h]
      rw [shape]
      omega
    | some q =>
      have shape : scan o (r::rs) = q :: scan o rs := by simp [scan,h]
      rw [shape,row_cons_size]
      have width : (R q).length ≤ (R r).length := length_encList_sublist L (reached_sublist h)
      omega

theorem stage_encoding (f : CNF Nat) : (encCNF (stage f)).length ≤ (encCNF f).length := by
  unfold stage
  split
  · exact Nat.le_refl _
  · exact scan_encoding _ _

private theorem tick_poly : ComputableInPolyTime tick W W := by
  let original := snd B C
  let next := stage_poly.comp original
  exact (fst B C).ite id' ((beq next original).prod next)

private theorem flag_size (s : Bool × CNF Nat) : (W s).length = (C s.2).length + 3 := by
  obtain ⟨b,s⟩ := s
  cases b <;> simp only [W,B,length_encPair,encBool_apply,List.length_singleton] <;> omega

private theorem tick_encoding (s : Bool × CNF Nat) : (W (tick s)).length ≤ (W s).length + 0 := by
  by_cases done : s.1 = true
  · rw [tick,ite_eq_left done,Nat.add_zero]
  · rw [tick,ite_eq_right done,flag_size,flag_size]
    change (C (stage s.2)).length + 3 ≤ (C s.2).length + 3 + 0
    have shorter : (C (stage s.2)).length ≤ (C s.2).length := stage_encoding s.2
    omega

theorem normalize_poly : ComputableInPolyTime normalize C C := by
  have count : ComputableInPolyTime literals C encUnary := (length_list L).comp (flatten L)
  have initial : ComputableInPolyTime (fun f : CNF Nat => (false,f)) C W := (const false).prod id'
  exact (snd B C).comp (iterate_of_bounded_growth count initial tick_poly (growth := 0) tick_encoding)

theorem resolve_poly : ComputableInPolyTime resolve C (encOption B) :=
  (narrow_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)).comp normalize_poly

private theorem retry_poly : ComputableInPolyTime retry C (encOption B) := by
  let first := ImplicationCover.attempt_poly.comp normalize_poly
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    first ImplicationCover.attempt_poly ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  cases h : ImplicationCover.attempt (normalize f) <;> simp [retry,Function.comp_apply,h]

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    resolve_poly retry_poly ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  cases h : resolve f <;> simp [attempt,h]

#print axioms narrow_poly
#print axioms live_poly

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum
