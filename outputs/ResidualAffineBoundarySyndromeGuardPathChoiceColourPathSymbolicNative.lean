import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathSymbolicShared

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1500000
set_option maxRecDepth 4450

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev K := encPair N N
private abbrev Ks := encList K
private abbrev T := encOption N
private abbrev S := encPair T B
private abbrev J := encPair S S
private abbrev Js := encList J
abbrev encBank := encList Js
abbrev encRequest := encPair encSystem encBank
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Q := encPair G F
private abbrev A := encOption B

private theorem token_poly : ComputableInPolyTime token T N :=
  optionElimWithInput (body := fun (_ : Option Nat) n => n+1) id' (const 0)
    (binary_add' (snd T N) (const 1))

private theorem key_poly : ComputableInPolyTime key J K := by
  let left := token_poly.comp (fst S S).fst'
  let right := token_poly.comp (snd S S).fst'
  let routine := (binary_le' left right).ite (left.prod right) (right.prod left)
  exact routine.of_enc_eq (fun p => by
    change K (key p) = K (if decide (token p.1.1 ≤ token p.2.1) = true then
      (token p.1.1,token p.2.1) else (token p.2.1,token p.1.1))
    unfold key
    by_cases h : token p.1.1 ≤ token p.2.1
    · simp [h]
    · have flip : token p.2.1 ≤ token p.1.1 := by omega
      simp [min_eq_right flip,max_eq_left flip,h])

private theorem wire_poly : ComputableInPolyTime wire N N := binary_mul' (const 2) id'

private theorem name_poly : ComputableInPolyTime name K N :=
  binary_add' (binary_mul' (const 2) (binary_pair' (fst N N) (snd N N))) (const 1)

private theorem observed_poly : ComputableInPolyTime observed K E := by
  let left := wire_poly.comp (fst N N)
  let right := wire_poly.comp (snd N N)
  exact encAffineEquation_mk_polyTime N (cons' name_poly (cons' left (cons' right (const [])))) (const false)

private theorem liftEquation_poly : ComputableInPolyTime liftEquation E E := by
  have vars : ComputableInPolyTime (fun e : Eqn => e.vars) E V := by fun_prop
  have rhs : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop
  let fresh := wire_poly.comp (binary_add' (id' (encIn := N)) (const 1))
  exact encAffineEquation_mk_polyTime N ((map fresh).comp vars) rhs

theorem keys_poly : ComputableInPolyTime keys encBank Ks :=
  (AutarkyProfile.dedup_poly K).comp ((map key_poly).comp (flatten J))

private theorem emitted_poly : ComputableInPolyTime emitted J L := by
  let same := beq (fst S S).snd' (snd S S).snd'
  exact ((name_poly.comp key_poly).prod (bool_not.comp (bool_not.comp same))).of_enc_eq
    (fun _ => rfl)

private theorem clause_poly : ComputableInPolyTime clause Js R :=
  (AutarkyProfile.dedup_poly L).comp (map emitted_poly)

theorem compile_poly : ComputableInPolyTime compile encRequest Q := by
  let h := fst G encBank
  let bank := snd G encBank
  let defs := (map observed_poly).comp (keys_poly.comp bank)
  let renamed := (map liftEquation_poly).comp h
  let ambient := cons' (const (encOut := E) zeroWire) (listAppend' renamed defs)
  exact ambient.prod ((map clause_poly).comp bank)

theorem attempt_poly : ComputableInPolyTime attempt encRequest A := by
  let empty := (listIsEmpty' R).comp (snd G F)
  let affine := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G F))
  exact (empty.ite affine PlaneWords.solve_poly).comp (RankOneClosure.close_poly.comp compile_poly)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic
