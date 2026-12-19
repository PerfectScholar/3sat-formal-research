import ResidualWidePairConditionalFeedback
import ResidualWidePairConditionalCapacityNative

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Pr := encPair C C
private abbrev S := encPair Pr C
private abbrev W := encPair B C
private abbrev O := GuardImplicationTable.encOracle
private abbrev J := encPair R (encOption C)
private abbrev Js := encList J
private abbrev Sets := encList C
private abbrev OB := encOption B

theorem prepare_poly : ComputableInPolyTime prepare C Pr :=
  id'.prod CachedDenials.keys_poly

theorem augmented_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => augmented p.1 p.2) S C :=
  listAppend' (fst Pr C).fst' (snd Pr C)

theorem pending_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => pending p.1 p.2) S C := by
  let header := fst S R
  let q := snd S R
  exact filterWithInput (test := fun (p : Problem × CNF Nat) q => !p.2.contains q)
    (fst Pr C).snd' (bool_not.comp (contains header.snd' q))

private theorem frame_poly : ComputableInPolyTime
    (fun f : CNF Nat => GuardImplicationTable.build (ImplicationCover.base f)) C O :=
  GuardImplicationTable.build_poly.comp (filter (unary_le' (length_list L) (const 2)))

theorem queries_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => queries p.1 p.2) S Js := by
  let view := encPair C (encPair O C)
  let ready := augmented_poly.prod ((frame_poly.comp augmented_poly).prod pending_poly)
  let input := fst view R
  let c := snd view R
  let query := stage_poly.comp ((input.fst'.prod input.snd'.fst').prod c)
  let run := mapWithInput (f := fun (p : CNF Nat × GuardImplicationTable.Oracle × CNF Nat) v =>
    stage p.1 p.2.1 v) (snd C (encPair O C)).snd' query
  exact (run.comp ready).of_enc_eq (fun _ => rfl)

theorem accepts_poly : ComputableInPolyTime (fun p : List (CNF Nat) × Job => accepts p.1 p.2)
    (encPair Sets J) B := by
  let space := encPair Sets J
  let hdr := fst space C
  let item := snd space C
  refine (optionElimWithInput (body := fun (p : List (CNF Nat) × Job) f => p.1.contains f)
    (snd Sets J).snd' (const false) (contains hdr.fst' item)).of_enc_eq ?_
  rintro ⟨book,p,value⟩
  cases value <;> rfl

theorem fresh_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => fresh p.1 p.2) S C := by
  let source := encPair Sets Js
  let data := fst source J
  let mark := accepts_poly.comp (data.fst'.prod (snd source J))
  let kept := filterWithInput (test := fun (p : List (CNF Nat) × Jobs) j => accepts p.1 j)
    (snd Sets Js) mark
  let result := (map (fst R (encOption C))).comp (kept.comp (negative_poly.prod id'))
  exact (result.comp queries_poly).of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => step p.1 p.2) S C := by
  let T := encPair C (encPair C C)
  let box := fst T R
  let q := snd T R
  let test := bool_or' (contains box.snd'.fst' q) (contains box.snd'.snd' q)
  let select := filterWithInput (test := fun (p : CNF Nat × CNF Nat × CNF Nat) q =>
    p.2.1.contains q || p.2.2.contains q) (fst C (encPair C C)) test
  let packed := (fst Pr C).snd'.prod ((snd Pr C).prod fresh_poly)
  exact (select.comp packed).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime (fun p : Problem × Work => tick p.1 p.2)
    (encPair Pr W) W := by
  let w := snd Pr W
  let next := step_poly.comp ((fst Pr W).prod w.snd')
  have mark : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => (p.1 == p.2,p.1))
      (encPair C C) W := (beq (fst C C) (snd C C)).prod (fst C C)
  refine (w.fst'.ite' w (mark.comp (next.prod w.snd'))).of_enc_eq ?_
  rintro ⟨p,b,rows⟩
  cases b <;> rfl

theorem close_poly : ComputableInPolyTime close Pr C := by
  let count := (length_list R).comp (snd C C)
  let init := const (encIn := Pr) (encOut := W) (false,[])
  have initial (p : Problem) : Valid p (false,[]) := ⟨List.nil_sublist _,by simp⟩
  have bounded (p : Problem) (w : Work) (good : Valid p w) : (W w).length ≤ (Pr p).length+3 := by
    have facts := length_encList_sublist R good.1
    change (C w.2).length ≤ (C p.2).length at facts
    have flag : (B w.1).length = 1 := by cases w.1 <;> rfl
    change (encPair B C w).length ≤ (encPair C C p).length+3
    rw [length_encPair,flag,length_encPair]
    omega
  have loop := (iterateWith_spec (step := tick) (id' (encIn := Pr)) count init tick_poly
    (fun p _ w => Valid p w) initial
    (fun _ _ _ _ prior => (tick_spec prior).1)
    (size := fun p => (Pr p).length+3) (PolyBounded.self.add (.const 3))
    (fun p _ w _ h => bounded p w h)).1
  exact (snd B C).comp loop

theorem raw_round_bound (f : CNF Nat) : (prepare f).2.length ≤ 1+2*f.numVars^2 :=
  CachedDenials.keys_bound f

theorem closedFormula_poly : ComputableInPolyTime closedFormula C C :=
  augmented_poly.comp (prepare_poly.prod (close_poly.comp prepare_poly))

theorem tryClosed_poly (k cap : Nat) : ComputableInPolyTime (tryClosed k cap) C OB :=
  (afterLearn_poly k cap).comp closedFormula_poly

theorem older_poly (k cap : Nat) : ComputableInPolyTime (older k cap) C OB := by
  let pass := (optionSome B).comp (snd C B)
  let first := (afterLearn_poly k cap).comp enrich_poly
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (CachedDenials.afterInspect_poly k cap) pass).of_enc_eq ?_
  intro f
  let x := afterLearn k cap (ConditionalCapacity.enrich f)
  let y := CachedDenials.afterInspect k cap f
  change OB (x.orElse fun _ => y) = OB (x.elim y some)
  cases x <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let pass := (optionSome B).comp (snd C B)
  let later := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryClosed_poly k cap) (older_poly k cap) pass
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Capacity.inspect_poly later pass).of_enc_eq ?_
  intro f
  let x := Capacity.inspect f
  let y := tryClosed k cap f
  let z := older k cap f
  change OB (x.orElse fun _ => y.orElse fun _ => z) = OB (x.elim (y.elim z some) some)
  cases x <;> cases y <;> rfl

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback
