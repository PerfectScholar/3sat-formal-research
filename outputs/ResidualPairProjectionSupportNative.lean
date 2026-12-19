import ResidualPairProjectionSupportSynthesis

namespace CanonicalResidual.PairProjectionSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input)

set_option maxHeartbeats 860000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Vs := encList N
private abbrev Vss := encList Vs
private abbrev X := PairProjection.encInput
private abbrev Y := encPair X N
private abbrev Fs := encList C
private abbrev D := encPair X Vs
private abbrev H := encPair D C

theorem slice_poly (b : Bool) : ComputableInPolyTime
    (fun q : Input × Nat => slice q.1 q.2 b) Y Fs := by
  let v := (fst Y C).snd'
  let g := snd Y C
  have run := TwoTerminal.restrict_poly.comp (g.prod (v.prod (const (encOut := B) b)))
  exact mapWithInput (f := fun (q : Input × Nat) (g : CNF Nat) => g.restrict q.2 b)
    (JointPivot.pool_poly.comp (fst X N)) run

attribute [local irreducible] slice in
theorem impliesSlice_poly (src dst : Bool) : ComputableInPolyTime
    (fun q : Input × Nat => impliesSlice q.1 q.2 src dst) Y B := by
  let frame := encPair Y Fs
  have test := JointPhaseCover.covers_poly.comp ((snd frame C).prod (fst frame C).snd')
  have run := allWithInput (test := fun (q : (Input × Nat) × List (CNF Nat)) g =>
    JointPhaseCover.covers (g,q.2)) ((slice_poly src).comp (fst Y Fs)) test
  exact run.comp (id'.prod (slice_poly dst))

theorem sensitive_poly : ComputableInPolyTime (fun q : Input × Nat => sensitive q.1 q.2) Y B :=
  bool_not.comp (bool_and' (impliesSlice_poly false true) (impliesSlice_poly true false))

theorem support_poly : ComputableInPolyTime support X Vs :=
  filterWithInput (test := fun p v => sensitive p v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C (encPair N N))) sensitive_poly

theorem lists_poly {α : Type} (E : α ↪ List Bool) (k : Nat) :
    ComputableInPolyTime (lists k) (encList E) (encList (encList E)) := by
  let A := encList E
  let As := encList A
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let env := encPair A E
    have add := cons' (fst env A).snd' (snd env A)
    have step := mapWithInput (f := fun (p : List α × α) xs => p.2 :: xs) (ih.comp (fst A E)) add
    have collect := flatMapWithInput (f := fun (pool : List α) e => (lists k pool).map (e :: ·))
      (id' (encIn := A)) step
    exact cons' (const (encOut := A) []) collect

private theorem isEmpty_poly : ComputableInPolyTime (List.isEmpty (α := Nat)) Vs B := by
  apply (decide_eq' (length_list N) (const (encOut := U) 0)).of_enc_eq
  intro vs
  cases vs <;> rfl

theorem masks_poly (n : Nat) : ComputableInPolyTime (masks n) Vs Vss := by
  induction n with
  | zero => exact const [[]]
  | succ n ih =>
    let env := encPair Vss N
    have add := cons' (fst env Vs).snd' (snd env Vs)
    have prepend := mapWithInput (f := fun (p : List (List Nat) × Nat) vs => p.2 :: vs)
      (fst Vss N) add
    have branch := listAppend' (fst Vss N) prepend
    have trimmed := ih.comp (tail (encA := N))
    let head := headD (encA := N) (encL := Vs) 0
    apply (isEmpty_poly.ite (const (encOut := Vss) [[]]) (branch.comp (trimmed.prod head))).of_enc_eq
    intro vs
    cases vs <;> rfl

theorem alphabet_poly : ComputableInPolyTime alphabet Vs R := by
  let lit (b : Bool) := (id' (encIn := N)).prod (const (encOut := B) b)
  have signs := cons' (lit false) (cons' (lit true) (const (encOut := R) []))
  exact flatMapWithInput (f := fun (_ : List Nat) (v : Nat) => [(v,false),(v,true)])
    (id' (encIn := Vs)) (signs.comp (snd Vs N))

theorem options_poly (k w : Nat) : ComputableInPolyTime (options k w) Vs Fs :=
  (lists_poly R k).comp ((lists_poly L w).comp alphabet_poly)

private theorem chosen_poly : ComputableInPolyTime (fun q : List Nat × Nat => q.1.contains q.2)
    (encPair Vs N) B := contains (fst Vs N) (snd Vs N)

theorem evaluate_poly : ComputableInPolyTime (fun q : Input × List Nat => eval q.1 q.2.contains) D B := by
  have assignment : ComputableInPolyTime
      (fun q : ((Input × List Nat) × CNF Nat) × Nat => q.1.1.2.contains q.2)
      (encPair (encPair D C) N) B :=
    chosen_poly.comp ((fst (encPair D C) N).fst'.snd'.prod (snd (encPair D C) N))
  have row : ComputableInPolyTime (fun q : (Input × List Nat) × CNF Nat => q.2.eval q.1.2.contains)
      (encPair D C) B :=
    CNF.computableInPolyTime_eval (snd D C) assignment
  exact anyWithInput (test := fun (q : Input × List Nat) g => g.eval q.2.contains)
    (JointPivot.pool_poly.comp (fst X Vs)) row

theorem check_poly (cap : Nat) : ComputableInPolyTime
    (fun q : (Input × List Nat) × CNF Nat => check cap q.1.1 q.1.2 q.2) H B := by
  let scope := encPair H Vs
  have assignment : ComputableInPolyTime (fun q : (((Input × List Nat) × CNF Nat) × List Nat) × Nat =>
      q.1.2.contains q.2) (encPair scope N) B :=
    chosen_poly.comp ((fst scope N).snd'.prod (snd scope N))
  have candidate : ComputableInPolyTime
      (fun q : ((Input × List Nat) × CNF Nat) × List Nat => q.1.2.eval q.2.contains) scope B :=
    CNF.computableInPolyTime_eval (fst H Vs).snd' assignment
  have actual : ComputableInPolyTime
      (fun q : ((Input × List Nat) × CNF Nat) × List Nat => eval q.1.1.1 q.2.contains) scope B :=
    evaluate_poly.comp ((fst H Vs).fst'.fst'.prod (snd H Vs))
  have test : ComputableInPolyTime (fun q : ((Input × List Nat) × CNF Nat) × List Nat =>
      q.1.2.eval q.2.contains == eval q.1.1.1 q.2.contains) scope B := beq candidate actual
  exact allWithInput (test := fun (q : (Input × List Nat) × CNF Nat) chosen =>
    q.2.eval chosen.contains == eval q.1.1 chosen.contains)
    ((masks_poly cap).comp (fst D C).snd') test

attribute [local irreducible] options check in
theorem synthesizeOn_poly (k w : Nat) : ComputableInPolyTime
    (fun q : Input × List Nat => synthesizeOn k w q.1 q.2) D (encOption C) := by
  have fit := unary_le' ((length_list N).comp (snd X Vs)) (const (encOut := U) (k*w))
  have attempt := findWithInput (test := fun (q : Input × List Nat) g => check (k*w) q.1 q.2 g)
    ((options_poly k w).comp (snd X Vs)) (check_poly (k*w))
  refine (fit.ite attempt (const none)).of_enc_eq ?_
  rintro ⟨p,vs⟩
  simp only [synthesizeOn,Function.comp_apply,decide_eq_true_eq]

attribute [local irreducible] synthesizeOn support in
theorem synthesize_poly (k w : Nat) : ComputableInPolyTime (synthesize k w) X (encOption C) :=
  (synthesizeOn_poly k w).comp (id'.prod support_poly)

end CanonicalResidual.PairProjectionSupport
