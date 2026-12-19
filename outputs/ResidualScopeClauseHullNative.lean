import ResidualScopeClauseHull
import ResidualPureSweepNative

/-! Recognize the exact cases and evaluate only the supplied first-moment generators. -/
namespace CanonicalResidual.PinSummary.ClauseHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Partial (HasHit)

abbrev Query := Clause Nat × Clause Nat
abbrev Generator := List Nat
abbrev Input := Query × List Generator

def assignment (g : Generator) (v : Nat) : Bool := g.contains v

def generatedRows (gs : List Generator) : Set (Nat → Bool) := {a | ∃ g ∈ gs, assignment g = a}

def passes (q : Query) (g : Generator) : Bool :=
  q.1.eval (assignment g) && q.2.eval (assignment g)

def scan (p : Input) : Bool := p.2.any (passes p.1)

theorem scan_exact (p : Input) :
    scan p = true ↔ HasHit (generatedRows p.2) (pairQuery p.1.1 p.1.2) := by
  constructor
  · rintro good
    obtain ⟨g,used,check⟩ := List.any_eq_true.mp good
    exact ⟨assignment g,⟨g,used,rfl⟩,Bool.and_eq_true_iff.mp check⟩
  · rintro ⟨_,⟨g,used,rfl⟩,good⟩
    exact List.any_eq_true.mpr ⟨g,used,Bool.and_eq_true_iff.mpr good⟩

def run (p : Input) : Option Bool :=
  if collapse p.1.1 p.1.2 then some (scan p) else none

theorem run_exact {p : Input} {b : Bool} (answered : run p = some b) {rows : Set (Nat → Bool)}
    (represented : summary raw rows = summary raw (generatedRows p.2)) :
    b = true ↔ HasHit rows (pairQuery p.1.1 p.1.2) := by
  unfold run at answered
  split at answered
  · rename_i ok
    rw [← Option.some.inj answered]
    exact (scan_exact p).trans (same_summary_same_answer ok represented)
  · contradiction

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair R R
private abbrev G := encList N
private abbrev GS := encList G
private abbrev P := encPair Q GS

theorem taut_poly : ComputableInPolyTime (taut (I := Nat)) R B := by
  let row := fst R L
  let lit := snd R L
  let flip := lit.fst'.prod (bool_not.comp lit.snd')
  have test : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.contains (p.2.1,!p.2.2))
      (encPair R L) B := PureSweep.contains_poly.comp (row.prod flip)
  exact anyWithInput (test := fun (r : Clause Nat) l => r.contains (l.1,!l.2)) (id' (encIn := R)) test

theorem hasName_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => hasName p.1 p.2) (encPair R N) B := by
  let e := encPair R N
  let var := (snd e L).fst'
  let name := (fst e L).snd'
  exact anyWithInput (test := fun (p : Clause Nat × Nat) l => decide (l.1 = p.2)) (fst R N)
    (decide_eq' var name)

private theorem subNames_poly :
    ComputableInPolyTime (fun p : Query => subNames p.1 p.2) Q B := by
  let name := (snd Q L).fst'
  let row := (fst Q L).snd'
  have test : ComputableInPolyTime (fun p : Query × Literal Nat => hasName p.1.2 p.2.1)
      (encPair Q L) B := hasName_poly.comp (row.prod name)
  exact allWithInput (test := fun (p : Query) (l : Literal Nat) => hasName p.2 l.1) (fst R R) test

private theorem subLits_poly :
    ComputableInPolyTime (fun p : Query => subLits p.1 p.2) Q B :=
  allWithInput (test := fun (p : Query) l => p.2.contains l) (fst R R)
    (PureSweep.contains_poly.comp ((fst Q L).snd'.prod (snd Q L)))

theorem collapse_poly : ComputableInPolyTime (fun p : Query => collapse p.1 p.2) Q B := by
  let left := fst R R
  let right := snd R R
  let flip := right.prod left
  let sames := bool_and' subNames_poly (subNames_poly.comp flip)
  let tauts := bool_or' (taut_poly.comp left) (taut_poly.comp right)
  exact bool_or' (bool_or' (bool_or' tauts sames) subLits_poly) (subLits_poly.comp flip)

private theorem assignment_poly :
    ComputableInPolyTime (fun p : Generator × Nat => assignment p.1 p.2) (encPair G N) B := by
  let state := encPair G N
  let eq := beq (fst state N).snd' (snd state N)
  have h := anyWithInput (test := fun (p : Generator × Nat) v => p.2 == v) (fst G N) eq
  exact h.of_enc_eq fun p => congrArg B List.contains_eq_any_beq

private theorem passes_poly : ComputableInPolyTime (fun p : Query × Generator => passes p.1 p.2)
    (encPair Q G) B := by
  let state := encPair Q G
  have bit : ComputableInPolyTime (fun p : (Query × Generator) × Nat => assignment p.1.2 p.2)
      (encPair state N) B :=
    assignment_poly.comp ((fst state N).snd'.prod (snd state N))
  have left := Clause.computableInPolyTime_eval (encV := N) (σ := fun (p : Query × Generator) v => assignment p.2 v)
    (c := fun p => p.1.1) (fst Q G).fst' bit
  have right := Clause.computableInPolyTime_eval (encV := N) (σ := fun (p : Query × Generator) v => assignment p.2 v)
    (c := fun p => p.1.2) (fst Q G).snd' bit
  exact bool_and' left right

theorem scan_poly : ComputableInPolyTime scan P B :=
  anyWithInput (test := fun (p : Input) g => passes p.1 g) (snd Q GS)
    (passes_poly.comp ((fst P G).fst'.prod (snd P G)))

theorem run_poly : ComputableInPolyTime run P (encOption B) :=
  (collapse_poly.comp (fst Q GS)).ite ((optionSome B).comp scan_poly) (const none)

end CanonicalResidual.PinSummary.ClauseHull
