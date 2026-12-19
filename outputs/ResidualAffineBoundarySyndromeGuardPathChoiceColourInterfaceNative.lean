import ResidualAffineBoundarySyndromeGuardPathChoiceColourInterfaceArity
import ResidualColourApexFoldNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (adjacent adjacent_poly)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4450

abbrev Entry := Nat × Mask
abbrev Report := (Nat × Nat) × Bool

def table (g : ColourApexFold.Graph) (p : List Pin) : List Entry :=
  g.1.dedup.map (fun u => (u,mask g p u))

def answer (g : ColourApexFold.Graph) (a b : Entry) : Report :=
  ((a.1,b.1),pairTest (adjacent g a.1 b.1) a.2 b.2)

def reports (g : ColourApexFold.Graph) (p : List Pin) : List Report :=
  let seen := table g p
  seen.flatMap (fun a => seen.map (answer g a))

theorem table_exact (g : ColourApexFold.Graph) (p : List Pin) (u : Nat) (m : Mask) :
    (u,m) ∈ table g p ↔ u ∈ g.1 ∧ m = mask g p u := by
  simp [table,and_left_comm,eq_comm]

theorem table_length (g : ColourApexFold.Graph) (p : List Pin) :
    (table g p).length = g.1.dedup.length := by
  simp [table]

theorem reports_exact (g : ColourApexFold.Graph) (p : List Pin) (u v : Nat) (b : Bool) :
    ((u,v),b) ∈ reports g p ↔
      u ∈ g.1 ∧ v ∈ g.1 ∧ (b = true ↔ extendible g u v p) := by
  constructor
  · intro used
    unfold reports at used
    obtain ⟨⟨a,l⟩,seenA,used⟩ := List.mem_flatMap.mp used
    obtain ⟨⟨c,r⟩,seenB,eq⟩ := List.mem_map.mp used
    obtain ⟨ha,rfl⟩ := (table_exact g p a l).mp seenA
    obtain ⟨hc,rfl⟩ := (table_exact g p c r).mp seenB
    simp only [answer,Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨ha,hc,pairTest_exact g a c p⟩
  · rintro ⟨hu,hv,correct⟩
    have yesA := (table_exact g p u (mask g p u)).mpr ⟨hu,rfl⟩
    have yesB := (table_exact g p v (mask g p v)).mpr ⟨hv,rfl⟩
    have eq : pairTest (adjacent g u v) (mask g p u) (mask g p v) = b :=
      Bool.eq_iff_iff.mpr ((pairTest_exact g u v p).trans correct.symm)
    exact List.mem_flatMap.mpr ⟨_,yesA,List.mem_map.mpr ⟨_,yesB,by simp [answer,eq]⟩⟩

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encFinEnum Color
private abbrev G := encPair (encList N) (encList (encPair N N))
private abbrev P := encPair N C
private abbrev Ps := encList P
private abbrev M := encPair B (encPair B B)
private abbrev E := encPair N M
private abbrev Es := encList E
private abbrev J := encPair (encPair N N) B
private abbrev Js := encList J
private abbrev Source := encPair G Ps
private abbrev Context := encPair Source N

private theorem hits_poly :
    ComputableInPolyTime (fun x : ((ColourApexFold.Graph × List Pin) × Nat) × Color × Pin =>
      hits x.1.1.1 x.1.2 x.2.1 x.2.2) (encPair Context (encPair C P)) B := by
  let arg := fst Context (encPair C P)
  let p := snd Context (encPair C P)
  let near := adjacent_poly.comp (arg.fst'.fst'.prod (arg.snd'.prod p.snd'.fst'))
  exact bool_and' near (beq p.snd'.snd' p.fst')

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem openAt_poly (c : Color) :
    ComputableInPolyTime (fun x : (ColourApexFold.Graph × List Pin) × Nat => openAt x.1.1 x.1.2 x.2 c)
      Context B := by
  let root := fst Context P
  let pair := (const (encIn := encPair Context P) (encOut := C) c).prod (snd Context P)
  let test := hits_poly.comp (root.prod pair)
  exact bool_not.comp (anyWithInput
    (test := fun (x : (ColourApexFold.Graph × List Pin) × Nat) p => hits x.1.1 x.2 c p)
    (fst Source N).snd' test)

theorem mask_poly :
    ComputableInPolyTime (fun x : (ColourApexFold.Graph × List Pin) × Nat => mask x.1.1 x.1.2 x.2)
      Context M :=
  (openAt_poly 0).prod ((openAt_poly 1).prod (openAt_poly 2))

theorem table_poly : ComputableInPolyTime (fun p : ColourApexFold.Graph × List Pin => table p.1 p.2)
    Source Es :=
  mapWithInput (f := fun (p : ColourApexFold.Graph × List Pin) u => (u,mask p.1 p.2 u))
    ((AutarkyProfile.dedup_poly N).comp (fst G Ps).fst') ((snd Source N).prod mask_poly)

private abbrev MC := encPair M C

private theorem has_poly : ComputableInPolyTime (fun p : Mask × Color => has p.1 p.2) MC B := by
  let m := fst M C
  let c := snd M C
  let routine := (decide_eq' c (const (encOut := C) 0)).ite m.fst'
    ((decide_eq' c (const (encOut := C) 1)).ite m.snd'.fst' m.snd'.snd')
  exact routine.of_enc_eq (fun p => by
    by_cases zero : p.2 = 0 <;> by_cases one : p.2 = 1 <;> simp [has,zero,one])

private theorem someColour_poly : ComputableInPolyTime someColour M B := by
  let m := id' (encIn := M)
  exact bool_or' (bool_or' m.fst' m.snd'.fst') m.snd'.snd'

private theorem only_poly : ComputableInPolyTime (fun p : Mask × Color => only p.1 p.2) MC B := by
  let root := fst MC C
  let d := snd MC C
  let test := bool_or' (beq d root.snd') (bool_not.comp (has_poly.comp (root.fst'.prod d)))
  exact bool_and' has_poly (allWithInput (test := fun (p : Mask × Color) d => d == p.2 || !has p.1 d)
    (const (encOut := encList C) (List.finRange 3)) test)

private abbrev MM := encPair M M
private abbrev Q := encPair B MM

theorem pairTest_poly : ComputableInPolyTime (fun p : Bool × Mask × Mask => pairTest p.1 p.2.1 p.2.2) Q B := by
  let left := (snd B MM).fst'
  let right := (snd B MM).snd'
  let root := fst Q C
  let c := snd Q C
  let together := bool_and' (only_poly.comp ((left.comp root).prod c))
    (only_poly.comp ((right.comp root).prod c))
  let clash := anyWithInput (test := fun (p : Bool × Mask × Mask) c => only p.2.1 c && only p.2.2 c)
    (const (encOut := encList C) (List.finRange 3)) together
  exact bool_and' (bool_and' (someColour_poly.comp left) (someColour_poly.comp right))
    (bool_not.comp (bool_and' (fst B MM) clash))

private theorem answer_poly :
    ComputableInPolyTime (fun p : ColourApexFold.Graph × Entry × Entry => answer p.1 p.2.1 p.2.2)
      (encPair G (encPair E E)) J := by
  let a := (snd G (encPair E E)).fst'
  let b := (snd G (encPair E E)).snd'
  let names := a.fst'.prod b.fst'
  let edge := adjacent_poly.comp ((fst G (encPair E E)).prod names)
  exact names.prod (pairTest_poly.comp (edge.prod (a.snd'.prod b.snd')))

private theorem fromTable_poly :
    ComputableInPolyTime (fun p : ColourApexFold.Graph × List Entry =>
      p.2.flatMap (fun a => p.2.map (answer p.1 a))) (encPair G Es) Js := by
  let H := encPair G Es
  let one := fst (encPair H E) E
  let args := one.fst'.fst'.prod (one.snd'.prod (snd (encPair H E) E))
  let row := mapWithInput (f := fun (p : (ColourApexFold.Graph × List Entry) × Entry) b => answer p.1.1 p.2 b)
    (fst H E).snd' (answer_poly.comp args)
  exact flatMapWithInput (f := fun (p : ColourApexFold.Graph × List Entry) a => p.2.map (answer p.1 a))
    (snd G Es) row

theorem reports_poly : ComputableInPolyTime (fun p : ColourApexFold.Graph × List Pin => reports p.1 p.2)
    Source Js :=
  fromTable_poly.comp ((fst G Ps).prod table_poly)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface
