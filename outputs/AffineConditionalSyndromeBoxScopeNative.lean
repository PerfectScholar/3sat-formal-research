import AffineConditionalSyndromeBoxScope

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BoxCover

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Occurrence (patterns)

private abbrev W := encBits
private abbrev U := encUnary
private abbrev B := encBool
private abbrev A := encList W
private abbrev P := encPair W W
private abbrev H := encPair P W

private theorem anyBit_poly : ComputableInPolyTime (fun p : Bits => p.any id) W B :=
  bitsAnyWithInput (test := fun (_ : Bits) b => b) id' (snd W B)

theorem hit_poly : ComputableInPolyTime (fun p : (Bits × Bits) × Bits => hit p.1.1 p.1.2 p.2) H B := by
  let row := fst H U
  let j := snd H U
  let active := bitsGetDWithInput row.fst'.fst' j false
  let left := bitsGetDWithInput row.fst'.snd' j false
  let right := bitsGetDWithInput row.snd' j false
  have agree := bool_or' (bool_not.comp active) (beq left right)
  have each := allWithInput (test := fun (p : (Bits × Bits) × Bits) j =>
    !(bit p.1.1 j) || (bit p.1.2 j == bit p.2 j)) (const (List.range 3)) agree
  exact bool_and' (anyBit_poly.comp (fst P W).fst') each

theorem box_poly : ComputableInPolyTime (fun p : Bits × Bits => box p.1 p.2) P W :=
  mapToBitsWithInput (f := fun (p : Bits × Bits) x => hit p.1 p.2 x) (const (encOut := A) patterns) hit_poly

theorem merge_poly : ComputableInPolyTime (fun p : Bits × Bits => merge p.1 p.2) P W := by
  let data := fst P U
  let j := snd P U
  exact mapToBitsWithInput (f := fun (p : Bits × Bits) i => bit p.1 i || bit p.2 i)
    (const (encOut := encList U) (List.range 8))
    (bool_or' (bitsGetDWithInput data.fst' j false) (bitsGetDWithInput data.snd' j false))

attribute [local irreducible] box merge

private theorem additions_poly : ComputableInPolyTime additions W A :=
  mapConst patterns (fun b _ => box_poly.comp ((id' (encIn := W)).prod (const (encOut := W) b)))

attribute [local irreducible] additions

theorem advance_poly :
    ComputableInPolyTime (fun p : List Bits × Bits => advance p.1 p.2) (encPair A W) A := by
  let D := encPair A A
  let Old := encPair D W
  have layer : ComputableInPolyTime (fun q : (List Bits × List Bits) × Bits => q.1.2.map (merge q.2)) Old A :=
    mapWithInput (f := fun (q : (List Bits × List Bits) × Bits) w => merge q.2 w)
      (fst D W).snd' (merge_poly.comp ((fst Old W).snd'.prod (snd Old W)))
  have produce : ComputableInPolyTime (fun q : List Bits × List Bits => q.1.flatMap fun u => q.2.map (merge u)) D A :=
    flatMapWithInput (f := fun (q : List Bits × List Bits) u => q.2.map (merge u)) (fst A A) layer
  have core : ComputableInPolyTime (fun q : List Bits × List Bits => (q.1.flatMap fun u => q.2.map (merge u)).dedup) D A :=
    (CanonicalResidual.AutarkyProfile.dedup_poly W).comp produce
  exact core.comp ((fst A W).prod (additions_poly.comp (snd A W)))

private theorem table_bound (xs : List Bits) (width : ∀ w ∈ xs, w.length = 8) :
    (A xs).length ≤ 17 * xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have size := width a List.mem_cons_self
    have tail := ih (fun w hw => width w (List.mem_cons_of_mem _ hw))
    change (encList W (a :: xs)).length ≤ _
    simp only [encList_cons,List.length_append,length_frame,List.length_cons]
    change 2 * a.length + 1 + (A xs).length ≤ _
    omega

theorem states_poly : ComputableInPolyTime states A A := by
  have rev : ComputableInPolyTime (List.reverse : List Bits → List Bits) A A := by fun_prop
  apply foldl_of_bounded_growth rev (const [blank]) advance_poly (growth := 17*256+1)
  intro table p
  have fits := table_bound (advance table p) (fun _ => advance_word)
  have ways := advance_capacity table p
  omega

theorem covers_poly : ComputableInPolyTime covers A B :=
  contains states_poly (const full)

end BooleanWitnessAlgebra.Conditional.Syndrome.BoxCover

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open SupportPeel (Rows Row)

private abbrev W := encBits
private abbrev A := encList W
private abbrev B := encBool
private abbrev N := encNat
private abbrev S := encList N
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev E := encPair R encUnary
private abbrev ES := encList E

theorem profile_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => profile p.1 p.2) (encPair S R) W := by
  let ctx := fst (encPair S R) N
  let names : ComputableInPolyTime (fun c : Clause Nat => c.map Prod.fst) R S := map (fst N B)
  exact mapToBitsWithInput (fst S R) (contains (names.comp ctx.snd') (snd (encPair S R) N))

theorem profiles_poly : ComputableInPolyTime (fun p : List Nat × Rows => profiles p.1 p.2) (encPair S ES) A := by
  let ctx := fst (encPair S ES) E
  exact mapWithInput (snd S ES) (profile_poly.comp (ctx.fst'.prod (snd (encPair S ES) E).fst'))

def accepts (s : List Nat) (rs : Rows) : Bool :=
  decide (s.length ≤ 3) && !(BoxCover.covers (profiles s rs))

theorem accepts_poly : ComputableInPolyTime (fun p : List Nat × Rows => accepts p.1 p.2) (encPair S ES) B :=
  bool_and' (unary_le' ((length_list N).comp (fst S ES)) (const 3))
    (bool_not.comp (BoxCover.covers_poly.comp profiles_poly))

end BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope
