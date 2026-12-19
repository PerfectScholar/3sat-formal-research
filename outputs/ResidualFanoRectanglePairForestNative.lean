import ResidualFanoRectanglePairForestRank

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 2700000
set_option maxRecDepth 7600
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev S := encParityRow
private abbrev W := encParityCNF
private abbrev Query := encPair C Es

private theorem edge_poly : ComputableInPolyTime (fun p : Nat × Nat => edge p.1 p.2) E E := by
  let u := fst N N
  let v := snd N N
  let ordered := binary_le' u v
  exact ((binary_add' (ite_decide ordered u v) (const 1)).prod
    (binary_add' (ite_decide ordered v u) (const 1))).of_enc_eq
      (fun p => by simp [edge,min_def,max_def])

private theorem at_poly (i : Nat) :
    ComputableInPolyTime (fun c : Clause Nat => c.getD i (0,false)) R L :=
  listGetDWithInput id' (const (encOut := U) i) (0,false)

private theorem triangle_poly : ComputableInPolyTime triangle R Es := by
  let join (i j : Nat) := edge_poly.comp ((at_poly i).fst'.prod (at_poly j).fst')
  exact cons' (join 0 1) (cons' (join 0 2) (cons' (join 1 2) (const [])))

theorem deck_poly : ComputableInPolyTime deck C Es :=
  CanonicalResidual.NAE.listFlatMap_poly triangle_poly

private theorem observe_poly : ComputableInPolyTime
    (fun p : Lit × Lit => observe p.1 p.2) (encPair L L) encParityLiteral := by
  let x := fst L L
  let y := snd L L
  exact (cons' x.fst' (cons' y.fst' (const []))).prod (beq x.snd' y.snd')

private theorem choices_poly : ComputableInPolyTime choices R W := by
  let test (i j : Nat) := observe_poly.comp ((at_poly i).prod (at_poly j))
  let row (i j k : Nat) := cons' (test i j) (cons' (test i k) (const []))
  exact cons' (row 0 1 2) (cons' (row 1 0 2) (cons' (row 2 0 1) (const [])))

private theorem available_poly :
    ComputableInPolyTime (fun p : List Edge × Row => available p.1 p.2) (encPair Es S) B := by
  let input := encPair Es S
  have edges := supportEdges_poly.comp (cons' (snd Es S) (const []))
  exact allWithInput (test := fun (p : List Edge × Row) e => p.1.contains e)
    edges (contains (fst input E).fst' (snd input E))

private theorem choose_poly :
    ComputableInPolyTime (fun p : List Edge × Clause Nat => choose p.1 p.2)
      (encPair Es R) (encOption S) := by
  let input := encPair Es R
  have opts := choices_poly.comp (snd Es R)
  have run := available_poly.comp ((fst input S).fst'.prod (snd input S))
  exact findWithInput (test := fun (p : List Edge × Clause Nat) r => available p.1 r) opts run

private theorem covered_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Edge => covers p.2 p.1) Query B := by
  let c := snd Query R
  let tree := (fst Query R).snd'
  let selected := choose_poly.comp (tree.prod c)
  have hasRow := optionElimWithInput (body := fun (_ : (CNF Nat × List Edge) × Clause Nat) (_ : Row) => true)
    selected (const (encOut := B) false) (const true)
  have touch : ComputableInPolyTime
      (fun p : (CNF Nat × List Edge) × Clause Nat => (choose p.1.2 p.2).isSome)
      (encPair Query R) B :=
    hasRow.of_enc_eq (fun p => by simp only [Function.comp_apply]; cases choose p.1.2 p.2 <;> rfl)
  exact allWithInput (test := fun (p : CNF Nat × List Edge) c => (choose p.2 c).isSome) (fst C Es) touch

theorem compile_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Edge => compile p.2 p.1) Query W := by
  let c := snd Query R
  let tree := (fst Query R).snd'
  let selected := choose_poly.comp (tree.prod c)
  have getRow := optionElimWithInput (body := fun (_ : (CNF Nat × List Edge) × Clause Nat) (r : Row) => r)
    selected (const []) (snd (encPair Query R) S)
  have touch : ComputableInPolyTime
      (fun p : (CNF Nat × List Edge) × Clause Nat => (choose p.1.2 p.2).getD [])
      (encPair Query R) S :=
    getRow.of_enc_eq (fun p => by simp only [Function.comp_apply]; cases choose p.1.2 p.2 <;> rfl)
  exact mapWithInput (f := fun (p : CNF Nat × List Edge) c => (choose p.2 c).getD []) (fst C Es) touch

theorem solveWith_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Edge => solveWith p.1 p.2) Query (encOption B) := by
  let accept := bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp (fst C Es)) covered_poly
  exact accept.ite (solveForest_poly.comp compile_poly) (const none)

private theorem count_poly :
    ComputableInPolyTime (fun p : List Edge × Edge => p.1.count p.2) (encPair Es E) U := by
  let input := encPair Es E
  have matching := beq (snd input E) (fst input E).snd'
  have filtered := filterWithInput (test := fun (p : List Edge × Edge) e => e == p.2)
    (fst Es E) matching
  exact ((length_list E).comp filtered).of_enc_eq
    (fun p => by simp [List.count_eq_countP,List.countP_eq_length_filter])

private theorem bucket_poly :
    ComputableInPolyTime (fun p : List Edge × Nat => bucket p.1 p.2) (encPair Es U) Es := by
  let input := encPair Es U
  have candidates := (AutarkyProfile.dedup_poly E).comp (fst Es U)
  have occurrences := count_poly.comp ((fst input E).fst'.prod (snd input E))
  exact filterWithInput (test := fun (p : List Edge × Nat) e => p.1.count e == p.2)
    candidates (beq occurrences (fst input E).snd')

theorem ranked_poly : ComputableInPolyTime ranked Es Es := by
  have indices := unary_range' (unary_add' (length_list E) (const 1))
  exact flatMapWithInput (f := bucket) indices bucket_poly

theorem build_poly : ComputableInPolyTime build C Es :=
  greedyTree_poly.comp (ranked_poly.comp deck_poly)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  solveWith_poly.comp (id'.prod build_poly)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest
