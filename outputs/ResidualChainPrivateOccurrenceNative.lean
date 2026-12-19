
import ResidualChainPrivateOccurrence
import ResidualTransversalSeparateRowsNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Vertex encVertex checkedSource checkedSource_poly checkedSource_limits checkedSource_exact)
open ConflictTransversal.ClassRelaxation.SeparateRows (spread spread_poly spread_exact spread_width spread_occurrences)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev S := encList U
private abbrev P := encPair S U
private abbrev Q := encPair P U
private abbrev E := encPair N (encPair N N)
private abbrev Es := encList E
private abbrev VE := encPair encVertex encVertex

set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private theorem flag_poly : ComputableInPolyTime (fun p : Nat × Nat => flag p.1 p.2) (encPair N N) N :=
  binary_mul' (const 2) (binary_pair' (fst N N) (snd N N))

private theorem flagIndex_poly : ComputableInPolyTime (fun p : Vertex => flag p.1 p.2) encVertex N :=
  flag_poly.comp ((unary_to_binary.comp (fst U U)).prod (unary_to_binary.comp (snd U U)))

private theorem ticketName_poly : ComputableInPolyTime ticketName encVertex N :=
  binary_add' flagIndex_poly (const 1)

private theorem range_poly : ComputableInPolyTime List.range U S :=
  (unary_range' (id' (encIn := U))).of_enc_eq (fun _ => by simp)

private theorem indices_poly : ComputableInPolyTime (fun sizes : Lengths => List.range sizes.length) S S :=
  range_poly.comp (length_list U)

private theorem width_poly :
    ComputableInPolyTime (fun p : Lengths × Nat => Width p.1 p.2) P U :=
  listGetDWithInput (fst S U) (snd S U) 0

private theorem rooted_poly : ComputableInPolyTime (fun sizes => rooted sizes flag) S C := by
  let root := flagIndex_poly.comp ((id' (encIn := U)).prod (const (encOut := U) 0))
  let row := cons' (root.prod (const (encOut := B) true)) (const [])
  exact (map row).comp indices_poly

private theorem stopped_poly : ComputableInPolyTime (fun sizes => stopped sizes flag) S C := by
  let named := flagIndex_poly.comp ((snd S U).prod width_poly)
  let endRow := cons' (named.prod (const (encOut := B) false)) (const [])
  exact (mapWithInput (f := fun sizes i => [(flag i (Width sizes i),false)])
    indices_poly endRow).of_enc_eq (fun _ => rfl)

private theorem edges_poly : ComputableInPolyTime (fun sizes => edges sizes flag ticket) S Es := by
  let row := fst P U
  let i := row.snd'
  let j := snd P U
  let pos := i.prod j
  let after := binary_add' (unary_to_binary.comp j) (const 1)
  let next := flag_poly.comp ((unary_to_binary.comp i).prod after)
  have one := (flagIndex_poly.comp pos).prod ((ticketName_poly.comp pos).prod next)
  have path := mapWithInput (f := fun (p : Lengths × Nat) j =>
    (flag p.2 j,ticket p.2 j,flag p.2 (j+1))) (range_poly.comp width_poly) one
  exact (flatMapWithInput (f := fun sizes i => (List.range (Width sizes i)).map
      (fun j => (flag i j,ticket i j,flag i (j+1)))) indices_poly path).of_enc_eq (fun _ => rfl)

private theorem sourceClause_poly : ComputableInPolyTime sourceClause E R := by
  let first := (fst N (encPair N N)).prod (const (encOut := B) false)
  let mid := ((snd N (encPair N N)).fst').prod (const (encOut := B) true)
  let last := ((snd N (encPair N N)).snd').prod (const (encOut := B) true)
  exact cons' first (cons' mid (cons' last (const [])))

private theorem denial_poly : ComputableInPolyTime denial VE R := by
  let first := (ticketName_poly.comp (fst encVertex encVertex)).prod (const (encOut := B) false)
  let last := (ticketName_poly.comp (snd encVertex encVertex)).prod (const (encOut := B) false)
  exact cons' first (cons' last (const []))

theorem compact_poly : ComputableInPolyTime compact C C := by
  let lengthsMachine := map (length_list L)
  let roots := rooted_poly.comp lengthsMachine
  let stops := stopped_poly.comp lengthsMachine
  let steps := ((map sourceClause_poly).comp edges_poly).comp lengthsMachine
  let conflicts := (map denial_poly).comp ConflictTransversal.encode_poly.snd'
  exact (listAppend' (listAppend' (listAppend' roots stops) steps) conflicts).of_enc_eq (fun _ => rfl)

def source (f : CNF Nat) : CNF Nat := spread (checkedSource (toThreeSATThree f))

def reduce (f : CNF Nat) : CNF Nat := compact (source f)

theorem source_width (f : CNF Nat) (r : Clause Nat) (used : r ∈ source f) :
    r.length ≤ 3 := spread_width _ r used

theorem source_occurrences (f : CNF Nat) (x : Nat) :
    (source f).vars.count x ≤ 3 := by
  let g := checkedSource (toThreeSATThree f)
  have limits := checkedSource_limits (toThreeSATThree f)
  exact spread_occurrences g (fun r used => (limits.1 r used).2) limits.2 x

theorem source_nonempty (f : CNF Nat) (r : Clause Nat) (used : r ∈ source f) : 0 < r.length := by
  obtain ⟨p,_,one⟩ := List.mem_flatMap.mp used
  change r ∈ ConflictTransversal.ClassRelaxation.SeparateRows.split p at one
  simp only [ConflictTransversal.ClassRelaxation.SeparateRows.split,List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl | rfl | rfl <;> simp

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ ThreeSAT := by
  let g := checkedSource (toThreeSATThree f)
  have bound : ∀ r ∈ g, r.length ≤ 3 := fun r used => ((checkedSource_limits _).1 r used).2
  exact (compact_sat _).trans ((spread_exact g bound).trans
    ((checkedSource_exact _).symm.trans (mem_ThreeSATThree_toThreeSATThree_iff _)))

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  compact_poly.comp (spread_poly.comp (checkedSource_poly.comp computableInPolyTime_toThreeSATThree))

#print axioms compact_poly
#print axioms reduce_sat
#print axioms reduce_poly

end CanonicalResidual.ChainMatching.Resource.PrivateTickets
