import ResidualColourNeighbourhoodBoundaryNAERetainedPlan
import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceNative

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

abbrev encQuery := encPair encCNF (encPair (encList encNat) (encList encNat))

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev O := encOption B
private abbrev VR := encPair V R
private abbrev Controls := encPair V V
private abbrev RowInput := encPair Controls R
private abbrev MaskInput := encPair C V

theorem interior_poly :
    ComputableInPolyTime (fun p : List Nat × Row => interior p.1 p.2) VR R :=
  filterWithInput (test := fun (p : List Nat × Row) (l : Lit) => p.1.contains l.1)
    (snd V R) (contains (fst VR L).fst' (snd VR L).fst')

theorem exterior_poly :
    ComputableInPolyTime (fun p : List Nat × Row => exterior p.1 p.2) VR R :=
  filterWithInput (test := fun (p : List Nat × Row) (l : Lit) => !p.1.contains l.1)
    (snd V R) (bool_not.comp (contains (fst VR L).fst' (snd VR L).fst'))

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem emit_row_poly :
    ComputableInPolyTime (fun p : (List Nat × List Nat) × Row => emitRow p.1.1 p.1.2.contains p.2)
      RowInput C := by
  let input := (fst Controls R).fst'.prod (snd Controls R)
  let inside := interior_poly.comp input
  let outside := exterior_poly.comp input
  let bit := contains (fst RowInput N).fst'.snd' (snd RowInput N)
  let pos := Clause.computableInPolyTime_eval
    (σ := fun (p : (List Nat × List Nat) × Row) x => p.1.2.contains x) outside bit
  let neg := Clause.computableInPolyTime_eval
    (σ := fun (p : (List Nat × List Nat) × Row) x => !p.1.2.contains x) outside (bool_not.comp bit)
  let first := pos.ite (const []) (cons' inside (const []))
  let next := neg.ite (const []) (cons' ((map opposite_poly).comp inside) (const []))
  exact listAppend' first next

theorem emit_poly :
    ComputableInPolyTime (fun p : Formula × (List Nat × List Nat) => emit p.1 p.2.1 p.2.2.contains)
      encQuery C := by
  let ctx := fst encQuery R
  let row := snd encQuery R
  exact flatMapWithInput
    (f := fun (p : Formula × (List Nat × List Nat)) r => emitRow p.2.1 p.2.2.contains r)
    (fst C Controls) (emit_row_poly.comp (ctx.snd'.prod row))

private theorem width_poly : ComputableInPolyTime widthTwo C B :=
  allWithInput (test := fun (_ : Formula) (r : Row) => decide (r.length ≤ 2))
    (id' (encIn := C)) ((binary_le' (length_list_binary L) (const 2)).comp (snd C R))

theorem query_poly :
    ComputableInPolyTime (fun p : Formula × (List Nat × List Nat) => query p.1 p.2.1 p.2.2)
      encQuery O :=
  (width_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)).comp emit_poly

theorem fits_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => fits p.1 p.2) MaskInput B := by
  let ctx := fst MaskInput R
  let row := snd MaskInput R
  let strip := interior_poly.comp (ctx.snd'.prod row)
  let size := (length_list_binary L).comp strip
  exact allWithInput (test := fun (p : Formula × List Nat) r => decide ((interior p.2 r).length ≤ 2))
    (fst C V) (binary_le' size (const 2))

private theorem consider_poly :
    ComputableInPolyTime (fun p : (Formula × List Nat) × Nat => consider p.1.1 p.1.2 p.2)
      (encPair MaskInput N) V := by
  let ctx := fst MaskInput N
  let pivot := snd MaskInput N
  let insert := listAppend' ctx.snd' (cons' pivot (const []))
  let guard := fits_poly.comp (ctx.fst'.prod insert)
  exact guard.ite insert ctx.snd'

theorem plan_poly : ComputableInPolyTime plan C V := by
  let names := CNF.computableInPolyTime_distinctVars N
  exact foldlWith_of_bounded_growth (step := consider) (id' (encIn := C))
    names (const []) consider_poly names.polyBounded_length (fun f h v used => by
      have small : (V [v]).length ≤ (V f.distinctVars).length :=
        length_encList_sublist N (List.singleton_sublist.mpr used)
      unfold consider
      split
      · change (encList N (h ++ [v])).length ≤ _
        rw [encList_append,List.length_append]
        exact Nat.add_le_add_left small _
      · exact Nat.le_add_right ..)

theorem outside_names_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => outsideNames p.1 p.2) MaskInput V := by
  let ctx := fst MaskInput N
  let x := snd MaskInput N
  exact filterWithInput (test := fun (p : Formula × List Nat) x => !p.2.contains x)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C V))
    (bool_not.comp (contains ctx.snd' x))

theorem planned_query_poly :
    ComputableInPolyTime (fun p : Formula × List Nat => query p.1 (plan p.1) p.2)
      MaskInput O :=
  query_poly.comp ((fst C V).prod ((plan_poly.comp (fst C V)).prod (snd C V)))

theorem plan_mask_bits (f : Formula) : (V (plan f)).length ≤ (V f.distinctVars).length :=
  length_encList_sublist N (plan_sublist f)

private theorem flipped_size (r : Row) : (R (r.map opposite)).length ≤ (R r).length := by
  apply length_encList_map_le L L
  intro l _
  simp [opposite,encBool_apply]

private theorem cnf_bits_append (f g : Formula) :
    (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList R (f ++ g)).length = (encList R f).length + (encList R g).length
  rw [encList_append,List.length_append]

private theorem emit_row_bits (h : List Nat) (a : Nat → Bool) (r : Row) :
    (C (emitRow h a r)).length ≤ 2 * (C [r]).length := by
  have base : (R (interior h r)).length ≤ (R r).length :=
    length_encList_sublist L List.filter_sublist
  have flipped : (R ((interior h r).map opposite)).length ≤ (R r).length :=
    (flipped_size _).trans base
  rw [emitRow,cnf_bits_append]
  change (encList R (if _ then [] else [_])).length +
    (encList R (if _ then [] else [_])).length ≤ 2 * (encList R [r]).length
  split <;> split <;>
    simp only [encList_cons,encList_nil,List.length_append,List.length_nil,length_frame] <;>
    omega

theorem emit_bits (f : Formula) (h : List Nat) (a : Nat → Bool) :
    (C (emit f h a)).length ≤ 2 * (C f).length := by
  induction f with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have one := emit_row_bits h a r
    change (C (emitRow h a r ++ emit rs h a)).length ≤ 2 * (C ([r] ++ rs)).length
    rw [cnf_bits_append,cnf_bits_append]
    omega

#print axioms query_poly
#print axioms plan_poly
#print axioms planned_query_poly
#print axioms plan_mask_bits
#print axioms emit_bits

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

