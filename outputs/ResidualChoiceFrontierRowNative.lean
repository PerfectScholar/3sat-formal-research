import ResidualChoiceFrontierRowFactors
import ResidualChoiceFrontierSemanticNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection

open Turing.MultiTapeTM ComputableInPolyTime
open SemanticScope (overwrite)

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev Z := encPair N W
private abbrev Q := encPair T N
private abbrev P := encPair T encNat
private abbrev E := encPair P W
private abbrev A := encPair E V
private abbrev C := encList N
private abbrev J := encPair (encPair T C) encNat

private theorem draw_poly :
    ComputableInPolyTime (fun p : (List Nat × Word) × List Nat => draw p.1.1 p.1.2 p.2)
      (encPair Z N) W :=
  mapWithInput (f := fun (p : (List Nat × Word) × List Nat) v => read p.1.1 p.1.2 v)
    (snd Z N) (read_poly.comp ((fst (encPair Z N) encNat).fst'.prod (snd (encPair Z N) encNat)))

theorem rows_poly : ComputableInPolyTime rows T (encList W) := by
  let t := fst T W
  let w := snd T W
  have readoff := draw_poly.comp ((t.fst'.prod w).prod t.fst')
  have valid := filterWithInput (test := fun (t : Table) w => draw t.1 w t.1 == w)
    (snd N (encList W)) (beq readoff w)
  exact (AutarkyProfile.dedup_poly W).comp valid

theorem project_poly : ComputableInPolyTime (fun p : Table × List Nat => project p.1 p.2) Q T := by
  let q := fst Q W
  let w := snd Q W
  have projected := mapWithInput (f := fun (p : Table × List Nat) w => draw p.1.1 w p.2)
    (rows_poly.comp (fst T N)) (draw_poly.comp ((q.fst'.fst'.prod w).prod q.snd'))
  exact (snd T N).prod ((AutarkyProfile.dedup_poly W).comp projected)

private theorem changed_eval_poly :
    ComputableInPolyTime (fun p : ((Table × Nat) × Word) × Value =>
      eval p.1.1.1 (overwrite (read p.1.1.1.1 p.1.2) p.1.1.2 p.2)) A encBool := by
  let arg := fst A encNat
  let v := snd A encNat
  let t := (fst E V).fst'.fst'
  let job := arg.fst'
  have lookup := read_poly.comp (((job.fst'.fst'.fst').prod job.snd').prod v)
  have patched := (beq v job.fst'.snd').ite arg.snd' lookup
  have word := mapWithInput (f := fun (p : ((Table × Nat) × Word) × Value) v =>
    overwrite (read p.1.1.1.1 p.1.2) p.1.1.2 p.2 v) t.fst' patched
  exact contains t.snd' word

theorem essential_poly : ComputableInPolyTime (fun p : Table × Nat => essential p.1 p.2) P encBool := by
  have changed := anyWithInput (test := fun (p : (Table × Nat) × Word) x =>
    !eval p.1.1 (overwrite (read p.1.1.1 p.2) p.1.2 x)) (const palette) (bool_not.comp changed_eval_poly)
  exact anyWithInput (test := fun (p : Table × Nat) w => palette.any fun x =>
    !eval p.1 (overwrite (read p.1.1 w) p.2 x)) (rows_poly.comp (fst T encNat)) changed

theorem support_poly : ComputableInPolyTime support T N :=
  filterWithInput (test := fun t v => essential t v) (fst N (encList W)) essential_poly

theorem compact_poly : ComputableInPolyTime compact T T :=
  project_poly.comp (id'.prod ((AutarkyProfile.dedup_poly encNat).comp support_poly))

private theorem columns_poly : ComputableInPolyTime columns T N :=
  (AutarkyProfile.dedup_poly encNat).comp (fst N (encList W))

private theorem left_poly : ComputableInPolyTime (fun p : Table × List Nat => left p.1 p.2) Q N :=
  filterWithInput (test := fun (p : Table × List Nat) v => p.2.contains v)
    (columns_poly.comp (fst T N)) (contains (fst Q encNat).snd' (snd Q encNat))

private theorem right_poly : ComputableInPolyTime (fun p : Table × List Nat => right p.1 p.2) Q N :=
  filterWithInput (test := fun (p : Table × List Nat) v => !p.2.contains v)
    (columns_poly.comp (fst T N)) (bool_not.comp (contains (fst Q encNat).snd' (snd Q encNat)))

theorem productCheck_poly : ComputableInPolyTime (fun p : Table × List Nat => productCheck p.1 p.2) Q encBool := by
  let table := fst T N
  let amount := length_list W
  let lhs := amount.comp (rows_poly.comp table)
  let l := amount.comp (project_poly.comp (table.prod left_poly)).snd'
  let r := amount.comp (project_poly.comp (table.prod right_poly)).snd'
  exact beq lhs (unary_mul' l r)

theorem tests_poly (cap : Nat) : ComputableInPolyTime (tests cap) T C :=
  filterWithInput (test := fun (t : Table) s => productCheck t s)
    ((ConsequenceClosure.shortWords_poly encNat cap).comp columns_poly) productCheck_poly

theorem blockFrom_poly :
    ComputableInPolyTime (fun p : (Table × List (List Nat)) × Nat => blockFrom p.1.1 p.1.2 p.2) J N := by
  let input := encPair J encNat
  let p := fst J encNat
  let all := fst input N
  let s := snd input N
  have label := beq (contains s all.snd') (contains s all.fst'.snd')
  have labels := allWithInput (test := fun (p : ((Table × List (List Nat)) × Nat) × Nat) s =>
    s.contains p.2 == s.contains p.1.2) p.fst'.snd' label
  exact filterWithInput (test := fun (p : (Table × List (List Nat)) × Nat) w =>
    p.1.2.all (fun s => s.contains w == s.contains p.2))
    (columns_poly.comp (fst (encPair T C) encNat).fst') labels

theorem blocks_poly (cap : Nat) : ComputableInPolyTime (blocks cap) T C := by
  let t := fst T encNat
  have prepare := (t.prod ((tests_poly cap).comp t)).prod (snd T encNat)
  have blocks := mapWithInput (f := fun t v => blockFrom t (tests cap t) v)
    columns_poly (blockFrom_poly.comp prepare)
  exact (AutarkyProfile.dedup_poly N).comp blocks

theorem factorize_poly (cap : Nat) : ComputableInPolyTime (factorize cap) T F := by
  have empty := project_poly.comp (id'.prod (const ([] : List Nat)))
  have sections := mapWithInput (f := project) (blocks_poly cap) project_poly
  exact cons' empty sections

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.RowProjection
