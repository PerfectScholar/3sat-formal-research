import ResidualColourPaletteFlags

namespace CanonicalResidual.ColourApexFold.SignedPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev Es := encList E
private abbrev H := TileKeys.encNetwork
private abbrev C := encCover
private abbrev L := encLink

set_option maxHeartbeats 950000

namespace PaletteQuotient

private theorem edge_parts_poly (sign : Bool) :
    ComputableInPolyTime (fun p : Cover => ((openLinks p).filter fun e => e.2.2 == sign).map pair)
      C Es := by
  let e := snd C L
  let yes := beq e.snd'.snd' (const (encOut := B) sign)
  let kept := filterWithInput (test := fun (_ : Cover) (e : Link) => e.2.2 == sign) openLinks_poly yes
  exact mapWithInput (f := fun (_ : Cover) e => pair e) kept (e.fst'.prod e.snd'.fst')

private theorem equal_poly : ComputableInPolyTime equalEdges C Es :=
  (edge_parts_poly true).of_enc_eq (fun q => by simp only [equalEdges,beq_true])

private theorem unequal_poly : ComputableInPolyTime unequalEdges C Es :=
  (edge_parts_poly false).of_enc_eq (fun q => by simp only [unequalEdges,beq_false])

theorem root_poly : ComputableInPolyTime (fun p : List Nat × List Edge × Nat => root p.1 p.2.1 p.2.2)
    (encPair V (encPair Es N)) N := by
  let q := encPair V (encPair Es N)
  let p := fst q N
  let name := snd q N
  let linked := Merge.connected_poly.comp (p.snd'.fst'.prod (p.snd'.snd'.prod name))
  let found := findWithInput (test := fun (s : List Nat × List Edge × Nat) x => Merge.connected s.2.1 s.2.2 x)
    (fst V (encPair Es N)) linked
  exact optionGetDWithInput found (snd V (encPair Es N)).snd'

attribute [local irreducible] root equalEdges in
theorem roots_poly : ComputableInPolyTime roots C Es := by
  let ctx := encPair V Es
  let p := fst ctx N
  let v := snd ctx N
  let atRoot := root_poly.comp (p.fst'.prod (p.snd'.prod v))
  let all := mapWithInput (f := fun (p : List Nat × List Edge) v => (v,root p.1 p.2 v)) (fst V Es)
    (v.prod atRoot)
  exact all.comp ((fst V (encList L)).prod equal_poly)

private theorem relabel_poly : ComputableInPolyTime
    (fun p : List Edge × List Edge => p.2.map fun e => (classOf p.1 e.1,classOf p.1 e.2))
    (encPair Es Es) Es := by
  let table := fst (encPair Es Es) E
  let e := snd (encPair Es Es) E
  let find := TileKeys.lookup_poly N 0
  have a : ComputableInPolyTime (fun q : (List Edge × List Edge) × Edge => classOf q.1.1 q.2.1)
      (encPair (encPair Es Es) E) N := find.comp (table.fst'.prod e.fst')
  have b : ComputableInPolyTime (fun q : (List Edge × List Edge) × Edge => classOf q.1.1 q.2.2)
      (encPair (encPair Es Es) E) N := find.comp (table.fst'.prod e.snd')
  exact mapWithInput (f := fun (p : List Edge × List Edge) e => (classOf p.1 e.1,classOf p.1 e.2))
    (snd Es Es) (a.prod b)

attribute [local irreducible] roots unequalEdges classOf in
theorem graph_poly : ComputableInPolyTime graph C H := by
  let mapped := mapWithInput (f := fun (_ : List Edge × List Edge) e => e.2)
    (fst Es Es) (snd (encPair Es Es) E).snd'
  let vertices := (AutarkyProfile.dedup_poly N).comp mapped
  exact (vertices.prod relabel_poly).comp (roots_poly.prod unequal_poly)

end PaletteQuotient

namespace PaletteFlags

private abbrev T := encOrientations
private abbrev Q := encPair C T
private abbrev G := XORSAT.encoding
private abbrev X := encAffineEquation N
private abbrev A := encPair N T
private abbrev O := encOption H

private theorem label_poly : ComputableInPolyTime (fun q : (Nat × Flags) × Link => label q.1.1 q.1.2 q.2)
    (encPair A L) L := by
  let p := fst A L
  let e := snd A L
  let a := e.fst'
  let b := e.snd'.fst'
  let atQuery := query_polytime.comp (p.fst'.prod (a.prod b))
  let asked := (TileKeys.lookup_poly B false).comp (p.snd'.prod atQuery)
  exact a.prod (b.prod asked)

attribute [local irreducible] label stride openLinks in
theorem relabelled_poly : ComputableInPolyTime relabelled Q C := by
  let q := fst C T
  let openGraph := openLinks_poly.comp q
  let plan := (stride_polytime.comp q).prod (snd C T)
  let tagged := mapWithInput (f := fun (p : (Nat × Flags) × List Link) e => label p.1.1 p.1.2 e)
    (snd A (encList L)) (label_poly.comp ((fst (encPair A (encList L)) L).fst'.prod
      (snd (encPair A (encList L)) L)))
  exact q.fst'.prod (tagged.comp (plan.prod openGraph))

private def rawRow (q : Flags × AffineEquation Nat) : Bool := decide (q.2.Holds (answer q.1))

private theorem rawRow_poly : ComputableInPolyTime rawRow (encPair T X) B := by
  let r := snd T X
  let ord := fst (encPair T X) N
  let n := snd (encPair T X) N
  let values := mapWithInput (f := fun (q : Flags × AffineEquation Nat) v => answer q.1 v)
    (encAffineEquation_vars_polyTime N r) ((TileKeys.lookup_poly B false).comp (ord.fst'.prod n))
  let b := beq (sum_bool_poly.comp values) (encAffineEquation_rhs_polyTime N r)
  exact b.of_enc_eq (fun p => by
    apply congrArg B
    change rawRow p = ((p.2.vars.map (answer p.1)).sum == p.2.rhs)
    apply Bool.eq_iff_iff.mpr
    simp only [rawRow,AffineEquation.Holds,beq_iff_eq]
    exact ⟨of_decide_eq_true,decide_eq_true⟩)

attribute [local irreducible] rawRow projection in
theorem affineCheck_poly : ComputableInPolyTime affineCheck Q B := by
  let look := fst (encPair T G) X
  let rows := allWithInput (encIn := encPair T G) (encA := X)
    (test := fun (q : Flags × AffineRows.Equations) e => rawRow (q.1,e)) (snd T G)
    (rawRow_poly.comp (look.fst'.prod (snd (encPair T G) X)))
  let projected := projection_poly.comp ((fst C T).prod (const (encOut := V) []))
  exact (rows.comp ((snd C T).prod projected)).of_enc_eq (fun _ => by unfold affineCheck AffineRows.test rawRow; rfl)

private theorem hasLoop_poly : ComputableInPolyTime hasLoop H B := by
  let e := snd H E
  exact anyWithInput (test := fun (_ : Graph) (e : Edge) => e.1 == e.2) (snd V Es) (beq e.fst' e.snd')

attribute [local irreducible] affineCheck relabelled PaletteQuotient.graph hasLoop in
theorem reduce_poly : ComputableInPolyTime reduce Q O := by
  let g := PaletteQuotient.graph_poly.comp relabelled_poly
  let packaged := hasLoop_poly.ite (const (encOut := O) none) (optionSome H)
  exact affineCheck_poly.ite (packaged.comp g) (const (encOut := O) none)

end PaletteFlags

end CanonicalResidual.ColourApexFold.SignedPairs
