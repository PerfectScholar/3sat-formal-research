import ResidualColourSignedPairProjection
import ResidualPhaseAffineProjectionNative
import ResidualColourApexLiftNative
import ResidualColourTileKeysNative

namespace CanonicalResidual.ColourApexFold.SignedPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin

abbrev PaletteTable := List (Nat × Nat)
abbrev OrientTable := List (Nat × Bool)
abbrev Summary := Nat × AffineRows.Equations
abbrev Tables := PaletteTable × OrientTable

def tableColour (t : PaletteTable) (v : Nat) : Fin 3 :=
  ⟨TileKeys.lookup 0 t v % 3,Nat.mod_lt _ (by decide)⟩

def tableSide (t : OrientTable) (v : Nat) : Bool := TileKeys.lookup false t v

def preparation (q : Cover × List Nat) : Summary :=
  (stride q.1,projection q.1 q.2)

def respond (q : Summary × Tables) : Bool :=
  AffineRows.test q.1.2 (valuation q.1.1 (tableColour q.2.1) (tableSide q.2.2))

theorem responds_exact (p : Cover) (ports : List Nat) (m : PaletteTable) (b : OrientTable) :
    respond (preparation (p,ports),m,b) = true ↔
      ∃ o,Fits p (tableColour m) o ∧ ∀ v ∈ ports,o v = tableSide b v :=
  (AffineRows.test_exact ..).trans (projection_exact ..)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
abbrev encLink := encPair N (encPair N B)
abbrev encCover := encPair V (encList encLink)
abbrev encSummary := encPair N XORSAT.encoding
abbrev encPalettes := encList E
abbrev encOrientations := encList (encPair N B)
abbrev encTables := encPair encPalettes encOrientations

private abbrev P := encCover
private abbrev L := encLink
private abbrev S := encSummary
private abbrev G := XORSAT.encoding
private abbrev X := encAffineEquation N
private abbrev Q := encPair P V

set_option maxHeartbeats 1000000

theorem vertex_poly : ComputableInPolyTime (fun p : Nat × Bool => vertex p.1 p.2) (encPair N B) N := by
  let x := binary_mul' (const (encOut := N) 2) (fst N B)
  let y := (snd N B).ite (const (encOut := N) 1) (const (encOut := N) 0)
  exact (binary_add' x y).of_enc_eq (fun p => by cases p.2 <;> rfl)

theorem openLinks_poly : ComputableInPolyTime openLinks P (encList L) := by
  let p := fst P L
  let e := snd P L
  exact filterWithInput (test := fun (p : Cover) (e : Link) => p.1.contains e.1 && p.1.contains e.2.1)
    (snd V (encList L)) (bool_and' (contains p.fst' e.fst') (contains p.fst' e.snd'.fst'))

theorem build_poly : ComputableInPolyTime build P H := by
  let x0 := vertex_poly.comp ((snd P N).prod (const (encOut := B) false))
  let x1 := vertex_poly.comp ((snd P N).prod (const (encOut := B) true))
  let ns := fst V (encList L)
  let names := flatMapWithInput (f := fun (_ : Cover) v => sites v) ns
    (cons' x0 (cons' x1 (const (encOut := V) [])))
  let rungs := mapWithInput (f := fun (_ : Cover) v => rung v) ns (x0.prod x1)
  let e := snd P L
  let atA := e.fst'
  let atB := e.snd'.fst'
  let twist := e.snd'.snd'
  let a0 := vertex_poly.comp (atA.prod (const (encOut := B) false))
  let a1 := vertex_poly.comp (atA.prod (const (encOut := B) true))
  let b0 := vertex_poly.comp (atB.prod twist)
  let b1 := vertex_poly.comp (atB.prod (bool_not.comp twist))
  let links := flatMapWithInput (f := fun (_ : Cover) edge => strands edge) openLinks_poly
    (cons' (a0.prod b0) (cons' (a1.prod b1) (const (encOut := encList E) [])))
  exact names.prod (listAppend' rungs links)

private theorem stride_poly : ComputableInPolyTime stride P N :=
  ApexLift.bound_poly.comp ((fst V (encList L)).prod (const (encOut := encList E) []))

private theorem direction_poly : ComputableInPolyTime direction N N :=
  binary_mul' (const (encOut := N) 2) (id' (encIn := N))

private theorem query_poly :
    ComputableInPolyTime (fun p : Nat × Nat × Nat => query p.1 p.2.1 p.2.2)
      (encPair N E) N := by
  let w := fst N E
  let a := (snd N E).fst'
  let b := (snd N E).snd'
  let index := binary_add' (binary_mul' (binary_min' a b) w) (binary_max' a b)
  exact binary_add' (direction_poly.comp index) (const (encOut := N) 1)

private theorem equation_poly : ComputableInPolyTime (fun p : Nat × Link => equation p.1 p.2)
    (encPair N L) X := by
  let w := fst N L
  let e := snd N L
  let a := e.fst'
  let b := e.snd'.fst'
  let flag := query_poly.comp (w.prod (a.prod b))
  exact encAffineEquation_mk_polyTime N
    (cons' (direction_poly.comp a) (cons' (direction_poly.comp b) (cons' flag (const (encOut := V) []))))
    e.snd'.snd'

attribute [local irreducible] openLinks equation stride in
private theorem equations_poly : ComputableInPolyTime equations P G := by
  let p := fst P L
  let row := snd P L
  exact mapWithInput (f := fun (p : Cover) e => equation (stride p) e) openLinks_poly
    (equation_poly.comp ((stride_poly.comp p).prod row))

attribute [local irreducible] direction in
private theorem hidden_poly : ComputableInPolyTime (fun q : Cover × List Nat => hidden q.1 q.2) Q V := by
  let list := (fst P V).fst'
  let q := fst Q N
  let v := snd Q N
  let forgotten := filterWithInput (test := fun (p : Cover × List Nat) v => !p.2.contains v)
    list (bool_not.comp (contains q.snd' v))
  exact mapWithInput (f := fun (_ : Cover × List Nat) v => direction v) forgotten (direction_poly.comp v)

attribute [local irreducible] hidden equations in
theorem projection_poly : ComputableInPolyTime (fun q : Cover × List Nat => projection q.1 q.2) Q G :=
  AffineRows.project_poly.comp ((equations_poly.comp (fst P V)).prod hidden_poly)

attribute [local irreducible] projection stride in
theorem preparation_poly : ComputableInPolyTime preparation Q S :=
  (stride_poly.comp (fst P V)).prod projection_poly

private abbrev Data := Nat × Tables
private abbrev D := encPair N encTables
private abbrev W := encList B

private theorem valuation_poly : ComputableInPolyTime
    (fun q : Data × Nat => valuation q.1.1 (tableColour q.1.2.1) (tableSide q.1.2.2) q.2) (encPair D N) B := by
  let p := fst D N
  let x := snd D N
  let half := binary_div' x (const (encOut := N) 2)
  let left := binary_div' half p.fst'
  let right := binary_mod' half p.fst'
  let color := TileKeys.lookup_poly N 0
  let a := binary_mod' (color.comp (p.snd'.fst'.prod left)) (const (encOut := N) 3)
  let b := binary_mod' (color.comp (p.snd'.fst'.prod right)) (const (encOut := N) 3)
  let parity := beq (binary_mod' x (const (encOut := N) 2)) (const (encOut := N) 0)
  let kept := (TileKeys.lookup_poly B false).comp (p.snd'.snd'.prod half)
  exact (parity.ite kept (beq a b)).of_enc_eq (fun q => by
    apply congrArg B
    change valuation q.1.1 (tableColour q.1.2.1) (tableSide q.1.2.2) q.2 =
      (if q.2%2 == 0 then TileKeys.lookup false q.1.2.2 (q.2/2)
       else (TileKeys.lookup 0 q.1.2.1 (q.2/2/q.1.1) % 3 ==
         TileKeys.lookup 0 q.1.2.1 (q.2/2%q.1.1) % 3))
    by_cases even : (q.2 % 2 == 0) = true
    · simp only [valuation,ite_eq_left even,tableSide]
    · simp only [valuation,ite_eq_right even]
      exact Bool.eq_iff_iff.mpr (by simp only [tableColour,beq_iff_eq,Fin.mk.injEq,decide_eq_true_eq]))

private theorem sums_poly : ComputableInPolyTime (fun xs : List Bool => xs.sum) W B := by
  have folded : ComputableInPolyTime (fun xs : List Bool => xs.foldr Bool.xor false) W B := by
    simp only [List.foldr_eq_foldl]
    apply foldl_of_bounded_growth (encA := B) (encL := W) (encB := B)
      (id' (encIn := W)) (const false) bool_xor (growth := 0)
    intro a b
    cases a <;> cases b <;> decide
  exact folded.of_enc_eq (fun xs => by
    apply congrArg B
    induction xs with
    | nil => rfl
    | cons a as ih => rw [List.foldr_cons,List.sum_cons,ih]; rfl)

private def testRow (p : Data × AffineEquation Nat) : Bool :=
  decide (p.2.Holds (valuation p.1.1 (tableColour p.1.2.1) (tableSide p.1.2.2)))

attribute [local irreducible] valuation in
private theorem row_test_poly : ComputableInPolyTime testRow (encPair D X) B := by
  let row := snd D X
  let ns := encAffineEquation_vars_polyTime N row
  let r := fst (encPair D X) N
  let n := snd (encPair D X) N
  let values := mapWithInput (f := fun (p : Data × AffineEquation Nat) v =>
    valuation p.1.1 (tableColour p.1.2.1) (tableSide p.1.2.2) v) ns
    (valuation_poly.comp (r.fst'.prod n))
  let test := beq (sums_poly.comp values) (encAffineEquation_rhs_polyTime N row)
  exact test.of_enc_eq (fun p => by
    apply congrArg B
    change testRow p = ((p.2.vars.map (valuation p.1.1 (tableColour p.1.2.1) (tableSide p.1.2.2))).sum == p.2.rhs)
    apply Bool.eq_iff_iff.mpr
    simp only [testRow,AffineEquation.Holds,beq_iff_eq]
    exact ⟨of_decide_eq_true,decide_eq_true⟩)

attribute [local irreducible] valuation testRow in
theorem respond_poly : ComputableInPolyTime respond (encPair S encTables) B := by
  let d := fst (encPair D G) X
  let all := allWithInput (encIn := encPair D G) (encA := X)
    (test := fun (p : Data × AffineRows.Equations) row => testRow (p.1,row))
    (snd D G) (row_test_poly.comp (d.fst'.prod (snd (encPair D G) X)))
  let t := snd S encTables
  let header := fst S encTables
  exact (all.comp ((header.fst'.prod t).prod header.snd')).of_enc_eq (fun _ => by unfold respond AffineRows.test testRow; rfl)

theorem sum_bool_poly : ComputableInPolyTime (fun xs : List Bool => xs.sum) (encList encBool) encBool :=
  sums_poly

theorem stride_polytime : ComputableInPolyTime stride encCover encNat := stride_poly

theorem query_polytime :
    ComputableInPolyTime (fun p : Nat × Nat × Nat => query p.1 p.2.1 p.2.2)
      (encPair encNat TileKeys.encPorts) encNat :=
  query_poly

end CanonicalResidual.ColourApexFold.SignedPairs
