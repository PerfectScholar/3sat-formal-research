import ResidualSignedTwoSlackProjection
import ResidualSignedSingleSlackNative

namespace CanonicalResidual.SignedKernelAutarky.TwoSlack

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev E := encRat
private abbrev W := encList E
private abbrev Ws := encList W
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C Ns
private abbrev M := RatTable.enc
private abbrev H := encPair E W
private abbrev Hs := encList H
private abbrev K := encPair B W
private abbrev HI := encPair H U
private abbrev Ix := encPair N U
private abbrev Ixs := encList Ix
private abbrev O := encOption B

private theorem pivot_poly : ComputableInPolyTime pivot W E := by
  have find := findWithInput (encIn := W) (test := fun (_ : List ℚ) (q : ℚ) => q != 0) id'
    (bool_not.comp (beq (snd W E) (const (0 : ℚ))))
  exact optionGetDWithInput find (const 0)

private theorem profile_poly : ComputableInPolyTime profile W H := by
  let I := encPair W E
  have normal := mapWithInput (f := fun (p : List ℚ × ℚ) (q : ℚ) => q / p.2)
    (fst W E) (rat_div' (snd I E) (fst I E).snd')
  exact (pivot_poly.prod (normal.comp (id'.prod pivot_poly)))

private theorem profiles_poly : ComputableInPolyTime profiles P Hs := by
  let F := encPair Ws U
  let p := fst F W
  have samples := mapWithInput (f := fun (q : List (List ℚ) × Nat) (w : List ℚ) => w.getD q.2 0)
    (fst Ws U) (listGetDWithInput (snd F W) p.snd' 0)
  let I := encPair Ws (encList U)
  have normalized : ComputableInPolyTime (fun p : (List (List ℚ) × List Nat) × Nat =>
      profile (p.1.1.map (fun w => w.getD p.2 0))) (encPair I U) H :=
    profile_poly.comp (samples.comp ((fst I U).fst'.prod (snd I U)))
  have collect := mapWithInput (f := fun (z : List (List ℚ) × List Nat) (i : Nat) =>
      profile (z.1.map fun w => w.getD i 0)) (snd Ws (encList U))
    normalized
  exact collect.comp (SingleSlack.leftBasis_poly.prod (range.comp ((length_list R).comp (fst C Ns))))

private theorem key_poly : ComputableInPolyTime key H K :=
  (rat_lt' (const 0) (fst E W)).prod (snd E W)

private theorem oppositeKey_poly : ComputableInPolyTime oppositeKey H K :=
  (bool_not.comp (key_poly.fst')).prod (snd E W)

private theorem compat_poly : ComputableInPolyTime (fun q : Profile × Profile => compat q.1 q.2)
    (encPair H H) B := by
  let a := fst H H
  let b := snd H H
  exact bool_and'
    (bool_and' (bool_not.comp (beq a.fst' (const 0))) (bool_not.comp (beq b.fst' (const 0))))
    (beq (key_poly.comp b) (oppositeKey_poly.comp a))

private theorem partner_poly : ComputableInPolyTime (fun p : List Profile × Nat => partner p.1 p.2)
    (encPair Hs U) (encOption HI) := by
  let I := encPair Hs U
  let p := fst I HI
  let candidate := (snd I HI).fst'
  have a : ComputableInPolyTime (fun q : (List Profile × Nat) × (Profile × Nat) =>
      q.1.1.getD q.1.2 (0,[])) (encPair I HI) H :=
    listGetDWithInput p.fst' p.snd' (0,[])
  have payload : ComputableInPolyTime (fun q : (List Profile × Nat) × (Profile × Nat) =>
      (q.1.1.getD q.1.2 (0,[]),q.2.1)) (encPair I HI) (encPair H H) :=
    a.prod candidate
  have combined := compat_poly.comp payload
  have test : ComputableInPolyTime (fun q : (List Profile × Nat) × (Profile × Nat) =>
      compat (q.1.1.getD q.1.2 (0,[])) q.2.1) (encPair I HI) B := by
    simpa only [Function.comp_def,Prod.fst,Prod.snd] using combined
  have indexed : ComputableInPolyTime (fun q : List Profile × Nat => q.1.zipIdx) I (encList HI) :=
    (zipIdx H).comp (fst Hs U)
  have search := findWithInput (test := fun (q : List Profile × Nat) (e : Profile × Nat) =>
    compat (q.1.getD q.2 (0,[])) e.1) indexed test
  simpa only [partner] using search

private theorem weight_poly : ComputableInPolyTime (fun q : ℚ => |q|⁻¹) E E := by
  have absCode : ComputableInPolyTime (fun q : ℚ => |q|) E E := by
    apply ((rat_lt' id' (const 0)).ite_decide rat_neg id').of_enc_eq
    intro q
    by_cases neg : q < 0
    · simp [neg,abs_of_neg neg]
    · simp [neg,abs_of_nonneg (le_of_not_gt neg)]
  exact rat_inv.comp absCode

private theorem generator_poly : ComputableInPolyTime (fun q : List Profile × Nat => generator q.1 q.2)
    (encPair Hs U) W := by
  let I := encPair Hs U
  let a := listGetDWithInput (fst Hs U) (snd Hs U) (0,[])
  let count := (length_list H).comp (fst Hs U)
  let idx := range.comp count
  let free := mapWithInput (f := fun (q : List Profile × Nat) (k : Nat) => if k == q.2 then (1 : ℚ) else 0)
    idx ((beq (snd I U) (fst I U).snd').ite (const (encOut := E) 1) (const 0))
  let empty := replicate count (const (encOut := E) 0)
  let J := encPair I HI
  let q := fst J U
  let k := snd J U
  let aWeight := weight_poly.comp ((a.comp q.fst').fst')
  let bWeight := weight_poly.comp q.snd'.fst'.fst'
  let left := (beq k q.fst'.snd').ite aWeight (const 0)
  let right := (beq k q.snd'.snd').ite bWeight (const 0)
  have pair := mapWithInput (f := fun (p : (List Profile × Nat) × (Profile × Nat)) (k : Nat) =>
    (if k == p.1.2 then |(p.1.1.getD p.1.2 (0,[])).1|⁻¹ else 0) +
      (if k == p.2.2 then |p.2.1.1|⁻¹ else 0)) (idx.comp (fst I HI)) (rat_add' left right)
  have matched := optionElimWithInput (body := fun (p : List Profile × Nat) (e : Profile × Nat) =>
    (List.range p.1.length).map (fun k =>
      (if k == p.2 then |(p.1.getD p.2 (0,[])).1|⁻¹ else 0) +
        (if k == e.2 then |e.1.1|⁻¹ else 0))) partner_poly empty pair
  apply ((beq a.fst' (const 0)).ite free matched).of_enc_eq
  intro p
  unfold generator
  by_cases h : (p.1.getD p.2 (0,[])).1 == 0
  · simp only [Function.comp_apply,h,ite_true]
  · simp only [Function.comp_apply,h]
    cases partner p.1 p.2 with
    | none => rfl
    | some e => cases e; rfl

private theorem generators_poly : ComputableInPolyTime generators P Ws := by
  let dispatch := mapWithInput (f := fun (ps : List Profile) i => generator ps i)
    (range.comp (length_list H)) generator_poly
  exact dispatch.comp profiles_poly

private theorem joined_poly : ComputableInPolyTime joined P M := by
  let J := encPair M Ws
  let I := encPair W U
  let Q := encPair J I
  let whole := fst J I
  let original := snd J I
  let atIndex := listGetDWithInput (snd Q W) (fst Q W).snd'.snd' 0
  have negEntry : ComputableInPolyTime (fun q : ((RatTable × List (List ℚ)) × (List ℚ × Nat)) × List ℚ =>
    -q.2.getD q.1.2.2 0) (encPair Q W) E := rat_neg.comp atIndex
  have appended := mapWithInput (f := fun (q : (RatTable × List (List ℚ)) × (List ℚ × Nat))
      (g : List ℚ) => -g.getD q.2.2 0) whole.snd' negEntry
  have row := listAppend' original.fst' appended
  have rows := mapWithInput (f := fun (q : RatTable × List (List ℚ)) (r : List ℚ × Nat) =>
      r.1 ++ q.2.map (fun g => -g.getD r.2 0))
    ((zipIdx W).comp (RatTable.enc_rows_polyTime (fst M Ws))) row
  let dim := RatTable.enc_numRows_polyTime (fst M Ws)
  let width := RatTable.enc_numCols_polyTime (fst M Ws)
  exact (RatTable.enc_mk_polyTime dim (unary_add' width dim) rows).comp (table_poly.prod generators_poly)

theorem rightBasis_poly : ComputableInPolyTime rightBasis P Ws :=
  ratKernelBasis_computableInPolyTime.comp joined_poly

theorem marked_poly : ComputableInPolyTime marked P Ns := by
  let H := encPair Ixs Ws
  let take := fst H Ix
  let cell := snd H Ix
  have tests : ComputableInPolyTime (fun p : (List (Nat × Nat) × List (List ℚ)) × (Nat × Nat) =>
      SingleSlack.free p.1.2 p.2.2) (encPair H Ix) B := SingleSlack.free_poly.comp (take.snd'.prod cell.snd')
  have selected : ComputableInPolyTime (fun p : List (Nat × Nat) × List (List ℚ) =>
      p.1.filter (fun e => p.2.any (fun w => w.getD e.2 0 != 0))) H Ixs := by
    have checks := filterWithInput (test := fun (p : List (Nat × Nat) × List (List ℚ)) (e : Nat × Nat) => !SingleSlack.free p.2 e.2)
      (fst Ixs Ws) (bool_not.comp tests)
    apply checks.of_enc_eq
    intro p
    apply congrArg Ixs
    apply List.filter_congr
    intro e _
    rw [SingleSlack.free,List.any_eq_not_all_not]
    simp only [bne_eq,Bool.not_not]
  exact ((map (fst N U)).comp selected).comp (((zipIdx N).comp columns_poly).prod rightBasis_poly)

theorem erase_poly : ComputableInPolyTime erase P C := by
  let H := encPair C Ns
  let I := encPair H R
  let state := fst I L
  let v := (snd I L).fst'
  have touches : ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Clause Nat =>
      p.2.any (fun l => p.1.2.contains l.1)) I B :=
    anyWithInput (test := fun (p : (CNF Nat × List Nat) × Clause Nat) (l : Literal Nat) => p.1.2.contains l.1)
      (snd H R) (contains state.fst'.snd' v)
  have keeps := filterWithInput (test := fun (p : CNF Nat × List Nat) (c : Clause Nat) => !(c.any (fun l => p.2.contains l.1)))
    (fst C Ns) (bool_not.comp touches)
  exact keeps.comp ((fst C Ns).prod marked_poly)

def simplify (f : CNF Nat) : CNF Nat := erase (f,[])

def finish (p : CNF Nat × CNF Nat) : Option Bool :=
  (CNFPinHall.AffineHallCore.Deficiency.run p.2).orElse (fun _ => SingleSlack.run p.1)

def run (f : CNF Nat) : Option Bool := finish (f,simplify f)

theorem run_sound {f : CNF Nat} {ans : Bool} (hit : run f = some ans) : ans = true ↔ f.Satisfiable := by
  cases trial : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) with
  | some a =>
    have solved : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) = some ans := by
      simpa [run,finish,trial] using hit
    exact (CNFPinHall.AffineHallCore.Deficiency.run_exact solved).trans (erase_sat (f,[]))
  | none => exact SingleSlack.run_sound (by simpa [run,finish,trial] using hit)

theorem run_retains {f : CNF Nat} {ans : Bool} (old : SingleSlack.run f = some ans) : run f = some ans := by
  cases trial : CNFPinHall.AffineHallCore.Deficiency.run (simplify f) with
  | none => simp [run,finish,trial,old]
  | some a =>
    have same : a = ans := Bool.eq_iff_iff.mpr ((CNFPinHall.AffineHallCore.Deficiency.run_exact trial).trans
      ((erase_sat (f,[])).trans (SingleSlack.run_sound old).symm))
    simp [run,finish,trial,same]

theorem run_polynomial : ComputableInPolyTime run C O := by
  let I := encPair C C
  let original := fst C C
  let reduced := snd C C
  let prior := SingleSlack.run_polynomial.comp original
  let trial := CNFPinHall.AffineHallCore.Deficiency.run_poly.comp reduced
  let branch := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b)
    trial prior ((optionSome B).comp (snd I B))
  have finishCode : ComputableInPolyTime finish I O := branch.of_enc_eq
    (fun p => by cases h : CNFPinHall.AffineHallCore.Deficiency.run p.2 <;> simp [finish,h])
  let reduce := erase_poly.comp (id'.prod (const []))
  exact finishCode.comp (id'.prod reduce)

#print axioms marked_poly
#print axioms erase_poly
#print axioms run_sound
#print axioms run_retains
#print axioms run_polynomial

end CanonicalResidual.SignedKernelAutarky.TwoSlack
