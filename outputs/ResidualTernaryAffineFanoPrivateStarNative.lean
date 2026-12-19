import ResidualTernaryAffineFanoPrivateStarExact

/-! Native cost of the full affine consequence query, including admission. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn)
open CanonicalResidual.NAE (fano)

private abbrev N := encNat
private abbrev B := encBool
private abbrev NS := encList N
private abbrev P := BatchBinary.encLit
private abbrev E := encEqn
private abbrev R := encPair P E
private abbrev F := encCNF
private abbrev C := BatchBinary.encRow

abbrev Request := Literal Nat × Form × Eqn
abbrev encRequest := encPair P (encPair F E)

private theorem active_poly (d : Entry) :
    ComputableInPolyTime (fun g : Literal Nat => active g.1 g.2 d) P B := by
  let on := contains (const (encOut := NS) d.1) (fst N B)
  let diff := bool_not.comp (beq (const (encOut := B) d.2) (snd N B))
  exact bool_or' (bool_not.comp on) diff

private theorem weak_poly (d : Entry) :
    ComputableInPolyTime (fun g : Literal Nat => weak g.1 g.2 d) P B := by
  let on := contains (const (encOut := NS) d.1) (fst N B)
  let diff := bool_not.comp (beq (const (encOut := B) d.2) (snd N B))
  exact bool_and' (bool_not.comp on) diff

private theorem canFlip_poly (d : Entry) :
    ComputableInPolyTime (fun q : Literal Nat × Nat => canFlip q.1 d q.2) (encPair P N) B := by
  let guard := fst P N
  let v := snd P N
  let external := bool_not.comp (contains (const (encOut := NS) activeNames) v)
  let kind := (bool_and' (active_poly d) (bool_not.comp (weak_poly d))).comp guard
  let offLine := bool_not.comp (contains (const (encOut := NS) d.1) v)
  let free := bool_not.comp (beq v guard.fst')
  exact bool_or' external (bool_and' kind (bool_and' offLine free))

private theorem basePoint_poly (d : Entry) :
    ComputableInPolyTime (fun q : Literal Nat × Nat => basePoint q.1 d q.2) (encPair P N) B := by
  let guard := fst P N
  let v := snd P N
  let on := contains (const (encOut := NS) d.1) v
  let extra := bool_and' ((weak_poly d).comp guard) (beq guard.fst' v)
  let bit := (bool_or' on extra).ite (const (encOut := B) (!d.2)) (const d.2)
  apply bit.of_enc_eq
  rintro ⟨g,v⟩
  apply congrArg encBool
  symm
  change (if d.1.contains v || (weak g.1 g.2 d && g.1 == v) then !d.2 else d.2) = basePoint g d v
  by_cases weakRow : weak g.1 g.2 d = true
  · simp [basePoint,phase,weakRow]
  · simp [basePoint,phase,weakRow]

private theorem sum_poly : ComputableInPolyTime (fun xs : List Bool => xs.sum) (encList B) B := by
  have fold := ComputableInPolyTime.foldl' (encIn := encList B) (encA := B) (encB := B)
    (step := fun x y => x ^^ y) id' (const false) bool_xor (B := fun _ => 1)
    (PolyBounded.const 1) (fun _ _ _ => by simp [encBool_apply])
  apply fold.of_enc_eq
  intro xs
  apply congrArg encBool
  have sum (ls : List Bool) (b : Bool) : ls.foldl (· ^^ ·) b = b + ls.sum := by
    induction ls generalizing b with
    | nil => simp
    | cons h t ih =>
      rw [List.foldl_cons,ih,List.sum_cons,← add_assoc]
      rfl
  rw [sum]
  exact (zero_add xs.sum).symm

theorem equationCheck_poly {α : Type} {I : α ↪ List Bool}
    {e : α → Eqn} {read : α → Nat → Bool}
    (source : ComputableInPolyTime e I E)
    (value : ComputableInPolyTime (fun q : α × Nat => read q.1 q.2) (encPair I N) B) :
    ComputableInPolyTime (fun q => equationCheck (e q) (read q)) I B := by
  let vars := encAffineEquation_vars_polyTime N source
  let rhs := encAffineEquation_rhs_polyTime N source
  exact beq (sum_poly.comp (mapWithInput (f := read) vars value)) rhs

private theorem checkStar_poly (d : Entry) :
    ComputableInPolyTime (fun q : Literal Nat × Eqn => checkStar q.1 d q.2) R B := by
  let q := fst R N
  let v := snd R N
  let center := equationCheck_poly (read := fun (q : Literal Nat × Eqn) w => basePoint q.1 d w)
    (snd P E) ((basePoint_poly d).comp (q.fst'.prod v))
  let allowed := (canFlip_poly d).comp (q.fst'.prod v)
  let arg := fst (encPair R N) N
  let w := snd (encPair R N) N
  let base := (basePoint_poly d).comp (arg.fst'.fst'.prod w)
  let changed := (decide_eq' w arg.snd').ite (bool_not.comp base) base
  have flippedRead : ComputableInPolyTime
      (fun q : ((Literal Nat × Eqn) × Nat) × Nat => flipAt (basePoint q.1.1.1 d) q.1.2 q.2)
      (encPair (encPair R N) N) B := by
    apply changed.of_enc_eq
    intro x
    apply congrArg encBool
    change flipAt (basePoint x.1.1.1 d) x.1.2 x.2 =
      (if decide (x.2 = x.1.2) = true then !(basePoint x.1.1.1 d x.2) else basePoint x.1.1.1 d x.2)
    simp [flipAt]
  let flipped := equationCheck_poly
    (read := fun (q : (Literal Nat × Eqn) × Nat) w => flipAt (basePoint q.1.1 d) q.2 w)
    q.snd' flippedRead
  let labels := encAffineEquation_vars_polyTime N (snd P E)
  let tested := allWithInput (test := fun (q : Literal Nat × Eqn) v =>
    !canFlip q.1 d v || equationCheck q.2 (flipAt (basePoint q.1 d) v))
    labels (bool_or' (bool_not.comp allowed) flipped)
  exact bool_and' center tested

theorem check_poly : ComputableInPolyTime
    (fun q : Request => check q.1 q.2.1 q.2.2) encRequest B := by
  let guard := fst P (encPair F E)
  let data := snd P (encPair F E)
  apply allConst (test := fun (q : Request) d =>
    q.2.1.contains (clause d) || (!active q.1.1 q.1.2 d || checkStar q.1 d q.2.2)) entries
  intro d _
  let includes := contains data.fst' (const (encOut := C) (clause d))
  let live := (active_poly d).comp guard
  let tests := (checkStar_poly d).comp (guard.prod data.snd')
  exact bool_or' includes (bool_or' (bool_not.comp live) tests)

theorem checked_poly : ComputableInPolyTime
    (fun q : Request => checked q.1 q.2.1 q.2.2) encRequest (encOption B) := by
  let guard := fst P (encPair F E)
  let data := snd P (encPair F E)
  let inScope := contains (const (encOut := NS) activeNames) guard.fst'
  let fits := allWithInput (test := fun (_ : Request) r => fano.contains r) data.fst'
    (contains (const (encOut := F) fano) (snd encRequest C))
  exact (bool_and' inScope fits).ite ((optionSome B).comp check_poly) (const none)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar
