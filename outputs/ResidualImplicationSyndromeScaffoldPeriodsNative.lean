import ResidualImplicationSyndromeScaffoldPeriods

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] table localRows scopes directions quotient framed reduce Frame.trim

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPair N N
private abbrev W := encPair B B
private abbrev T := encPair W W
private abbrev C := encCNF
private abbrev O := GuardImplicationTable.encOracle
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev Q := encPair G C
private abbrev OB := encOption B

private theorem scope_poly : ComputableInPolyTime scope R P := by
  let head := headD (encA := L) (encL := R) (0,false)
  let tail := ComputableInPolyTime.tail (encA := L) (encL := R)
  let h := fst R L
  let last := listGetDWithInput (tail.comp h) (const (encOut := encUnary) 0) (0,false)
  let firstLit := snd R L
  let checked := (listIsEmpty (encA := L)).comp (tail.comp h)
  let second := checked.ite' firstLit last
  let selected := head.fst'.prod (second.fst'.comp ((id' (encIn := R)).prod head))
  refine selected.of_enc_eq ?_
  intro r
  cases r with
  | nil => rfl
  | cons l rs => cases rs <;> rfl

private theorem viable_poly : ComputableInPolyTime
    (fun p : (GuardImplicationTable.Oracle × Scope) × Bits => viable p.1.1 p.1.2 p.2)
    (encPair (encPair O P) W) B := by
  let left := fst (encPair O P) W
  let signs := snd (encPair O P) W
  let l := left.snd'.fst'.prod signs.fst'
  let r := left.snd'.snd'.prod signs.snd'
  let ok := bool_not.comp left.fst'.fst'
  let input := encPair (encPair O P) W
  let compatible {u v : (GuardImplicationTable.Oracle × Scope) × Bits → Literal Nat}
      (h₁ : ComputableInPolyTime u input L) (h₂ : ComputableInPolyTime v input L) :=
    ProjectedPins.Shared.compatible_poly.comp (left.fst'.prod (h₁.prod h₂))
  exact (bool_and' ok (bool_and' (bool_and' (compatible l l) (compatible l r))
    (bool_and' (compatible r l) (compatible r r)))).of_enc_eq
      (fun _ => by simp [viable,ProjectedPins.Shared.check,Function.comp_apply])

theorem table_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × Scope => table p.1 p.2) (encPair O P) T := by
  let atBits (w : Bits) :=
    viable_poly.comp ((id' (encIn := encPair O P)).prod (const (encOut := W) w))
  unfold table
  exact ((atBits (false,false)).prod (atBits (false,true))).prod
    ((atBits (true,false)).prod (atBits (true,true)))

private theorem fixFirst_poly : ComputableInPolyTime fixFirst T B := by
  let l := fst W W
  let r := snd W W
  let h := bool_and' (beq l.fst' r.fst') (beq l.snd' r.snd')
  let d := bool_and' (beq l.fst' r.snd') (beq l.snd' r.fst')
  exact bool_not.comp (bool_or' h d)

private theorem fixSecond_poly : ComputableInPolyTime fixSecond T B := by
  let l := fst W W
  let r := snd W W
  let v := bool_and' (beq l.fst' l.snd') (beq r.fst' r.snd')
  let d := bool_and' (beq l.fst' r.snd') (beq l.snd' r.fst')
  exact bool_not.comp (bool_or' v d)

private theorem tie_poly : ComputableInPolyTime tie T B := by
  let l := fst W W
  let r := snd W W
  let h := bool_and' (beq l.fst' r.fst') (beq l.snd' r.snd')
  let v := bool_and' (beq l.fst' l.snd') (beq r.fst' r.snd')
  exact bool_not.comp (bool_or' h v)

theorem rowsAt_poly :
    ComputableInPolyTime (fun q : Scope × Table => rowsAt q.1 q.2) (encPair P T) G := by
  let input := encPair P T
  let s := fst P T
  let t := snd P T
  let nilVars := const (encIn := input) (encOut := encList N) []
  let make : ComputableInPolyTime
      (fun q : List Nat × Bool => (⟨q.1,q.2⟩ : AffineEquation Nat)) (encPair (encList N) B) E := by
    fun_prop
  let x := cons' s.fst' nilVars
  let y := cons' s.snd' nilVars
  let xy := cons' s.fst' y
  let row {g} (v : ComputableInPolyTime g input (encList N)) :=
    cons' (make.comp (v.prod (const (encOut := B) false))) (const (encOut := G) [])
  let first := (fixFirst_poly.comp t).ite' (row x) (const (encOut := G) [])
  let second := (fixSecond_poly.comp t).ite' (row y) (const (encOut := G) [])
  let both := (tie_poly.comp t).ite' (row xy) (const (encOut := G) [])
  exact listAppend' (listAppend' first second) both

theorem localRows_poly :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Scope => localRows p.1 p.2)
      (encPair O P) G := by
  unfold localRows
  exact rowsAt_poly.comp ((snd O P).prod table_poly)

theorem scopes_poly : ComputableInPolyTime scopes C (encList P) := by
  unfold scopes
  exact (AutarkyProfile.dedup_poly P).comp (map scope_poly)

theorem directions_poly : ComputableInPolyTime directions C G := by
  let input := encPair O (encList P)
  let each := localRows_poly.comp ((fst input P).fst'.prod (snd input P))
  let scan := flatMapWithInput (f := fun (p : GuardImplicationTable.Oracle × List Scope) s =>
    localRows p.1 s) (snd O (encList P)) each
  unfold directions
  exact scan.comp (GuardImplicationTable.build_poly.prod scopes_poly)

theorem quotient_poly : ComputableInPolyTime quotient Q Q := by
  let ordinary := snd G C
  let matrix := Repair.relax_poly.comp ((fst G C).prod (directions_poly.comp ordinary))
  unfold quotient
  exact matrix.prod ordinary

theorem framed_poly : ComputableInPolyTime framed Q Q := by
  let bound := PhaseJoin.AffineRows.labels_poly.comp (fst G C)
  let live := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  let owned := contains (bound.comp (fst Q N)) (snd Q N)
  let covered := allWithInput (test := fun (q : Query) v => (XORSAT.labels q.1).contains v) live owned
  unfold framed
  exact (covered.ite' (id' (encIn := Q)) Frame.trim_poly).of_enc_eq (fun _ => rfl)

theorem reduce_poly : ComputableInPolyTime reduce Q Q := by
  unfold reduce
  exact quotient_poly.comp framed_poly

private theorem width_poly :
    ComputableInPolyTime (fun q : Query => q.2.all AffineBinaryAbsorption.binary) Q B := by
  have each : ComputableInPolyTime (fun p : Query × Clause Nat => AffineBinaryAbsorption.binary p.2)
      (encPair Q R) B := unary_le' ((length_list L).comp (snd Q R)) (const (encOut := encUnary) 2)
  exact allWithInput (test := fun (_ : Query) r => AffineBinaryAbsorption.binary r) (snd G C) each

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) Q OB := by
  let decide := optionElimWithInput (body := fun (_ : Query) (b : Bool) => some b)
    Joint.attempt_poly (Partition.solve_poly k) ((optionSome B).comp (snd Q B))
  refine (width_poly.ite' (decide.comp reduce_poly) (const none)).of_enc_eq ?_
  intro q
  unfold attempt
  simp only [Function.comp_apply]
  cases q.2.all AffineBinaryAbsorption.binary <;> cases Joint.attempt (reduce q) <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let current := (attempt_poly k).comp Grounded.prepareCNF_poly
  refine (optionElimWithInput (body := fun (_ : CNF Nat) (b : Bool) => some b)
    current (Grounded.decideCNF_poly k cap) ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  simp only [Function.comp_apply]
  cases attempt k (Grounded.prepareCNF f) <;> rfl

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
