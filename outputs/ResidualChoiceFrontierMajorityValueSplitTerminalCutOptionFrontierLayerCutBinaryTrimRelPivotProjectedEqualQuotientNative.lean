import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedEqualQuotient

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.EqualQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open SignedSharing (Triple encForm encTriple)
open IncidentEquality.Batch (lookup lookup_poly)

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev O := GuardImplicationTable.encOracle
private abbrev A := encPair O V
private abbrev E := encPair N N
private abbrev P := encList E
private abbrev S := UnitGround.encState
private abbrev T := encTriple
private abbrev F := encForm

theorem same_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × Nat) => same p.1 p.2.1 p.2.2) (encPair O E) B := by
  let keys := snd O E
  let x := keys.fst'.prod (const (encOut := B) true)
  let y := keys.snd'.prod (const (encOut := B) true)
  let o := fst O E
  exact bool_and'
    (GuardImplicationTable.precedes_poly.comp (o.prod (x.prod y)))
    (GuardImplicationTable.precedes_poly.comp (o.prod (y.prod x)))

private theorem min_poly : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
  exact (binary_le.ite (fst N N) (snd N N)).of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,min_eq_right (Nat.le_of_not_ge h)])

theorem least_poly :
    ComputableInPolyTime (fun p : (Oracle × Names) × Nat => least p.1.1 p.1.2 p.2) (encPair A N) N := by
  let X := encPair A N
  let p := fst X N
  let y := snd X N
  let s := fst A N
  have live := filterWithInput (test := fun (u : (Oracle × Names) × Nat) y => same u.1.1 u.2 y)
    s.snd' (same_poly.comp (p.fst'.fst'.prod (p.snd'.prod y)))
  exact foldl_of_bounded_growth live (snd A N) min_poly (growth := 0) (fun seed v => by
    simpa only [Nat.add_zero] using (length_encNat_mono (min_le_left seed v)))

theorem buildPlan_poly : ComputableInPolyTime buildPlan S P := by
  have input : ComputableInPolyTime (fun s : State => (GuardImplicationTable.build s.1,Projected.keys s)) S A :=
    (GuardImplicationTable.build_poly.comp (fst C F)).prod Projected.keys_poly
  have rows := mapWithInput (f := fun (p : Oracle × Names) x => (x,least p.1 p.2 x))
    (snd O V) ((snd A N).prod least_poly)
  exact (rows.comp input).of_enc_eq (fun _ => rfl)

private theorem relabel_poly : ComputableInPolyTime (fun p : State × Plan => relabel p.1 p.2) (encPair S P) S := by
  let H := encPair S P
  let state := fst S P
  let plan := snd S P
  let lit := snd P L
  have litMap := (lookup_poly.comp ((fst P L).prod lit.fst')).prod lit.snd'
  have row := mapWith litMap (fst P R) (snd P R)
  have board := (mapWith row (fst P C) (snd P C)).comp (plan.prod state.fst')
  let data := snd H T
  let names := (fst H T).snd'
  have step (f : (State × Plan) × Triple → Nat) (bound : ComputableInPolyTime f (encPair H T) N) :=
    lookup_poly.comp (names.prod bound)
  have rowMap := (step _ data.fst').prod ((step _ data.snd'.fst').prod (step _ data.snd'.snd'))
  have raw := mapWithInput (f := fun (p : State × Plan) r => Pivot.rename (lookup p.2) r) state.snd' rowMap
  exact board.prod (Ports.Closure.cleaned_poly.comp raw)

theorem reduce_poly : ComputableInPolyTime reduce S S := by
  have packed : ComputableInPolyTime (fun s : State => (s,buildPlan s)) S (encPair S P) :=
    (id' (encIn := S)).prod buildPlan_poly
  exact (relabel_poly.comp packed).of_enc_eq (fun _ => rfl)

def run (limit : Nat) (q : Query) : State := UnitGround.finish limit (BoardBasis.compact (reduce (UnitGround.prepare q)))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (MixedRegion.answer (run limit q)).orElse (fun _ => BoardBasis.solve limit cap q)

attribute [local irreducible] reduce BoardBasis.compact UnitGround.finish MixedRegion.answer BoardBasis.solve

theorem run_width (limit : Nat) (q : Query) : Width (run limit q) :=
  UnitGround.finish_width _ (BoardBasis.compact_width (reduce_width (UnitGround.prepare_width q)))

theorem run_exact (limit : Nat) (q : Query) : Sat (run limit q) ↔ Pinned q := by
  have initial := UnitGround.prepare_width q
  have narrow := reduce_width initial
  exact (UnitGround.finish_exact _ (BoardBasis.compact_width narrow)).trans
    ((BoardBasis.compact_sat narrow).trans ((reduce_sat initial).trans (UnitGround.prepare_exact q)))

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool}
    (out : solve limit cap q = some b) : b = true ↔ Pinned q := by
  cases prior : MixedRegion.answer (run limit q) with
  | none => exact BoardBasis.solve_sound (by simpa [solve,prior] using out)
  | some val =>
    have eq : val = b := by simpa [solve,prior] using out
    subst b
    exact (MixedRegion.answer_sound (run_width limit q) prior).trans (run_exact limit q)

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : BoardBasis.solve limit cap q = some b) : solve limit cap q = some b := by
  cases prior : MixedRegion.answer (run limit q) with
  | none => simpa [solve,prior] using old
  | some val =>
    have exactness := (MixedRegion.answer_sound (run_width limit q) prior).trans (run_exact limit q)
    have eq := Bool.eq_iff_iff.mpr (exactness.trans (BoardBasis.solve_sound old).symm)
    simp [solve,prior,eq]

theorem run_poly (limit : Nat) : ComputableInPolyTime (run limit) encQuery S :=
  (UnitGround.finish_poly limit).comp (BoardBasis.compact_poly.comp (reduce_poly.comp UnitGround.prepare_poly))

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery (encOption B) :=
  (optionElimWithInput (body := fun (_ : Query) b => some b)
    (MixedRegion.answer_poly.comp (run_poly limit)) (BoardBasis.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by
      cases h : MixedRegion.answer (run limit q) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.EqualQuotient
