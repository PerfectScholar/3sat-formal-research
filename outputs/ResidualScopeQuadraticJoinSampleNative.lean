import ResidualScopeQuadraticJoinBoard
import ResidualScopeQuadraticTableHullNative

/-! The signature scan, affine basis tests, representative output and XOR proof use binary polynomial time. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (Table)
open ScopeConsistency (Names Word Tables)
open ScopeAffineSamples (Stamped)
open PhaseJoin.AffineRows (encSystem)

private abbrev B := encBool
private abbrev NS := encList encNat
private abbrev W := encList B
private abbrev WS := encList W
private abbrev T := encPair NS WS
private abbrev TS := encList T
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev Q := encPair W W
private abbrev QS := encList Q
private abbrev P := encPair T T
private abbrev PQ := encPair QS QS
private abbrev U := encUnary

theorem covered_poly : ComputableInPolyTime (fun p : Table × Word => covered p.1 p.2) (encPair T W) B := by
  let t := fst T W
  let linear := ScopeAffineSamples.board_poly.comp (cons' t (const []))
  let proj := ScopeAffineFeedback.projectFor_poly.comp (linear.prod t)
  exact ScopeAffineFeedback.testWord_poly.comp ((proj.prod t).prod (snd T W))

section

attribute [local irreducible] covered

set_option maxHeartbeats 1300000 in
theorem basis_poly : ComputableInPolyTime (fun t : Table => basis t.1 t.2) T WS := by
  let I := encPair W U
  let X := encPair T I
  let t := fst T I
  let atIndex := snd T I
  let limited := listTakeWithInput t.snd' atIndex.snd'
  have query : ComputableInPolyTime (fun p : Table × (Word × Nat) => ((p.1.1,p.1.2.take p.2.2),p.2.1))
      X (encPair T W) := (t.fst'.prod limited).prod atIndex.fst'
  have survives : ComputableInPolyTime
      (fun p : Table × (Word × Nat) => !(covered (p.1.1,p.1.2.take p.2.2) p.2.1)) X B :=
    bool_not.comp (covered_poly.comp query)
  have selected := filterWithInput
    (test := fun (t : Table) (p : Word × Nat) => !(covered (t.1,t.2.take p.2) p.1))
    ((zipIdx W).comp (snd NS WS)) survives
  unfold basis
  exact (map (fst W U)).comp selected

end

private theorem cross_poly :
    ComputableInPolyTime (fun p : List Word × List Word => cross p.1 p.2) (encPair WS WS) QS := by
  let A := encPair WS WS
  let Z := encPair A W
  let row := mapWithInput (f := fun (p : (List Word × List Word) × Word) y => (p.2,y))
    (fst A W).snd' ((fst Z W).snd'.prod (snd Z W))
  exact flatMapWithInput (f := fun (p : List Word × List Word) x => p.2.map (fun y => (x,y)))
    (fst WS WS) row

private theorem nonAnchor_poly :
    ComputableInPolyTime (fun p : List Word × Word => p.1.filter (· != p.2)) (encPair WS W) WS :=
  filterWithInput (test := fun (p : List Word × Word) w => w != p.2) (fst WS W)
    (bool_not.comp (beq (snd (encPair WS W) W) (fst (encPair WS W) W).snd'))

private abbrev F := encPair (encPair NS NS) (encPair WS WS)

set_option maxHeartbeats 1200000 in
theorem fiber_poly :
    ComputableInPolyTime (fun p : (Names × Names) × (List Word × List Word) => fiber p.1.1 p.1.2 p.2.1 p.2.2)
      F QS := by
  let left := (snd (encPair NS NS) (encPair WS WS)).fst'
  let right := (snd (encPair NS NS) (encPair WS WS)).snd'
  let scopes := fst (encPair NS NS) (encPair WS WS)
  let x := listGetDWithInput left (const 0) ([] : Word)
  let y := listGetDWithInput right (const 0) ([] : Word)
  let yes := bool_and' (bool_not.comp ((listIsEmpty' W).comp left))
    (bool_not.comp ((listIsEmpty' W).comp right))
  let armL := mapWithInput (f := fun (p : (Names × Names) × (List Word × List Word)) w =>
    (w,p.2.2.getD 0 [])) left ((snd F W).prod (y.comp (fst F W)))
  let armR := mapWithInput (f := fun (p : (Names × Names) × (List Word × List Word)) w =>
    (p.2.1.getD 0 [],w)) (listDropWithInput right (const 1)) ((x.comp (fst F W)).prod (snd F W))
  let l := nonAnchor_poly.comp ((basis_poly.comp (scopes.fst'.prod left)).prod x)
  let r := nonAnchor_poly.comp ((basis_poly.comp (scopes.snd'.prod right)).prod y)
  let out := listAppend' (listAppend' armL armR) (cross_poly.comp (l.prod r))
  exact (yes.ite out (const [])).of_enc_eq (fun p => by
    apply congrArg QS
    rcases p with ⟨⟨ns,ms⟩,⟨xs,ys⟩⟩
    cases xs <;> cases ys <;> simp [fiber,List.getD])

private theorem select_poly :
    ComputableInPolyTime (fun p : List Stamped × Word => select p.2 p.1) (encPair QS W) WS := by
  let A := encPair QS W
  let retained := filterWithInput (test := fun (p : List Stamped × Word) q => q.1 == p.2)
    (fst QS W) (beq (snd A Q).fst' (fst A Q).snd')
  exact (map (snd W W)).comp retained

private theorem joinPairs_poly :
    ComputableInPolyTime (fun p : (Table × Table) × (List Stamped × List Stamped) =>
      joinPairs p.1.1 p.1.2 p.2.1 p.2.2) (encPair P PQ) QS := by
  let Z := encPair P PQ
  let input := fst Z W
  let scope := input.fst'.fst'.fst'.prod input.fst'.snd'.fst'
  let key := snd Z W
  let selectedL := select_poly.comp (input.snd'.fst'.prod key)
  let selectedR := select_poly.comp (input.snd'.snd'.prod key)
  let keys := (AutarkyProfile.dedup_poly W).comp ((map (fst W W)).comp (snd P PQ).fst')
  exact flatMapWithInput
    (f := fun (p : (Table × Table) × (List Stamped × List Stamped)) k =>
      fiber p.1.1.1 p.1.2.1 (select k p.2.1) (select k p.2.2))
    keys (fiber_poly.comp (scope.prod (selectedL.prod selectedR)))

theorem cells_poly : ComputableInPolyTime (fun p : Table × Table => cells p.1 p.2) P QS := by
  let attrs := ScopeAffineSamples.shared_poly
  let left := ScopeAffineSamples.stamp_poly.comp ((fst T T).prod attrs)
  let right := ScopeAffineSamples.stamp_poly.comp ((snd T T).prod attrs)
  exact joinPairs_poly.comp ((id' (encIn := P)).prod (left.prod right))

theorem sample_poly : ComputableInPolyTime (fun p : Table × Table => sample p.1 p.2) P T :=
  ScopePairLift.names_poly.prod
    (mapWithInput (f := fun (p : Table × Table) z => ScopePairLift.mergeWord p.1 p.2 z.1 z.2)
      cells_poly ScopePairLift.mergeWord_poly)

private abbrev I := encPair T U

private theorem tailSamples_poly :
    ComputableInPolyTime (fun p : Tables × (Table × Nat) => tailSamples p.1 p.2) (encPair TS I) TS := by
  let A := encPair TS I
  let suffix := listDropWithInput (fst TS I) (unary_add' (snd TS I).snd' (const 1))
  let input := ((fst A T).snd'.fst').prod (snd A T)
  exact mapWithInput (f := fun (p : Tables × (Table × Nat)) t => TableHull.expand (sample p.2.1 t))
    suffix (TableHull.expand_poly.comp (sample_poly.comp input))

theorem allSamples_poly : ComputableInPolyTime allSamples TS TS :=
  listAppend' (map TableHull.expand_poly)
    (flatMapWithInput (f := tailSamples) (zipIdx T) tailSamples_poly)

theorem refutes_poly : ComputableInPolyTime refutes TS B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp (ScopeAffineSamples.board_poly.comp allSamples_poly))

def attempt (f : CNF Nat) : Option Bool :=
  if SharedSelectors.widthCheck f && refutes (ScopeConsistency.tables f) then some false else none

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold attempt at hit
  split at hit
  · rename_i yes
    have ⟨width,dead⟩ := Bool.and_eq_true_iff.mp yes
    have shape : ∀ r ∈ f, r.length ≤ 3 := by simpa [SharedSelectors.widthCheck,List.all_eq_true] using width
    have none : ¬ f.Satisfiable := by
      rintro ⟨a,ha⟩
      exact refutes_sound dead a ((ScopeConsistency.tables_exact shape a).mpr ha)
    obtain rfl := Option.some.inj hit
    simp [none]
  · contradiction

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have width : ComputableInPolyTime SharedSelectors.widthCheck C B :=
    allWithInput id' (unary_le' ((length_list BatchBinary.encLit).comp (snd C BatchBinary.encRow)) (const 3))
  exact (bool_and' width (refutes_poly.comp ScopeConsistency.tables_poly)).ite (const (some false)) (const none)

def run (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => TableHull.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) :
    b = true ↔ f.Satisfiable := by
  cases early : attempt f with
  | none => exact TableHull.run_exact (by simpa [run,early] using hit)
  | some _ => exact attempt_exact (early.trans (by simpa [run,early] using hit))

theorem run_poly : ComputableInPolyTime run C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly TableHull.run_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by cases h : attempt f <;> simp [run,h])

theorem retains_preceding {f : CNF Nat} {b : Bool} (prior : TableHull.run f = some b) :
    run f = some b := by
  cases early : attempt f with
  | none => simpa [run,early] using prior
  | some w =>
    have same : w = b := Bool.eq_iff_iff.mpr ((attempt_exact early).trans (TableHull.run_exact prior).symm)
    simp [run,early,same]

end CanonicalResidual.NAE.QuadraticMoments.JoinSample
