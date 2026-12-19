import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityStaticHorn

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static.Ground

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Triple encTriple encForm)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev L := encList N
private abbrev Q := encPair encForm E
private abbrev D := encList (encPair N encBool)
private abbrev C := encList D
private abbrev T := encTriple

theorem keys_poly : ComputableInPolyTime keys Q L :=
  cons' (snd encForm E).fst'
    (cons' (snd encForm E).snd' (Pivot.names_poly.comp (fst encForm E)))

private abbrev GlobalInput := List Nat × Nat
private abbrev TargetInput := GlobalInput × Nat
private abbrev PositionInput := TargetInput × Nat

private abbrev P := encPair L N
private abbrev S := encPair P N
private abbrev X := encPair S N
private abbrev W := encPair X N

set_option maxHeartbeats 600000 in
theorem globalFor_poly :
    ComputableInPolyTime (fun u : GlobalInput => (globalFor u.1 u.2).map emit) P C := by
  have reflexive : ComputableInPolyTime (fun u : GlobalInput => emit ([],.equal u.2 u.2)) P D := by
    simp only [emit,atom,List.map_nil]
    fun_prop
  have pairRules : ComputableInPolyTime (fun u : TargetInput =>
      [emit ([],.marked u.1.2 u.2 u.2),emit ([.equal u.1.2 u.2],.equal u.2 u.1.2)]) S C := by
    simp only [emit,atom,List.map_cons,List.map_nil]
    fun_prop
  have tripleRules : ComputableInPolyTime (fun u : PositionInput =>
      [emit ([.equal u.1.1.2 u.1.2,.equal u.1.2 u.2],.equal u.1.1.2 u.2),
        emit ([.equal u.1.1.2 u.2,.marked u.1.1.2 u.1.2 u.2],.equal u.1.1.2 u.1.2)]) X C := by
    simp only [emit,atom,List.map_cons,List.map_nil]
    fun_prop
  have inheritRule : ComputableInPolyTime (fun u : PositionInput × Nat =>
      emit ([.equal u.1.2 u.2,.marked u.1.1.1.2 u.1.1.2 u.1.2],.marked u.1.1.1.2 u.1.1.2 u.2)) W D := by
    simp only [emit,atom,List.map_cons,List.map_nil]
    fun_prop
  let morePosition := mapWithInput (f := fun (u : PositionInput) y =>
    emit ([.equal u.2 y,.marked u.1.1.2 u.1.2 u.2],.marked u.1.1.2 u.1.2 y))
    (fst S N).fst'.fst' inheritRule
  let moreTarget := flatMapWithInput (f := fun (u : TargetInput) x =>
    [emit ([.equal u.1.2 u.2,.equal u.2 x],.equal u.1.2 x),
      emit ([.equal u.1.2 x,.marked u.1.2 u.2 x],.equal u.1.2 u.2)] ++
      u.1.1.map (fun y => emit ([.equal x y,.marked u.1.2 u.2 x],.marked u.1.2 u.2 y)))
    (fst P N).fst' (listAppend' tripleRules morePosition)
  let allTargets := flatMapWithInput (f := fun (u : GlobalInput) t =>
    [emit ([],.marked u.2 t t),emit ([.equal u.2 t],.equal t u.2)] ++
      u.1.flatMap fun x =>
        [emit ([.equal u.2 t,.equal t x],.equal u.2 x),
          emit ([.equal u.2 x,.marked u.2 t x],.equal u.2 t)] ++
          u.1.map (fun y => emit ([.equal x y,.marked u.2 t x],.marked u.2 t y)))
    (fst L N) (listAppend' pairRules moreTarget)
  exact (cons' reflexive allTargets).of_enc_eq (fun u => by
    simp only [globalFor,List.map_cons,List.map_flatMap,List.map_append,List.map_nil,List.map_map]
    rfl)

set_option maxHeartbeats 1000000 in
theorem rowsFor_poly :
    ComputableInPolyTime (fun u : (Nat × Nat) × Triple => (rowsFor u.1.1 u.1.2 u.2).map emit)
      (encPair E T) C := by
  simp only [rowsFor,List.map_cons,List.map_nil,emit,atom]
  fun_prop

theorem formula_poly : ComputableInPolyTime formula Q encCNF := by
  let H := encPair Q N
  let I := encPair H N
  let q := fst Q N
  let root := snd Q N
  let u := fst H N
  let w := fst I T
  let r := snd I T
  have rows := rowsFor_poly.comp ((w.fst'.snd'.prod w.snd').prod r)
  have eachTarget := flatMapWithInput (f := fun (v : (Query × Nat) × Nat) row =>
    (rowsFor v.1.2 v.2 row).map emit) u.fst'.fst' rows
  have allRows := flatMapWithInput (f := fun (v : Query × Nat) t =>
    v.1.1.flatMap fun r => (rowsFor v.2 t r).map emit) (keys_poly.comp q) eachTarget
  have rules := globalFor_poly.comp ((keys_poly.comp q).prod root)
  have result := flatMapWithInput (f := fun (v : Query) p =>
    (globalFor (keys v) p).map emit ++
      (keys v).flatMap fun t => v.1.flatMap fun r => (rowsFor p t r).map emit)
    keys_poly (listAppend' rules allRows)
  exact result.of_enc_eq (fun x => by
    simp only [formula,program,List.map_flatMap,List.map_append]
    rfl)

private theorem forceFormula_poly : ComputableInPolyTime forceFormula encCNF L := by
  unfold forceFormula
  exact HornSAT.computableInPolyTime_forced

theorem forced_poly : ComputableInPolyTime forced Q L := by
  unfold forced
  exact forceFormula_poly.comp formula_poly

private theorem min_poly : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
  refine (binary_le.ite (fst N N) (snd N N)).of_enc_eq (fun p => ?_)
  by_cases h : p.1 ≤ p.2
  · simp [h]
  · simp [h,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem leastName_poly :
    ComputableInPolyTime (fun p : (List Nat × List Nat) × Nat => leastName p.1.1 p.1.2 p.2)
      (encPair (encPair L L) N) N := by
  let F := encPair L L
  let V := encPair F N
  let Y := encPair V N
  let state := fst F N
  let x := snd F N
  have encoded : ComputableInPolyTime (fun p : ((List Nat × List Nat) × Nat) × Nat =>
      atom (.equal p.1.2 p.2)) Y N := by
    simp only [atom]
    fun_prop
  have visible := filterWithInput (test := fun (p : (List Nat × List Nat) × Nat) t =>
    p.1.2.contains (atom (.equal p.2 t))) state.fst'
    (ComputableInPolyTime.contains (fst V N).fst'.snd' encoded)
  exact foldl_of_bounded_growth visible x min_poly (growth := 0)
    (fun seed v => by simpa only [Nat.add_zero] using (length_encNat_mono (min_le_left seed v)))

set_option maxHeartbeats 600000 in
private theorem readout_poly : ComputableInPolyTime readout (encPair Q (encPair L L)) Q := by
  let B := encPair L L
  let Y := encPair Q B
  let J := encPair Y T
  let p := fst Q B
  let b := snd Q B
  let cx := fst Y T
  let r := snd Y T
  have name (f : ((Query × (List Nat × List Nat)) × Triple) → Nat)
      (h : ComputableInPolyTime f J N) := leastName_poly.comp (cx.snd'.prod h)
  have each := (name _ r.fst').prod ((name _ r.snd'.fst').prod (name _ r.snd'.snd'))
  have renamed := mapWithInput (f := fun (p : Query × (List Nat × List Nat)) row =>
    Pivot.rename (leastName p.2.1 p.2.2) row) p.fst' each
  have cleaned_poly : ComputableInPolyTime Ports.Closure.cleaned encForm encForm := by
    let a := fst N E
    let tail := snd N E
    have flag : ComputableInPolyTime Ports.Closure.tautology T encBool :=
      bool_or' (beq a tail.fst') (beq a tail.snd')
    exact filter (bool_not.comp flag)
  have pins := (leastName_poly.comp (b.prod p.snd'.fst')).prod
    (leastName_poly.comp (b.prod p.snd'.snd'))
  unfold readout
  exact (cleaned_poly.comp renamed).prod pins

theorem run_poly : ComputableInPolyTime run Q Q := by
  unfold run
  exact readout_poly.comp ((id' (encIn := Q)).prod (keys_poly.prod forced_poly))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static.Ground
