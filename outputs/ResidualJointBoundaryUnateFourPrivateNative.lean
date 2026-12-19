import ResidualJointBoundaryUnateFourPrivateEntry
import ResidualJointBoundaryUnateFourNative
import ResidualIncidenceSaturatedRelativeRoundsNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid (opening_poly)
open IncidenceSaturated.Relative.Rounds (sourceSweep source_sweep_poly source_sweep_sat source_sweep_width)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption C
private abbrev W := encPair R R
private abbrev PacketCode := encPair N W
private abbrev Cs := encList PacketCode
private abbrev I := encPair C N
private abbrev Y := encPair N W
private abbrev G := encPair N C
private abbrev K := encPair Ns R
private abbrev S := encPair C Cs

private theorem touch_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat =>
    IncidenceAutarky.touch p.1 p.2) K B := by
  unfold IncidenceAutarky.touch
  exact anyWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd Ns R) (contains (fst K L).fst' (snd K L).fst')

private theorem incident_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => incident p.1 p.2) I C := by
  let q := fst I R
  let names := cons' q.snd' (const (encOut := Ns) [])
  exact filterWithInput (test := fun (p : CNF Nat × Nat) r => IncidenceAutarky.touch [p.2] r)
    (fst C N) (touch_poly.comp (names.prod (snd I R)))

private theorem without_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => without p.1 p.2)
    (encPair N R) R := by
  let F := encPair N R
  exact filterWithInput (test := fun (p : Nat × Clause Nat) l => l.1 != p.1) (snd N R)
    (ComputableInPolyTime.bne (snd F L).fst' (fst F L).fst')

private theorem ready_poly : ComputableInPolyTime (fun q : Nat × Wing => ready q.1 q.2) Y B := by
  let x := fst N W
  let w := snd N W
  let plus := x.prod (const (encOut := B) true)
  let minus := x.prod (const (encOut := B) false)
  let pOn := contains w.fst' plus
  let pOff := bool_not.comp (contains w.fst' minus)
  let nOn := contains w.snd' minus
  let nOff := bool_not.comp (contains w.snd' plus)
  let pLen := beq ((length_list L).comp w.fst') (const 3)
  let nLen := beq ((length_list L).comp w.snd') (const 3)
  let l := without_poly.comp (x.prod w.fst')
  let r := without_poly.comp (x.prod w.snd')
  let lLen := beq ((length_list L).comp l) (const 2)
  let rLen := beq ((length_list L).comp r) (const 2)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' pOn pOff) nOn) nOff)
    pLen) nLen) lLen) rLen

private theorem finish_read_poly : ComputableInPolyTime (fun p : Nat × Wing => finishRead p.1 p.2)
    Y (encOption W) := by
  let x := fst N W
  let pair := snd N W
  let first := without_poly.comp (x.prod pair.fst')
  let second := without_poly.comp (x.prod pair.snd')
  exact ready_poly.ite ((optionSome W).comp (first.prod second)) (const none)

private theorem orient_poly : ComputableInPolyTime (fun p : Nat × Wing => orient p.1 p.2) Y W := by
  let pair := snd N W
  let has := contains pair.fst' ((fst N W).prod (const (encOut := B) true))
  exact has.ite pair (pair.snd'.prod pair.fst')

attribute [local irreducible] finishRead orient in
theorem read_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => read p.1 p.2) G (encOption W) := by
  let xs := snd N C
  let chosen := (listGetDWithInput xs (const 0) ([] : Clause Nat)).prod
    (listGetDWithInput xs (const 1) ([] : Clause Nat))
  let rotate := orient_poly.comp ((fst N C).prod chosen)
  have go := finish_read_poly.comp ((fst N C).prod rotate)
  unfold read
  exact (beq ((length_list R).comp xs) (const 2)).ite go (const none)

theorem extract_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => extract p.1 p.2) I (encOption W) :=
  read_poly.comp ((snd C N).prod incident_poly)

private theorem candidate_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => candidate p.1 p.2)
    I Cs := by
  let packet := ((fst I W).snd').prod (snd I W)
  have singleton := cons' packet (const (encOut := Cs) [])
  have run := optionElimWithInput (body := fun (p : CNF Nat × Nat) w => [(p.2,w)])
    extract_poly (const []) singleton
  apply run.of_enc_eq
  intro p
  change Cs (((extract p.1 p.2).map (fun w => (p.2,w))).toList) =
    Cs ((extract p.1 p.2).elim [] fun w => [(p.2,w)])
  cases extract p.1 p.2 <;> rfl

private theorem gather_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => gather p.1 p.2)
    (encPair C Ns) Cs := by
  let D := encPair C Ns
  let find := candidate_poly.comp ((fst D N).fst'.prod (snd D N))
  have rows := mapWithInput (f := fun (p : CNF Nat × List Nat) x => candidate p.1 x) (snd C Ns) find
  exact (ComputableInPolyTime.flatten PacketCode).comp rows

theorem catalog_poly : ComputableInPolyTime catalog C Cs :=
  gather_poly.comp (id'.prod (CNF.computableInPolyTime_distinctVars N))

private theorem pivots_poly : ComputableInPolyTime pivots Cs Ns := map (fst N W)

private theorem join_poly : ComputableInPolyTime join PacketCode R := by
  let view := snd N W
  exact listAppend' view.fst' view.snd'

theorem board_poly : ComputableInPolyTime board Cs C := map join_poly

private theorem seen_poly : ComputableInPolyTime
    (fun p : (List Nat × Catalog) × Packet => IncidenceAutarky.touch p.1.1 (join p.2))
    (encPair (encPair Ns Cs) PacketCode) B := by
  let A := encPair Ns Cs
  exact touch_poly.comp ((fst A PacketCode).fst'.prod (join_poly.comp (snd A PacketCode)))

private theorem isolated_against_poly : ComputableInPolyTime (fun p : List Nat × Catalog => isolatedAgainst p.1 p.2)
    (encPair Ns Cs) Cs :=
  filterWithInput (test := fun (p : List Nat × Catalog) q => !IncidenceAutarky.touch p.1 (join q))
    (snd Ns Cs) (bool_not.comp seen_poly)

theorem isolated_poly : ComputableInPolyTime isolated Cs Cs :=
  isolated_against_poly.comp (pivots_poly.prod id')

private theorem neighborhood_poly : ComputableInPolyTime (fun p : List Nat × Catalog => neighborhood p.1 p.2)
    (encPair Ns Cs) Cs :=
  filterWithInput (test := fun (p : List Nat × Catalog) q => IncidenceAutarky.touch p.1 (join q))
    (snd Ns Cs) seen_poly

theorem around_poly : ComputableInPolyTime (fun p : Catalog × Packet => around p.1 p.2)
    (encPair Cs PacketCode) Cs := by
  let ps := fst Cs PacketCode
  let joined := join_poly.comp (snd Cs PacketCode)
  let names := (map (fst N B)).comp joined
  let oneHop := neighborhood_poly.comp (names.prod ps)
  let nearby := (CNF.computableInPolyTime_vars N).comp (board_poly.comp oneHop)
  exact neighborhood_poly.comp (nearby.prod ps)

private theorem exterior_poly : ComputableInPolyTime (fun p : CNF Nat × Catalog => exterior p.1 p.2)
    S C := by
  let data := fst S R
  let tested := touch_poly.comp ((pivots_poly.comp data.snd').prod (snd S R))
  exact filterWithInput (test := fun (p : CNF Nat × Catalog) r => !IncidenceAutarky.touch (pivots p.2) r)
    (fst C Cs) (bool_not.comp tested)

private theorem name_poly : ComputableInPolyTime selectorName C N :=
  opening_poly.comp (ComputableInPolyTime.flatten L)

attribute [local irreducible] compileAt exterior board selectorName in
theorem splice_poly : ComputableInPolyTime (fun p : ScanInput => spliceBoard p.1 p.2) S O := by
  let formed := (name_poly.comp (fst C Cs)).prod (board_poly.comp (snd C Cs))
  let reified := compile_at_poly.comp formed
  let rebuild := listAppend' (exterior_poly.comp (fst S C)) (snd S C)
  let run := optionMapWithInput (f := fun (p : ScanInput) g => exterior p.1 p.2 ++ g) reified rebuild
  let large := unary_le' (const (encOut := encUnary) 2) ((length_list PacketCode).comp (snd C Cs))
  apply (large.ite run (const none)).of_enc_eq
  intro p
  simp only [spliceBoard,Function.comp_apply,decide_eq_true_eq]
  rfl

private theorem attempt_poly : ComputableInPolyTime (fun p : ScanInput × Packet => attempt p.1 p.2)
    (encPair S PacketCode) O := by
  let ctx := fst S PacketCode
  let group := around_poly.comp (ctx.snd'.prod (snd S PacketCode))
  exact splice_poly.comp (ctx.fst'.prod group)

theorem scan_poly : ComputableInPolyTime scan S O :=
  findSome_poly (offer := attempt) (snd C Cs) attempt_poly

theorem reduce_poly : ComputableInPolyTime reduce C O :=
  scan_poly.comp (id'.prod (isolated_poly.comp catalog_poly))

def sourceStep (f : CNF Nat) : CNF Nat :=
  let g := sourceSweep f
  (reduce g).getD g

theorem source_step_three (f : CNF Nat) : sourceStep f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have old := source_sweep_width f
  cases hit : reduce (sourceSweep f)
  · rw [sourceStep,hit,Option.getD_none]
    exact (and_iff_right old).trans (source_sweep_sat f)
  · rename_i g
    have width := reduce_width hit old
    rw [sourceStep,hit,Option.getD_some]
    exact (and_iff_right width).trans ((reduce_sat hit).trans (source_sweep_sat f))

attribute [local irreducible] reduce sourceSweep in
theorem source_step_poly : ComputableInPolyTime sourceStep C C := by
  unfold sourceStep
  have run := optionGetDWithInput reduce_poly (id' (encIn := C))
  exact run.comp source_sweep_poly

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits
