import ResidualConditionalHornTwoPinsDecision
import ResidualConditionalHornPairNative

namespace CanonicalResidual.ConditionalHornPairs
namespace TwoPins

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (Head)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1050000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev H := encPair L L
private abbrev A := encOption L
private abbrev AS := encList A
private abbrev I := encPair H A
private abbrev IS := encList I
private abbrev D := encPair N (encPair C C)
private abbrev O := encOption B

private theorem compress_poly : ComputableInPolyTime compressTails AS AS := by
  let binary : ComputableInPolyTime (fun ts : List (Option Lit) => ts.contains none) AS B :=
    contains id' (const none)
  let large : ComputableInPolyTime (fun ts : List (Option Lit) => decide (2 < ts.length)) AS B :=
    unary_lt' (const (encOut := encUnary) 2) (length_list A)
  exact ((bool_or' binary large).ite (const [none]) id').comp (AutarkyProfile.dedup_poly A)

theorem compact_poly : ComputableInPolyTime compact IS IS := by
  let unique := (AutarkyProfile.dedup_poly H).comp (map (fst H A))
  let frame := encPair IS H
  let values := compress_poly.comp tails_poly
  let attach := ((fst frame A).snd').prod (snd frame A)
  let each := mapWithInput (f := fun (p : List Occurrence × Head) t => (p.2,t)) values attach
  exact flatMapWithInput (f := fun rs h => (compressTails (tails rs h)).map (h, ·)) unique each

private theorem advance_entries_poly :
    ComputableInPolyTime (fun p : Occurrence × Lit => (advanceOne p.1 p.2.1 p.2.2).toList)
      (encPair I L) IS := by
  let frame := encPair I L
  let e := fst I L
  let pin := snd I L
  let child := snd frame L
  let compare := beq child.fst' (fst frame L).snd'.fst'
  have keepTail : ComputableInPolyTime (fun p : (Occurrence × Lit) × Lit =>
      if p.2.1 != p.1.2.1 then some p.2 else none) (encPair frame L) A :=
    (bool_not.comp compare).ite ((optionSome L).comp child) (const none)
  let update := optionElimWithInput
    (body := fun (p : Occurrence × Lit) t => if t.1 != p.2.1 then some t else none)
    e.snd' (const none) keepTail
  let result := (survives_poly.ite (cons' (e.fst'.prod update) (const [])) (const []))
  exact result.of_enc_eq (fun ⟨⟨h,t⟩,u,b⟩ => by
    apply congrArg IS
    change (advanceOne (h,t) u b).toList =
      (if survives (h,t) u b then
        [(h,t.elim none (fun l => if l.1 != u then some l else none))] else [])
    cases good : survives (h,t) u b <;> cases t <;> simp [advanceOne,good,Option.filter])

theorem advance_poly :
    ComputableInPolyTime (fun p : List Occurrence × Lit => advance p.1 p.2.1 p.2.2)
      (encPair IS L) IS := by
  let input := encPair IS L
  let each := advance_entries_poly.comp ((snd input I).prod (fst input I).snd')
  let scan := flatMapWithInput (f := fun (p : List Occurrence × Lit) e =>
    (advanceOne e p.2.1 p.2.2).toList) (fst IS L) each
  exact scan.of_enc_eq (fun ⟨rs,u,b⟩ => by
    apply congrArg IS
    symm
    change rs.flatMap (fun e => (advanceOne e u b).toList) = advance rs u b
    induction rs with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons,ih,advance,List.filterMap_cons]
      cases advanceOne e u b <;> rfl)

attribute [local irreducible] HornSAT.solve PolarityChange.formula TwoSAT.assignment in
private theorem finish_poly :
    ComputableInPolyTime (fun p : Rows × Rows => finish p.1 p.2) (encPair C C) B :=
  HornSAT.computableInPolyTime_solve.comp (Orientation.paint_poly.comp ((snd C C).prod (fst C C)))

attribute [local irreducible] finish discover evaluate TwoSAT.solve in
private theorem descend_poly :
    ComputableInPolyTime (fun p : Rows × List Occurrence => descend p.1 p.2) (encPair C IS) O := by
  let f := fst C IS
  let data := snd C IS
  let board := (map (clause_poly.comp (fst H A))).comp data
  let good := TwoSAT.computableInPolyTime_solve.comp board
  let immediate := (optionSome B).comp (finish_poly.comp (f.prod board))
  let selected := discover_poly.comp data
  let evaluateHere := (optionSome B).comp (evaluate_poly.comp ((f.comp (fst (encPair C IS) D)).prod
    (snd (encPair C IS) D)))
  let otherwise := optionElimWithInput (body := fun (p : Rows × List Occurrence) d => some (evaluate p.1 d))
    selected (const none) evaluateHere
  exact (good.ite immediate otherwise).of_enc_eq (fun ⟨f,data⟩ => by
    apply congrArg O
    symm
    change (if TwoSAT.solve (unpinned data) then some (finish f (unpinned data)) else
      (discover data).elim none (fun d => some (evaluate f d))) = descend f data
    simp only [descend]
    split
    · rfl
    · cases discover data <;> rfl)

attribute [local irreducible] descend CNF.restrict pack advance in
private theorem child_poly :
    ComputableInPolyTime (fun p : (Rows × List Occurrence) × Lit => child p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair C IS) L) O := by
  let data := fst (encPair C IS) L
  let pin := snd (encPair C IS) L
  let f := TwoTerminal.restrict_poly.comp (data.fst'.prod pin)
  let chart := pack_poly.comp (advance_poly.comp (data.snd'.prod pin))
  exact descend_poly.comp (f.prod chart)

private theorem combine_poly :
    ComputableInPolyTime (fun p : Option Bool × Option Bool => combine p.1 p.2) (encPair O O) O := by
  let sides := encPair O O
  let withLo := encPair sides B
  let result := (optionSome B).comp (bool_or' (fst withLo B).snd' (snd withLo B))
  let haveLo := optionElimWithInput (body := fun (p : (Option Bool × Option Bool) × Bool) b => some (p.2 || b))
    (fst sides B).snd' (const none) result
  have both : ComputableInPolyTime (fun p : Option Bool × Option Bool =>
      p.1.elim none (fun a => p.2.elim none (fun b => some (a || b)))) sides O :=
    optionElimWithInput (body := fun (p : Option Bool × Option Bool) a =>
      p.2.elim none (fun b => some (a || b))) (fst O O) (const none) haveLo
  exact both.of_enc_eq (fun ⟨lo,hi⟩ => by cases lo <;> cases hi <;> rfl)

attribute [local irreducible] child combine compact recorded CNF.distinctVars in
theorem search_poly : ComputableInPolyTime search C O := by
  let base := encPair C IS
  let input := encPair base N
  let lo := child_poly.comp ((fst base N).prod ((snd base N).prod (const (encOut := B) false)))
  let hi := child_poly.comp ((fst base N).prod ((snd base N).prod (const (encOut := B) true)))
  have offer : ComputableInPolyTime (fun p : (Rows × List Occurrence) × Nat => attempt p.1.1 p.1.2 p.2)
      input O := combine_poly.comp (lo.prod hi)
  let roots := (CNF.computableInPolyTime_distinctVars N).comp (fst C IS)
  exact (findSome_poly (offer := fun (p : Rows × List Occurrence) u => attempt p.1 p.2 u)
    roots offer).comp (id'.prod (compact_poly.comp recorded_poly))

theorem run_poly : ComputableInPolyTime run C O :=
  narrow_poly.ite (search_poly.comp SameScopeTrim.BinaryClosure.ClosedHorn.ready_poly) (const none)

attribute [local irreducible] ConditionalHornPairs.solve run in
theorem solve_poly : ComputableInPolyTime solve C O :=
  (optionElimWithInput (body := fun (_ : Rows) b => some b) ConditionalHornPairs.solve_poly run_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by
      unfold solve
      cases ConditionalHornPairs.solve f <;> rfl)

#print axioms compact_poly
#print axioms advance_poly
#print axioms search_poly
#print axioms run_poly
#print axioms solve_poly

end TwoPins
end CanonicalResidual.ConditionalHornPairs
