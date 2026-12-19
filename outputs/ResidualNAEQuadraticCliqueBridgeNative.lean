import ResidualNAEQuadraticCliqueBridgeEntry
import ResidualNAEQuadraticCliqueGaugeComponentsNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring (linked_check_poly)

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev T := encPair W B
private abbrev Ts := encList T
private abbrev E := encEnergy
private abbrev O := encOption B

private theorem without_poly : ComputableInPolyTime (fun p : List Key × Key => without p.1 p.2)
    (encPair Ks K) Ks := by
  let D := encPair Ks K
  let equal := beq (snd D K) (fst D K).snd'
  exact filterWithInput (test := fun (p : List Key × Key) k => k != p.2) (fst Ks K) (bool_not.comp equal)

theorem detachable_poly : ComputableInPolyTime (fun p : List Key × Key => detachable p.1 p.2)
    (encPair Ks K) B := bool_not.comp (linked_check_poly.comp (without_poly.prod (snd Ks K)))

private theorem mark_poly : ComputableInPolyTime mark Ws Ts := by
  let D := encPair Ks Ws
  let r := snd D W
  let tag := detachable_poly.comp ((fst D W).fst'.prod r.fst')
  have emit := mapWithInput (f := fun (p : List Key × List Coupling) (r : Coupling) =>
    (r,detachable p.1 r.1)) (snd Ks Ws) (r.prod tag)
  exact emit.comp ((map (fst K I)).prod id')

private theorem selected_poly (tag : Bool) : ComputableInPolyTime (selected tag) Ts Ws := by
  let check := beq (snd W B) (const tag)
  exact (map (fst W B)).comp (filter check)

theorem strip_poly : ComputableInPolyTime strip E E := by
  let labels := (fst I Ws).prod (mark_poly.comp (snd I Ws))
  let removed := (selected_poly true).comp (snd I Ts)
  let rest := (selected_poly false).comp (snd I Ts)
  let cost := intBin_sub' (fst I Ts) (Budget.floor_poly.comp removed)
  exact (cost.prod rest).comp labels

attribute [local irreducible] ComponentMinimum.fastCanonical

theorem fast_poly : ComputableInPolyTime (fun p : Nat × Energy => fast p.1 p.2) (encPair U E) O := by
  have slim : ComputableInPolyTime (fun e : Energy => strip (Budget.normalize e)) E E :=
    strip_poly.comp normalize_poly
  exact ComponentMinimum.fast_canonical_poly.comp ((fst U E).prod (slim.comp (snd U E)))

private theorem fallback_poly : ComputableInPolyTime (fun p : Nat × Energy => fallback p.1 p.2) (encPair U E) O := by
  let P := encPair U E
  let e := snd U E
  have raw := optionElimWithInput (body := fun (_ : Nat × Energy) b => some b)
    ComponentMinimum.fast_poly ((Recover.run_poly 1).comp e) ((optionSome B).comp (snd P B))
  exact raw.of_enc_eq (fun p => by cases h : ComponentMinimum.fast p.1 p.2 <;> simp [fallback,h])

theorem run_poly : ComputableInPolyTime (fun p : Nat × Energy => run p.1 p.2) (encPair U E) O := by
  let P := encPair U E
  have raw := optionElimWithInput (body := fun (_ : Nat × Energy) b => some b)
    fast_poly fallback_poly ((optionSome B).comp (snd P B))
  exact raw.of_enc_eq (fun p => by cases h : fast p.1 p.2 <;> simp [run,h])

theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let inView := ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have raw := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e)
    compile_poly (const none) (run_poly.comp inView)
  exact raw.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms detachable_poly
#print axioms strip_poly
#print axioms fast_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Bridge
