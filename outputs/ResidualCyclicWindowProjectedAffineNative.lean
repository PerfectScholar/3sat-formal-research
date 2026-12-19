import ResidualCyclicWindowProjectedAffine
import ResidualScopeAffineFeedbackNative
import ResidualSameScopeBinaryClosureNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopeConsistency (Tables Word Models mass)
open SameScopeTrim (Table words)
open ScopeAffineFeedback (projectFor projectFor_poly testWord testWord_poly trimWith trimWith_poly)
open SameScopeTrim.BinaryClosure (wordFits wordFits_poly)
open PhaseJoin.AffineRows (encSystem)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev T := encPair Ns Ws
private abbrev Ts := encList T
private abbrev G := encSystem
private abbrev O := encOption B
private abbrev Q := encPair G T

theorem guide_poly : ComputableInPolyTime guide Ts G :=
  ScopeAffineSamples.board_poly.comp ScopeAffineSamples.pairSamples_poly

attribute [local irreducible] guide trimWith in
theorem step_poly : ComputableInPolyTime step Ts Ts := by
  have prepare : ComputableInPolyTime (fun ts : Tables => (ts,guide ts)) Ts (encPair Ts G) :=
    (id' (encIn := Ts)).prod guide_poly
  have pass : ComputableInPolyTime (fun p : Tables × XORSAT.System => p.1.map (trimWith p.1 p.2))
      (encPair Ts G) Ts :=
    mapWithInput (encA := T) (encB := T)
      (f := fun (p : Tables × XORSAT.System) t => trimWith p.1 p.2 t)
      (fst Ts G) trimWith_poly
  unfold step
  exact pass.comp prepare

private theorem mass_poly : ComputableInPolyTime mass Ts encUnary :=
  (length_list W).comp (flatMapWithInput (f := fun (_ : Tables) (t : Table) => t.2) id' (snd Ts T).snd')

private theorem step_bits (ts : Tables) : (Ts (step ts)).length ≤ (Ts ts).length := by
  unfold step
  apply length_encList_map_le
  intro t _
  have trimmed : (trimWith ts (guide ts) t).2.Sublist t.2 := List.filter_sublist
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add_left (length_encList_sublist W trimmed) _

theorem close_poly : ComputableInPolyTime close Ts Ts :=
  (iterate_spec mass_poly id' step_poly (fun (ts : Tables) _ us => (Ts us).length ≤ (Ts ts).length)
    (fun _ => le_rfl) (fun _ _ us _ h => (step_bits us).trans h)
    PolyBounded.self (fun _ _ _ _ h => h)).1

private theorem covered_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Table =>
      words.all fun w => wordFits p.2 w || !(testWord (projectFor p.1 p.2) p.2 w)) Q B := by
  let word := snd Q W
  let top := fst Q W
  let already := wordFits_poly.comp (top.snd'.prod word)
  let accepts := testWord_poly
  let filterWords := allWithInput (encIn := Q)
    (test := fun (p : XORSAT.System × Table) w => wordFits p.2 w || !(testWord p.1 p.2 w))
    (const words) (bool_or' already (bool_not.comp accepts))
  exact filterWords.comp (projectFor_poly.prod (snd G T))

attribute [local irreducible] projectFor testWord wordFits in
theorem covers_poly : ComputableInPolyTime (fun p : XORSAT.System × Tables => covers p.1 p.2)
    (encPair G Ts) B := by
  let job := encPair G Ts
  let request := (fst job T).fst'.prod (snd job T)
  have each : ComputableInPolyTime
      (fun p : (XORSAT.System × Tables) × Table =>
        words.all fun w => wordFits p.2 w || !(testWord (projectFor p.1.1 p.2) p.2 w))
      (encPair job T) B := covered_poly.comp request
  unfold covers
  exact allWithInput (encIn := job) (encA := T)
    (test := fun (p : XORSAT.System × Tables) (t : Table) =>
      words.all fun w => wordFits t w || !(testWord (projectFor p.1 t) t w)) (snd G Ts) each

attribute [local irreducible] covers in
theorem finish_poly : ComputableInPolyTime (fun q : XORSAT.System × Tables => finish q.1 q.2)
    (encPair G Ts) O :=
  (XORSAT.computableInPolyTime_solve.comp (fst G Ts)).ite
    (covers_poly.ite (const (some true)) (const none)) (const (some false))

attribute [local irreducible] finish guide close in
theorem solveTables_poly : ComputableInPolyTime solveTables Ts O :=
  (finish_poly.comp (guide_poly.prod id')).comp close_poly

#print axioms step_poly
#print axioms close_poly
#print axioms covers_poly
#print axioms solveTables_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine
