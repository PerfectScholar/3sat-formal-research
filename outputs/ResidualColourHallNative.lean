import ResidualColourHallSolve
import ResidualColourDomainBridge
import ResidualUniqueAutarky

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev T := encList E
private abbrev Q := encPair H T
private abbrev F := encPair T V
private abbrev D := encPair F N
private abbrev W := encPair F V
private abbrev O := encOption B

set_option maxHeartbeats 1050000

theorem neighbourhood_poly :
    ComputableInPolyTime (fun p : Graph × Nat => neighbourhood p.1 p.2) (encPair H N) V :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp shadows_poly

theorem offers_poly : ComputableInPolyTime (fun p : Frame × List Nat => offers p.1 p.2) W V := by
  let context := fst W N
  let u := snd W N
  let base := fst (encPair W N) N
  let c := snd (encPair W N) N
  let supported := contains base.fst'.fst'.fst' (base.snd'.prod c)
  let any := anyWithInput (test := fun (p : (Frame × List Nat) × Nat) c => p.1.1.1.contains (p.2,c))
    context.snd' supported
  exact filterWithInput (test := fun (p : Frame × List Nat) u => p.2.any fun c => p.1.1.contains (u,c))
    (fst F V).snd' any

attribute [local irreducible] offers in
theorem deficient_poly :
    ComputableInPolyTime (fun p : (Frame × Nat) × List Nat => deficient p.1.1 p.1.2 p.2)
      (encPair D V) B := by
  let input := fst D V
  let subset := snd D V
  let base := fst (encPair D V) N
  let colour := snd (encPair D V) N
  let allowed := allWithInput (test := fun (p : (Frame × Nat) × List Nat) c => p.1.1.1.contains (p.1.2,c))
    subset (contains base.fst'.fst'.fst' (base.fst'.snd'.prod colour))
  let available := offers_poly.comp (input.fst'.prod subset)
  let scarce := binary_lt' (length_list_binary' available) (length_list_binary' subset)
  exact bool_and' allowed scarce

attribute [local irreducible] neighbourhood deficient in
theorem removable_poly : ComputableInPolyTime (fun p : State × Nat => removable p.1 p.2) (encPair Q N) B := by
  let q := fst Q N
  let v := snd Q N
  let loop := adjacent_poly.comp (q.fst'.prod (v.prod v))
  let checked := anyWithInput (test := fun (p : Frame × Nat) cs => deficient p.1 p.2 cs)
    (const (encIn := D) (encOut := encList V) submenus) deficient_poly
  let ns := neighbourhood_poly.comp (q.fst'.prod v)
  exact bool_and' (bool_not.comp loop) (checked.comp ((q.snd'.prod ns).prod v))

attribute [local irreducible] removable in
theorem keep_poly : ComputableInPolyTime keep Q V :=
  filterWithInput (test := fun (q : State) v => !removable q v)
    (fst H T).fst' (bool_not.comp removable_poly)

attribute [local irreducible] keep in
theorem step_poly :
    ComputableInPolyTime (fun p : State × List Nat => step p.1 p.2) (encPair Q V) V :=
  let q := fst Q V
  let inside := induce_poly.comp (q.fst'.prod (snd Q V))
  keep_poly.comp (inside.prod q.snd')

theorem survivors_poly : ComputableInPolyTime survivors Q V := by
  let all := (fst H T).fst'
  let fuel := unary_add' ((length_list N).comp all) (const (encOut := encUnary) 1)
  exact (iterateWith_spec (step := step) (id' (encIn := Q)) fuel all step_poly
    (fun q _ live => live.Sublist q.1.1) (fun _ => List.Sublist.refl _)
    (fun q _ live _ h => (step_sublist q live).trans h)
    (size := fun q => (V q.1.1).length) all.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist N h)).1

attribute [local irreducible] survivors in
theorem reduce_poly : ComputableInPolyTime reduce Q Q :=
  (induce_poly.comp ((fst H T).prod survivors_poly)).prod (snd H T)

theorem trim_poly : ComputableInPolyTime trim Q Q := by
  let base := fst Q E
  let selected := filterWithInput (test := fun (q : State) row => q.1.1.contains row.1)
    (snd H T) (contains base.fst'.fst' (snd Q E).fst')
  exact (fst H T).prod selected

theorem shrink_poly : ComputableInPolyTime shrink Q Q := trim_poly.comp reduce_poly

theorem after_probes_poly : ComputableInPolyTime afterProbes Q O :=
  inspect_poly.comp (shrink_poly.comp ((fst H T).prod close_probes_poly))

theorem trial_poly : ComputableInPolyTime trial Q O :=
  after_probes_poly.comp (shrink_poly.comp ((fst H T).prod forced_poly))

private theorem phase_poly (same : Bool) :
    ComputableInPolyTime (fun p : State × Edge => atPhase p.1 p.2 same) (encPair Q E) O := by
  let q := fst Q E
  let e := snd Q E
  let first := pin_poly.comp (q.snd'.prod (e.fst'.prod (const (encOut := N) 0)))
  let c := const (encIn := encPair Q E) (encOut := N) (TwoPortProjection.phaseColour same).val
  let seeded := pin_poly.comp (first.prod (e.snd'.prod c))
  exact trial_poly.comp (q.fst'.prod seeded)

private theorem combine_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => combine p.1 p.2)
    (encPair O O) O := by
  let a := fst O O
  let b := snd O O
  let yes := const (encIn := encPair O O) (encOut := O) (some true)
  let no := const (encIn := encPair O O) (encOut := O) (some false)
  exact (bool_or' (beq a yes) (beq b yes)).ite yes
    ((bool_and' (beq a no) (beq b no)).ite no (const (encOut := O) none))

attribute [local irreducible] TileScan.orderedCuts in
theorem scan_poly : ComputableInPolyTime scan Q O :=
  findSome_poly (offer := atPair) (TileScan.orderedCuts_polytime.comp (fst H T))
    (combine_poly.comp ((phase_poly true).prod (phase_poly false)))

private theorem prefer_poly {α : Type} {enc : α ↪ List Bool} {f h : α → Option Bool}
    (a : ComputableInPolyTime f enc O) (b : ComputableInPolyTime h enc O) :
    ComputableInPolyTime (fun x => (f x).orElse fun _ => h x) enc O :=
  (optionElimWithInput (body := fun (_ : α) value => some value) a b
    ((optionSome B).comp (snd enc B))).of_enc_eq
      (fun x => by cases f x <;> rfl)

theorem solve_core_poly : ComputableInPolyTime solveCore H O :=
  (prefer_poly after_probes_poly scan_poly).comp ((id' (encIn := H)).prod initialise_poly)

theorem peel_graph_poly : ComputableInPolyTime peelGraph H H :=
  (fst H T).comp (reduce_poly.comp ((id' (encIn := H)).prod initialise_poly))

theorem solve_graph_poly : ComputableInPolyTime solveGraph H O :=
  solve_core_poly.comp peel_graph_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (solveGraph (OrientationFeedback.compile f)).orElse fun _ => ColourDomain.portfolioCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases branch : solveGraph (OrientationFeedback.compile f) with
  | none => exact portfolio_exact (by simpa [solveCNF,branch] using answer)
  | some found =>
    have eq : found = b := by simpa [solveCNF,branch] using answer
    subst found
    exact (solve_graph_exact branch).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF O :=
  prefer_poly (solve_graph_poly.comp OrientationFeedback.compile_poly) (portfolio_poly cap)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (earlier : ColourDomain.portfolioCNF cap f = some b) : solveCNF cap f = some b := by
  cases branch : solveGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,branch] using earlier
  | some known =>
    have sound := (solve_graph_exact branch).trans (OrientationFeedback.compile_exact f)
    have agrees : known = b := Bool.eq_iff_iff.mpr (sound.trans (portfolio_exact earlier).symm)
    simp [solveCNF,branch,agrees]

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
