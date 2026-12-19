import ResidualColourDomainPairs
import ResidualColourDominatedSearchNative

namespace CanonicalResidual.ColourApexFold.ColourDomain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev T := encList E
private abbrev Q := encPair H T
private abbrev R := encPair Q E
private abbrev L := encPair B T
private abbrev O := encOption B
private abbrev I := BinaryMenus.encInput

set_option maxHeartbeats 1250000

theorem colours_poly : ComputableInPolyTime (fun p : Table × Nat => colours p.1 p.2) (encPair T N) V := by
  let pair := (fst (encPair T N) N).snd'.prod (snd (encPair T N) N)
  let check := contains (fst (encPair T N) N).fst' pair
  exact filterWithInput (test := fun (p : Table × Nat) c => p.1.contains (p.2,c))
    (const (encOut := V) palette) check

private theorem menu_poly : ComputableInPolyTime (fun p : Table × Nat => menu p.1 p.2) (encPair T N) E := by
  let first := listHeadDWithInput colours_poly (const (encOut := N) 0)
  let second := listHeadDWithInput ((listTail N).comp colours_poly) first
  exact (first.prod second).of_enc_eq (fun p => by
    symm
    change encPair N N ((colours p.1 p.2).headD 0,(colours p.1 p.2).tail.headD ((colours p.1 p.2).headD 0)) =
      encPair N N (menu p.1 p.2)
    cases h : colours p.1 p.2 with
    | nil => simp [menu,h]
    | cons hd tl => cases tl <;> simp [menu,h])

attribute [local irreducible] colours in
private theorem empty_domain_poly : ComputableInPolyTime emptyDomain Q B := by
  let domain := colours_poly.comp ((fst Q N).snd'.prod (snd Q N))
  exact anyWithInput (test := fun (q : State) v => (colours q.2 v).isEmpty)
    (fst H T).fst' ((listIsEmpty' N).comp domain)

attribute [local irreducible] colours in
private theorem narrow_poly : ComputableInPolyTime narrow Q V := by
  let domain := colours_poly.comp ((fst Q N).snd'.prod (snd Q N))
  let count := length_list_binary' domain
  exact filterWithInput (test := fun (q : State) v => (colours q.2 v).length ≤ 2)
    (fst H T).fst' (binary_le' count (const (encOut := N) 2))

attribute [local irreducible] menu narrow in
theorem binary_poly : ComputableInPolyTime binary Q I := by
  let q := fst Q V
  let vs := snd Q V
  let restricted := induce_poly.comp (q.fst'.prod vs)
  let pick := (fst (encPair Q V) N).fst'.snd'.prod (snd (encPair Q V) N)
  let table := mapWithInput (f := fun (p : State × List Nat) v => (v,menu p.1.2 v))
    vs ((snd (encPair Q V) N).prod (menu_poly.comp pick))
  exact (restricted.prod table).comp ((id' (encIn := Q)).prod narrow_poly)

attribute [local irreducible] binary emptyDomain BinaryMenus.solve in
theorem inspect_poly : ComputableInPolyTime inspect Q O := by
  let sub := snd Q I
  let all := beq (length_list_binary' sub.fst'.fst') (length_list_binary' (fst Q I).fst'.fst')
  let classify := (BinaryMenus.solve_poly.comp sub).ite
    (all.ite (const (encOut := O) (some true)) (const (encOut := O) none))
    (const (encOut := O) (some false))
  exact empty_domain_poly.ite (const (encOut := O) (some false))
    (classify.comp ((id' (encIn := Q)).prod binary_poly))

theorem initialise_poly : ComputableInPolyTime initialise H T := by
  let row := snd H N
  let choices := const (encIn := encPair H N) (encOut := V) palette
  let offer := mapWithInput (f := fun (p : Graph × Nat) c => (p.2,c)) choices
    ((fst (encPair H N) N).snd'.prod (snd (encPair H N) N))
  exact flatMapWithInput (f := fun (_ : Graph) v => palette.map (v,·)) (fst V (encList E)) offer

theorem pin_poly : ComputableInPolyTime (fun p : Table × Edge => pin p.1 p.2) (encPair T E) T := by
  let a := (fst (encPair T E) E).snd'
  let b := snd (encPair T E) E
  exact filterWithInput (test := fun (p : Table × Edge) r => r.1 != p.2.1 || r.2 == p.2.2)
    (fst T E) (bool_or' (bool_not.comp (beq b.fst' a.fst')) (beq b.snd' a.snd'))

attribute [local irreducible] colours in
private theorem singles_poly : ComputableInPolyTime singles Q T := by
  let q := fst Q E
  let p := snd Q E
  let domain := colours_poly.comp (q.snd'.prod p.fst')
  let singleton := cons' p.snd' (const (encOut := V) [])
  let check := bool_and' (contains q.fst'.fst' p.fst') (beq domain singleton)
  exact filterWithInput (test := fun (q : State) p => q.1.1.contains p.1 && colours q.2 p.1 == [p.2])
    (snd H T) check

private theorem adjacent_single_poly :
    ComputableInPolyTime (fun p : State × Edge => adjacentSingle p.1.1 p.1.2 p.2) R B := by
  let fixed := fst R E
  let r := fixed.snd'
  let p := snd R E
  let same := beq p.snd' r.snd'
  let near := adjacent_poly.comp (fixed.fst'.fst'.prod (p.fst'.prod r.fst'))
  let check : ComputableInPolyTime
      (fun x : (State × Edge) × Edge => x.2.2 == x.1.2.2 && adjacent x.1.1.1 x.2.1 x.1.2.1)
      (encPair R E) B := bool_and' same near
  exact anyWithInput (test := fun (q : State × Edge) p => p.2 == q.2.2 && adjacent q.1.1 p.1 q.2.1)
    ((fst Q E).snd') check

attribute [local irreducible] singles adjacentSingle in
theorem force_poly : ComputableInPolyTime force Q T := by
  let inp := fst (encPair Q T) E
  let q := inp.fst'
  let r := snd (encPair Q T) E
  let check := bool_not.comp (adjacent_single_poly.comp ((q.fst'.prod inp.snd').prod r))
  let keep := filterWithInput (test := fun (p : State × Table) r => !adjacentSingle p.1.1 p.2 r)
    (fst Q T).snd' check
  exact keep.comp ((id' (encIn := Q)).prod singles_poly)

private theorem close_poly {step : State → Table} (stepPoly : ComputableInPolyTime step Q T)
    (sub : ∀ q,(step q).Sublist q.2) :
    ComputableInPolyTime (fun q : State => close (fun t => step (q.1,t)) q.2) Q T := by
  let p := fst H L
  let s := snd H L
  let next := stepPoly.comp (p.prod s.snd')
  let size := length_list_binary' next
  let last := length_list_binary' s.snd'
  let tickPoly : ComputableInPolyTime (fun p : Graph × Loop => tick (fun t => step (p.1,t)) p.2)
      (encPair H L) L := s.fst'.ite ((bool_not.comp (beq size last)).prod next) s
  let init := (const (encOut := B) true).prod (snd H T)
  let fuel := unary_add' ((length_list E).comp (snd H T)) (const (encOut := encUnary) 1)
  have bound (q : State) (s : Loop) (inside : s.2.Sublist q.2) :
      (L s).length ≤ (L (true,q.2)).length := by
    cases h : s.1 <;> simpa [length_encPair,h] using length_encList_sublist E inside
  let result := (iterateWith_spec (step := fun g s => tick (fun t => step (g,t)) s)
    (fst H T) fuel init tickPoly (fun q _ s => s.2.Sublist q.2) (fun _ => List.Sublist.refl _)
    (fun q _ s _ before => (tick_sublist (fun t => sub (q.1,t)) s).trans before)
    (size := fun q => (L (true,q.2)).length) init.polyBounded_length (fun _ _ _ _ h => bound _ _ h)).1
  exact (snd B T).comp result

theorem forced_poly : ComputableInPolyTime forced Q T := close_poly force_poly force_sublist

attribute [local irreducible] inspect forced pin in
theorem probe_poly : ComputableInPolyTime (fun p : State × Edge => probe p.1 p.2) R B := by
  let q := fst Q E
  let pinRow := pin_poly.comp (q.snd'.prod (snd Q E))
  let closed := forced_poly.comp (q.fst'.prod pinRow)
  let verdict := inspect_poly.comp (q.fst'.prod closed)
  exact bool_not.comp (beq verdict (const (encOut := O) (some false)))

attribute [local irreducible] inspect forced probe in
theorem tighten_poly : ComputableInPolyTime tighten Q T := by
  let q := fst Q T
  let t := snd Q T
  let query := q.fst'.prod t
  let done := optionIsSome (inspect_poly.comp query)
  let input := fst (encPair Q T) E
  let args := (input.fst'.fst'.prod input.snd').prod (snd (encPair Q T) E)
  let filtered := filterWithInput (test := fun (p : State × Table) r => probe (p.1.1,p.2) r)
    t (probe_poly.comp args)
  exact ((done.ite t filtered).comp ((id' (encIn := Q)).prod forced_poly)).of_enc_eq
    (fun q => by simp only [tighten,tightenWith,probe,Function.comp_apply])

theorem close_probes_poly : ComputableInPolyTime closeProbes Q T :=
  close_poly tighten_poly tighten_sublist

attribute [local irreducible] inspect closeProbes in
theorem decide_state_poly : ComputableInPolyTime decideState Q O :=
  (inspect_poly.comp ((fst H T).prod close_probes_poly)).of_enc_eq
    (fun q => by simp only [decideState,decideStateWith,closeProbes,Function.comp_apply])

private theorem phase_colour_poly : ComputableInPolyTime
    (fun same => (TwoPortProjection.phaseColour same).val) B N :=
  ((id' (encIn := B)).ite (const (encOut := N) 0) (const (encOut := N) 1)).of_enc_eq
    (fun b => by cases b <;> rfl)

attribute [local irreducible] pin TwoPortProjection.phaseColour in
private theorem seeded_poly :
    ComputableInPolyTime (fun p : (Table × Edge) × Bool => seeded p.1.1 p.1.2 p.2)
      (encPair (encPair T E) B) T := by
  let t := fst (encPair T E) B
  let e := t.snd'
  let first := pin_poly.comp (t.fst'.prod (e.fst'.prod (const (encOut := N) 0)))
  let c := phase_colour_poly.comp (snd (encPair T E) B)
  exact pin_poly.comp (first.prod (e.snd'.prod c))

attribute [local irreducible] seeded decideState in
private theorem at_phase_poly :
    ComputableInPolyTime (fun p : (State × Edge) × Bool => atPhase p.1.1 p.1.2 p.2)
      (encPair R B) O := by
  let p := fst R B
  let q := p.fst'
  let seed := seeded_poly.comp ((q.snd'.prod p.snd').prod (snd R B))
  exact decide_state_poly.comp (q.fst'.prod seed)

private theorem combine_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => combine p.1 p.2)
    (encPair O O) O := by
  let a := fst O O
  let b := snd O O
  let yes := const (encIn := encPair O O) (encOut := O) (some true)
  let no := const (encIn := encPair O O) (encOut := O) (some false)
  exact (bool_or' (beq a yes) (beq b yes)).ite yes
    ((bool_and' (beq a no) (beq b no)).ite no (const (encOut := O) none))

attribute [local irreducible] combine atPhase in
theorem at_pair_poly : ComputableInPolyTime (fun p : State × Edge => atPair p.1 p.2) R O := by
  let a := at_phase_poly.comp ((id' (encIn := R)).prod (const (encOut := B) true))
  let b := at_phase_poly.comp ((id' (encIn := R)).prod (const (encOut := B) false))
  exact combine_poly.comp (a.prod b)

attribute [local irreducible] atPair TileScan.orderedCuts in
theorem scan_poly : ComputableInPolyTime scan Q O :=
  findSome_poly (offer := atPair) (TileScan.orderedCuts_polytime.comp (fst H T)) at_pair_poly

attribute [local irreducible] initialise decideState scan in
theorem solve_graph_poly : ComputableInPolyTime solveGraph H O := by
  let entry := (id' (encIn := H)).prod initialise_poly
  let choose := optionElimWithInput (body := fun (_ : State) b => some b) decide_state_poly scan_poly
    ((optionSome B).comp (snd Q B))
  exact (choose.comp entry).of_enc_eq (fun g => by
    cases first : decideState (g,initialise g) <;> simp [solveGraph,first])

def solveCNF (f : CNF Nat) : Option Bool := solveGraph (OrientationFeedback.compile f)

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} (found : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_graph_poly.comp OrientationFeedback.compile_poly

def scanReduced (s : Option Graph) : Option Bool :=
  (SequentialPeel.classify s).orElse fun _ => s.bind solveGraph

theorem scan_reduced_exact {s : Option Graph} {b : Bool} (found : scanReduced s = some b) :
    b = true ↔ PairQuotient.Feasible s := by
  cases first : SequentialPeel.classify s with
  | none =>
    cases s with
    | none => simp [scanReduced,first] at found
    | some g =>
      exact solve_graph_exact (by simpa [scanReduced,first] using found)
  | some known =>
    have same : known = b := by simpa [scanReduced,first] using found
    subst known
    exact SequentialPeel.classify_exact first

private theorem prefer_poly {α : Type} {enc : α ↪ List Bool} {f h : α → Option Bool}
    (a : ComputableInPolyTime f enc O) (b : ComputableInPolyTime h enc O) :
    ComputableInPolyTime (fun x => (f x).orElse fun _ => h x) enc O :=
  (optionElimWithInput (body := fun (_ : α) value => some value) a b
    ((optionSome B).comp (snd enc B))).of_enc_eq
      (fun x => by cases f x <;> rfl)

private theorem bind_graph_poly :
    ComputableInPolyTime (fun s : Option Graph => s.bind solveGraph) (encOption H) O :=
  (optionElimWithInput (body := fun (_ : Option Graph) g => solveGraph g) (id' (encIn := encOption H))
    (const (encOut := O) none) (solve_graph_poly.comp (snd (encOption H) H))).of_enc_eq
      (fun s => by cases s <;> rfl)

theorem scan_reduced_poly : ComputableInPolyTime scanReduced (encOption H) O :=
  prefer_poly SequentialPeel.classify_poly bind_graph_poly

def afterPeel (cap : Nat) (f : CNF Nat) : Option Bool :=
  scanReduced (DominatedPorts.reduceCNF cap f)

theorem after_peel_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : afterPeel cap f = some b) :
    b = true ↔ f.Satisfiable := (scan_reduced_exact found).trans (DominatedPorts.reduce_cnf_exact cap f)

def portfolioCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (afterPeel cap f).orElse fun _ => solveCNF f

theorem portfolio_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : portfolioCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : afterPeel cap f with
  | none => exact solve_cnf_exact (by simpa [portfolioCNF,first] using found)
  | some before =>
    have same : before = b := by simpa [portfolioCNF,first] using found
    subst before
    exact after_peel_exact first

theorem portfolio_poly (cap : Nat) : ComputableInPolyTime (portfolioCNF cap) encCNF O :=
  prefer_poly (scan_reduced_poly.comp (DominatedPorts.reduce_cnf_poly cap)) solve_cnf_poly

theorem portfolio_preserves_prior {cap : Nat} {f : CNF Nat} {b : Bool}
    (earlier : DominatedPorts.solveCNF cap f = some b) : portfolioCNF cap f = some b := by
  have preferred : afterPeel cap f = some b := by
    have first : SequentialPeel.classify (DominatedPorts.reduceCNF cap f) = some b := earlier
    simp [afterPeel,scanReduced,first]
  simp [portfolioCNF,preferred]

theorem portfolio_preserves_probes {cap : Nat} {f : CNF Nat} {b : Bool}
    (direct : solveCNF f = some b) : portfolioCNF cap f = some b := by
  cases preferred : afterPeel cap f with
  | none => simp [portfolioCNF,preferred,direct]
  | some before =>
    have same : before = b := Bool.eq_iff_iff.mpr ((after_peel_exact preferred).trans (solve_cnf_exact direct).symm)
    simp [portfolioCNF,preferred,same]

end CanonicalResidual.ColourApexFold.ColourDomain
