import ResidualColourNeighbourhoodThird
import ResidualProbeSharedSeedPairBipartiteNative
import ResidualColourHighGirthAlterationWitness

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodThird

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge shadows shadows_poly adjacent_iff)
open ColourApexFold.DegreePaddingTemplate (span adj_cross graph_scope short_cycle_free min_degree)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite coloring_poly)

set_option maxRecDepth 18500
set_option maxHeartbeats 970000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev H := encPair V L
private abbrev Z := encPair L V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF

theorem accepts_set_poly : ComputableInPolyTime (fun p : List Edge × List Nat => acceptsSet p.1 p.2) Z B := by
  let z := fst Z E
  let e := snd Z E
  let left := contains z.snd' e.fst'
  let right := contains z.snd' e.snd'
  let apart := bool_not.comp (bool_and' left right)
  let keep := bool_and' (bool_not.comp left) (bool_not.comp right)
  have independent := allWithInput
    (test := fun (p : List Edge × List Nat) (e : Edge) => !(p.2.contains e.1 && p.2.contains e.2)) (fst L V) apart
  have exterior : ComputableInPolyTime (fun p : List Edge × List Nat => outside p.1 p.2) Z L :=
    filterWithInput (test := fun (p : List Edge × List Nat) (e : Edge) => !p.2.contains e.1 && !p.2.contains e.2)
      (fst L V) keep
  exact independent.ite (TwoSAT.computableInPolyTime_solve.comp (coloring_poly.comp exterior)) (const false)

theorem root_candidates_poly : ComputableInPolyTime rootCandidates H (encList V) := by
  let g := fst H N
  let v := snd H N
  have allRoots := mapWithInput (f := fun (g : ColourGraph) v => shadows g v) (fst V L)
    (shadows_poly.comp (g.prod v))
  have nonempty := filter (bool_not.comp (listIsEmpty' N))
  exact (AutarkyProfile.dedup_poly V).comp (nonempty.comp allRoots)

theorem guard_poly : ComputableInPolyTime guard H B := by
  have emptySet := accepts_set_poly.comp ((snd V L).prod (const (encOut := V) []))
  let g := fst H V
  let third := snd H V
  have rooted := accepts_set_poly.comp (g.snd'.prod third)
  have someRoot := anyWithInput (test := fun (g : ColourGraph) third => acceptsSet g.2 third)
    root_candidates_poly rooted
  exact emptySet.ite (const true) someRoot

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O :=
  guard_poly.ite (const (some true)) (Saturation.solve_graph_poly cap)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly cap).comp (snd C H))).of_enc_eq
    (fun f => by unfold solveCNF; simp only [Function.comp_apply]; cases readColourGraph (paritySource f) <;> rfl)

private def complete (cap : Nat) (fallback : CNF Nat → Bool) (f : CNF Nat) : Bool :=
  match solveCNF cap f with
  | none => fallback f
  | some decided => decided

/-- Only the inputs still undecided by the guarded entry need a complete fallback. -/
theorem P_eq_NP_if_decides_remaining (cap : Nat) (fallback : CNF Nat → Bool)
    (time : ComputableInPolyTime fallback C B)
    (exact : ∀ f, RawClosedDefectInput f → solveCNF cap f = none → (fallback f = true ↔ f.Satisfiable))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_raw_closed_defect_solver (complete cap fallback) _ _ enc
  · refine (optionElimWithInput (body := fun (_ : CNF Nat) b => b) (solve_cnf_poly cap) time (snd C B)).of_enc_eq ?_
    intro f
    unfold complete
    cases solveCNF cap f <;> rfl
  · intro f legal
    cases run : solveCNF cap f with
    | none => simpa [complete,run] using exact f legal run
    | some b => simpa [complete,run] using solve_cnf_exact cap run

private abbrev template := ColourApexFold.DegreePaddingTemplate.graph

private theorem template_incident (cap : Nat) : Incident (template (cap+3)) := by
  intro u used
  have lower := min_degree (cap+3) u used
  have existsNeighbour : neighbours (template (cap+3)) u ≠ [] := by
    intro equal
    rw [equal,List.length_nil] at lower
    omega
  obtain ⟨v,seen⟩ := List.exists_mem_of_ne_nil _ existsNeighbour
  rcases adjacent_iff.mp (mem_neighbours.mp seen).2.2 with left | right
  · exact ⟨(u,v),left,Or.inl rfl⟩
  · exact ⟨(v,u),right,Or.inr rfl⟩

theorem decides_old_bipartite_examples (cap : Nat) :
    Saturation.solveCNF cap (unresolvedExample cap) = none ∧
      solveCNF cap (unresolvedExample cap) = some true := by
  refine ⟨unresolved_example_pending cap,?_⟩
  have read : readColourGraph (paritySource (unresolvedExample cap)) = some (template (cap+3)) := by
    have names : (template (cap+3)).1.Nodup := List.nodup_range
    unfold unresolvedExample
    rw [raw_colour_source_exact (template_incident cap),
      read_colour_recovers (graph_scope _) (short_cycle_free (cap+3)).noLoop,List.dedup_eq_self.mpr names]
  have pass : guard (template (cap+3)) = true := by
    apply (guard_iff _).mpr
    refine Or.inl ⟨fun v => decide (v < span (cap+3)),?_⟩
    intro e live
    rcases adj_cross (adjacent_iff.mpr (Or.inl live)) with ⟨left,right⟩ | ⟨right,left⟩ <;>
      simp [left,right,Nat.not_lt_of_ge]
  simp [solveCNF,read,solveGraph,pass]

private def pentagon : ColourGraph := ([0,1,2,3,4],[(0,1),(1,2),(2,3),(3,4),(4,0)])

theorem pentagon_uses_third_colour :
    acceptsSet pentagon.2 [] = false ∧ acceptsSet pentagon.2 (shadows pentagon 0) = true := by
  decide +kernel

theorem pentagon_raw_decides (cap : Nat) : solveCNF cap (rawColourQuery pentagon) = some true := by
  have covered : ColourApexFold.SquareParityPadding.Scoped pentagon := by
    intro e used
    have checked : pentagon.2.all (fun e => pentagon.1.contains e.1 && pentagon.1.contains e.2) = true := by decide
    simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp checked e used
  have loopless : ColourApexFold.SquareParityPadding.Loopless pentagon := by
    intro e used
    have checked : pentagon.2.all (fun e => e.1 != e.2) = true := by decide
    exact bne_iff_ne.mp (List.all_eq_true.mp checked e used)
  have incident : Incident pentagon := by
    intro v used
    have checked : pentagon.1.all (fun v => pentagon.2.any (fun e => e.1 == v || e.2 == v)) = true := by decide
    obtain ⟨e,live,seen⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked v used)
    exact ⟨e,live,by simpa only [Bool.or_eq_true,beq_iff_eq] using seen⟩
  have names : pentagon.1.dedup = pentagon.1 := by decide
  have read : readColourGraph (paritySource (rawColourQuery pentagon)) = some pentagon := by
    rw [raw_colour_source_exact incident,read_colour_recovers covered loopless,names]
  have pass : guard pentagon = true := (guard_iff _).mpr (Or.inr ⟨0,by decide,pentagon_uses_third_colour.2⟩)
  simp [solveCNF,read,solveGraph,pass]

private def secondPentagon : List Edge := pentagon.2.map (fun e => (e.1+5,e.2+5))

private def twoPentagons : ColourGraph :=
  (pentagon.1 ++ pentagon.1.map (·+5),pentagon.2 ++ secondPentagon)

private def pentagonPaint (v : Nat) : Fin 3 := ([1,2,1,0,2] : List (Fin 3)).getD (v % 5) 0

theorem two_pentagons_escape_guard : ColourApexFold.Colourable twoPentagons 3 ∧
    guard twoPentagons = false := by
  constructor
  · refine ⟨pentagonPaint,?_⟩
    have allEdges : twoPentagons.2.all (fun e => pentagonPaint e.1 != pentagonPaint e.2) = true := by decide
    have differs (e : Edge) (used : e ∈ twoPentagons.2) : pentagonPaint e.1 ≠ pentagonPaint e.2 :=
      bne_iff_ne.mp (List.all_eq_true.mp allEdges e used)
    intro u _ v _ link
    rcases adjacent_iff.mp link with left | right
    · exact differs (u,v) left
    · exact (differs (v,u) right).symm
  · have oddFirst : ¬ Bipartite pentagon.2 := fun bi =>
      Bool.false_ne_true (pentagon_uses_third_colour.1.symm.trans ((accepts_empty_iff _).mpr bi))
    have oddSecond : ¬ Bipartite secondPentagon := by
      rintro ⟨side,different⟩
      apply oddFirst
      exact ⟨fun v => side (v+5),fun e used => different _ (List.mem_map_of_mem used)⟩
    refine guard_blocked_by_two (fun _ used => List.mem_append_left _ used) oddFirst oddSecond ?_
    let kept (v : Nat) := outside twoPentagons.2 (shadows twoPentagons v)
    have checked : twoPentagons.1.all (fun v => pentagon.2.all (kept v).contains ||
        secondPentagon.all (kept v).contains) = true := by decide
    intro v used
    have one := Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked v used)
    exact one.imp (fun hit _ live => List.contains_iff_mem.mp (List.all_eq_true.mp hit _ live))
      (fun hit _ live => List.contains_iff_mem.mp (List.all_eq_true.mp hit _ live))

theorem exists_unsat_still_pending (cap : Nat) : ∃ f : CNF Nat,
    (∀ r ∈ f, r.length ≤ 3) ∧ ¬ f.Satisfiable ∧ solveCNF cap f = none := by
  obtain ⟨f,width,negative,old⟩ := CanonicalResidual.HighGirthAlteration.exists_unsat_pending cap
  exact ⟨f,width,negative,undecided_unsat_preserved cap negative old⟩

#print axioms accepts_set_iff_colour_class
#print axioms candidates_are_distinct_and_bounded
#print axioms same_neighbourhood_shares_candidate
#print axioms split_query_rows
#print axioms guard_iff
#print axioms guard_blocked_by_two
#print axioms solve_cnf_exact
#print axioms keeps_prior_cnf
#print axioms accepts_set_poly
#print axioms root_candidates_poly
#print axioms guard_poly
#print axioms solve_cnf_poly
#print axioms P_eq_NP_if_decides_remaining
#print axioms decides_old_bipartite_examples
#print axioms pentagon_uses_third_colour
#print axioms pentagon_raw_decides
#print axioms two_pentagons_escape_guard
#print axioms exists_unsat_still_pending

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodThird
