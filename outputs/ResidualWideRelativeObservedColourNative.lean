import ResidualWideRelativeObservedColourHardness
import ResidualWideRelativeObservedColourPadding
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph)
open ColourApexFold.SquareParityPadding
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open RelativePositiveBoundary.Barrier.ReadyImage (mutex mutex_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair L Es
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev S := encPair XORSAT.encoding C
private abbrev T := encPair C (encList (encPair L (encPair C C)))

set_option maxHeartbeats 1500000

theorem code_poly (leaf : Bool) (c : Color) : ComputableInPolyTime (fun v => copy v leaf c) N N := by
  exact binary_add' (binary_add' (binary_mul' (const 6) id') (const (if leaf then 3 else 0)))
    (const c.val)

theorem side_poly (leaf : Bool) : ComputableInPolyTime (fun v => side v leaf) N L :=
  cons' (code_poly leaf 0) (cons' (code_poly leaf 1) (cons' (code_poly leaf 2) (const [])))

theorem roots_poly : ComputableInPolyTime roots G L :=
  cons' (const 0) ((map (binary_add' (id' (encIn := N)) (const 1))).comp (fst L Es))

theorem parts_poly : ComputableInPolyTime parts N L :=
  listAppend' (side_poly false) (side_poly true)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem links_poly : ComputableInPolyTime (fun p : Names × Names => links p.1 p.2) (encPair L L) Es := by
  let X := encPair L L
  let Y := encPair X N
  let pack := mapWithInput (f := fun (p : (Names × Names) × Nat) y => (p.2,y))
    (fst X N).snd' ((fst Y N).snd'.prod (snd Y N))
  exact flatMapWithInput (f := fun (p : Names × Names) x => p.2.map (x,·)) (fst L L) pack

theorem private_edges_poly : ComputableInPolyTime privateEdges N Es :=
  links_poly.comp ((side_poly false).prod (side_poly true))

theorem public_edges_poly : ComputableInPolyTime publicEdges E Es := by
  let raised := (side_poly false).comp (binary_add' (id' (encIn := N)) (const 1))
  exact links_poly.comp ((raised.comp (fst N N)).prod (raised.comp (snd N N)))

attribute [local irreducible] ComputableInPolyTime encPair encList roots parts privateEdges publicEdges in
theorem padded_poly : ComputableInPolyTime padded G G := by
  have d : ComputableInPolyTime (fun g : Graph => (roots g).flatMap parts) G L :=
    flatMapWithInput (f := fun (_ : Graph) v => parts v) roots_poly (parts_poly.comp (snd G N))
  have pe : ComputableInPolyTime (fun g : Graph => (roots g).flatMap privateEdges) G Es :=
    flatMapWithInput (f := fun (_ : Graph) v => privateEdges v) roots_poly
      (private_edges_poly.comp (snd G N))
  have ext : ComputableInPolyTime (fun g : Graph => g.2.flatMap publicEdges) G Es :=
    flatMapWithInput (f := fun (_ : Graph) e => publicEdges e) (snd L Es)
      (public_edges_poly.comp (snd G E))
  change ComputableInPolyTime (fun g : Graph =>
    (((roots g).flatMap parts).dedup,(roots g).flatMap privateEdges ++ g.2.flatMap publicEdges)) G G
  exact ((AutarkyProfile.dedup_poly N).comp d).prod (listAppend' pe ext)

theorem key_poly (c : Color) : ComputableInPolyTime (key · c) N N :=
  binary_add' (binary_mul' (const 3) id') (const c.val)

theorem scope_poly : ComputableInPolyTime scope N L :=
  cons' (key_poly 0) (cons' (key_poly 1) (cons' (key_poly 2) (const [])))

theorem equation_poly : ComputableInPolyTime equation N PhaseJoin.AffineRows.encEqn :=
  encAffineEquation_mk_polyTime N scope_poly (const true)

theorem local_part_poly : ComputableInPolyTime localPart G C :=
  flatMapWithInput (f := fun (_ : Graph) v => mutex (scope v)) (fst L Es)
    (mutex_poly.comp (scope_poly.comp (snd G N)))

theorem edge_part_poly : ComputableInPolyTime edgePart E C := by
  let row (c : Color) :=
    cons' (((key_poly c).comp (fst N N)).prod (const (encOut := B) false))
      (cons' (((key_poly c).comp (snd N N)).prod (const (encOut := B) false)) (const (encOut := R) []))
  exact cons' (row 0) (cons' (row 1) (cons' (row 2) (const [])))

theorem exterior_poly : ComputableInPolyTime exterior G C :=
  flatMapWithInput (f := fun (_ : Graph) e => edgePart e) (snd L Es) (edge_part_poly.comp (snd G E))

theorem state_poly : ComputableInPolyTime state G S :=
  ((map equation_poly).comp ((AutarkyProfile.dedup_poly N).comp (fst L Es))).prod
    (listAppend' local_part_poly exterior_poly)

def attackGraph (f : CNF Nat) : Graph := padded (fromStandard (SAT.toThreeColoring f))
def source (f : CNF Nat) : LocalRank.Mixed := state (attackGraph f)

theorem attack_graph_frame (f : CNF Nat) : Frame (attackGraph f) :=
  padded_frame (fromStandard_scoped _) (fromStandard_loopless _)

theorem attack_graph_exact (f : CNF Nat) : ColourApexFold.Colourable (attackGraph f) 3 ↔ f.Satisfiable :=
  (padded_exact (fromStandard_scoped _)).trans ((fromStandard_exact _).trans (SAT.toThreeColoring_mem_iff f))

theorem source_poly : ComputableInPolyTime source C S :=
  state_poly.comp (padded_poly.comp (fromStandard_poly.comp SAT.computableInPolyTime_toThreeColoring))

def collected (f : CNF Nat) : Entry.Exterior.Batch :=
  (LocalRank.Tables.collect 1 8 (source f)).getD ([],[])

attribute [local irreducible] ComputableInPolyTime encPair encList LocalRank.Tables.collect source in
theorem collected_poly : ComputableInPolyTime collected C T := by
  have observe : ComputableInPolyTime (fun f => LocalRank.Tables.collect 1 8 (source f)) C (encOption T) :=
    (LocalRank.Tables.collect_poly 1 8).comp source_poly
  change ComputableInPolyTime (fun f => (LocalRank.Tables.collect 1 8 (source f)).getD ([],[])) C T
  exact optionGetDWithInput observe (const (encOut := T) ([],[]))

def StalledObservation (s : LocalRank.Mixed) : Prop :=
  ∃ b, LocalRank.Tables.collect 1 8 s = some b ∧
    CompatibilityClosure.decide b = none ∧ Helly.decide b = none

theorem source_stalls (f : CNF Nat) : StalledObservation (source f) := by
  obtain ⟨b,hit⟩ := observed (attack_graph_frame f)
  exact ⟨b,hit,observed_entry_stalls (attack_graph_frame f) hit⟩

theorem source_answer_exact (f : CNF Nat) {b : Entry.Exterior.Batch}
    (hit : LocalRank.Tables.collect 1 8 (source f) = some b) :
    (∃ a,Entry.Exterior.Model b a) ↔ f.Satisfiable :=
  (observed_model_exact (attack_graph_frame f) hit).trans (attack_graph_exact f)

theorem source_exact (f : CNF Nat) : PhaseJoin.AffineClauseVolume.Satisfiable (source f) ↔ f.Satisfiable := by
  obtain ⟨b,hit,_,_⟩ := source_stalls f
  exact (LocalRank.Tables.collect_spec hit).2.symm.trans (source_answer_exact f hit)

def StalledObservedSAT : Set LocalRank.Mixed :=
  {s | StalledObservation s ∧ PhaseJoin.AffineClauseVolume.Satisfiable s}

theorem observed_sat_hard : NPHard S StalledObservedSAT := by
  refine CookLevin.SAT_npComplete.2.trans ⟨source,source_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (source_stalls f)).trans (source_exact f)).symm

theorem collected_hit (f : CNF Nat) : LocalRank.Tables.collect 1 8 (source f) = some (collected f) := by
  obtain ⟨b,hit,_,_⟩ := source_stalls f
  simp [collected,hit]

def ObservedStalledBatch (b : Entry.Exterior.Batch) : Prop :=
  (∃ s, LocalRank.Tables.collect 1 8 s = some b) ∧
    CompatibilityClosure.decide b = none ∧ Helly.decide b = none

theorem collected_stalled (f : CNF Nat) : ObservedStalledBatch (collected f) := by
  have hit := collected_hit f
  exact ⟨⟨_,hit⟩,observed_entry_stalls (attack_graph_frame f) hit⟩

theorem observed_batch_sat_hard :
    NPHard T {b | ObservedStalledBatch b ∧ ∃ a,Entry.Exterior.Model b a} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨collected,collected_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (collected_stalled f)).trans
    (source_answer_exact f (collected_hit f))).symm

theorem P_eq_NP_of_collected_solver (solve : Entry.Exterior.Batch → Bool)
    (native : ComputableInPolyTime solve T B)
    (correct : ∀ b,ObservedStalledBatch b → (solve b = true ↔ ∃ a,Entry.Exterior.Model b a))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ collected,native.comp collected_poly,fun f => ?_⟩
  exact mem_SAT.trans ((correct _ (collected_stalled f)).trans
    (source_answer_exact f (collected_hit f))).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
