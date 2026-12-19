import ResidualWideRelativeColourCrownStopped

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph)
open Entry.Exterior (Batch)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

set_option maxHeartbeats 700000

private abbrev I := encPair encUnary encCNF
private abbrev M := encPair XORSAT.encoding encCNF
private abbrev B := encPair encCNF (encList (encPair (encList encNat) (encPair encCNF encCNF)))

def stoppedRaw (k : Nat) (f : CNF Nat) : CNF Nat := CNFInput.encode (stoppedGraph k f)

theorem stopped_raw_width (k : Nat) (f : CNF Nat) : ∀ r ∈ stoppedRaw k f,r.length ≤ 3 :=
  CNFInput.encode_width _

theorem stopped_raw_exact (k : Nat) (f : CNF Nat) : (stoppedRaw k f).Satisfiable ↔ f.Satisfiable :=
  (CNFInput.encode_exact _).trans ((scoped_state_models (stopped_graph_frame k f).edges_scoped).trans
    (stopped_graph_exact k f))

theorem stopped_raw_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => stoppedRaw p.1 p.2) I encCNF :=
  CNFInput.encode_poly.comp stopped_graph_poly

def stoppedCompiled (k : Nat) (f : CNF Nat) : LocalRank.Mixed :=
  (SourceTorso.Context.Affine.compile (stoppedRaw k f)).getD ([],[])

def stoppedObservation (k : Nat) (f : CNF Nat) : Batch :=
  (LocalRank.Tables.collect 4 8 (stoppedCompiled k f)).getD ([],[])

theorem stopped_compile_hit (k : Nat) (f : CNF Nat) :
    SourceTorso.Context.Affine.compile (stoppedRaw k f) = some (CNFInput.compiled (stoppedGraph k f)) :=
  CNFInput.compile_hit (stopped_graph_frame k f)

theorem stopped_compiled_form (k : Nat) (f : CNF Nat) :
    stoppedCompiled k f = CNFInput.compiled (stoppedGraph k f) := by simp [stoppedCompiled,stopped_compile_hit]

theorem stopped_observation_hit (k : Nat) (f : CNF Nat) :
    LocalRank.Tables.collect 4 8 (stoppedCompiled k f) = some (stoppedObservation k f) := by
  obtain ⟨b,hit⟩ := CNFInput.compiled_collects (stopped_graph_frame k f)
  rw [← stopped_compiled_form k f] at hit
  simp [stoppedObservation,hit]

theorem stopped_compiled_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => stoppedCompiled p.1 p.2) I M := by
  have compileNative : ComputableInPolyTime SourceTorso.Context.Affine.compile encCNF (encOption M) :=
    SourceTorso.Context.Affine.compile_poly
  exact optionGetDWithInput (compileNative.comp stopped_raw_poly) (const (encOut := M) ([],[]))

theorem stopped_observation_poly : ComputableInPolyTime (fun p : Nat × CNF Nat => stoppedObservation p.1 p.2) I B :=
  optionGetDWithInput ((LocalRank.Tables.collect_poly 4 8).comp stopped_compiled_poly) (const (encOut := B) ([],[]))

theorem stopped_observation_exact (k : Nat) (f : CNF Nat) :
    (∃ a,Entry.Exterior.Model (stoppedObservation k f) a) ↔ f.Satisfiable := by
  have hit : SourceTorso.Context.Affine.compile (stoppedRaw k f) = some (stoppedCompiled k f) :=
    (stopped_compile_hit k f).trans (congrArg some (stopped_compiled_form k f).symm)
  exact (LocalRank.Tables.collect_spec (stopped_observation_hit k f)).2.trans
    ((SourceTorso.Context.Affine.compile_exact hit).trans (stopped_raw_exact k f))

theorem stopped_observation_no_small_cut (k : Nat) (f : CNF Nat) : NoSmallCut k (stoppedObservation k f) := by
  intro held small
  have hit := stopped_observation_hit k f
  rw [stopped_compiled_form k f] at hit
  have good := stopped_graph_frame k f
  have shape := scaffold_colour_data good (LocalRank.Tables.collect_spec hit).1 (CNFInput.raw_collected_reports good hit)
  let cut := held.map (· / 6)
  have short : cut.length ≤ k := by simpa [cut] using small
  have few : cut.length + 2 < k+5 := by omega
  have decode (v : Nat) (c : Color) : CNFInput.visibleNames (key v c) / 6 = v := by
    change 2 * (3*v+c.val) / 6 = v
    omega
  refine scaffold_one_area shape (cut := cut) (fun v away c seen => ?_)
    (stopped_graph_connected k f cut short) (stopped_graph_fresh k f cut few)
    (fun v hv => stopped_graph_neighbour k f cut few hv)
  exact away (List.mem_map.mpr ⟨_,seen,decode v c⟩)

def FixedObservation (k : Nat) (b : Batch) : Prop :=
  NoSmallCut k b ∧ ∃ g : Graph,FixedCore k g ∧ ∃ s : LocalRank.Mixed,
    SourceTorso.Context.Affine.compile (CNFInput.encode g) = some s ∧ LocalRank.Tables.collect 4 8 s = some b

theorem observation_from_fixed_core (k : Nat) (f : CNF Nat) : FixedObservation k (stoppedObservation k f) :=
  ⟨stopped_observation_no_small_cut k f,stoppedGraph k f,stopped_graph_properties k f,stoppedCompiled k f,
    (stopped_compile_hit k f).trans (congrArg some (stopped_compiled_form k f).symm),stopped_observation_hit k f⟩

attribute [local irreducible] ComputableInPolyTime encPair encList stoppedObservation in
theorem stopped_observation_at_poly (k : Nat) : ComputableInPolyTime (stoppedObservation k) encCNF B := by
  have param : ComputableInPolyTime (fun f : CNF Nat => (k,f)) encCNF I :=
    (const (encOut := encUnary) k).prod (id' (encIn := encCNF))
  exact stopped_observation_poly.comp param

attribute [local irreducible] ComputableInPolyTime encPair encList stoppedObservation in
theorem fixed_observation_np_hard (k : Nat) :
    NPHard B {b | FixedObservation k b ∧ ∃ a,Entry.Exterior.Model b a} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨stoppedObservation k,stopped_observation_at_poly k,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (observation_from_fixed_core k f)).trans (stopped_observation_exact k f)).symm

attribute [local irreducible] ComputableInPolyTime encPair encList stoppedObservation in
theorem P_eq_NP_of_fixed_observation_solver (k : Nat) (solve : Batch → Bool)
    (native : ComputableInPolyTime solve B encBool)
    (correct : ∀ b,FixedObservation k b → (solve b = true ↔ ∃ a,Entry.Exterior.Model b a))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ stoppedObservation k,native.comp (stopped_observation_at_poly k),fun f => ?_⟩
  exact mem_SAT.trans ((correct _ (observation_from_fixed_core k f)).trans (stopped_observation_exact k f)).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
