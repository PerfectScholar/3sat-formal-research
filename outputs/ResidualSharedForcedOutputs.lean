import ResidualAffineExpanderChain
import ResidualAffineSharedEliminationCNF
import ResidualDenseHubTraceLower
import ResidualInputResolutionQueries

/-! One affine elimination discovers every forced copy of an unpinned expander terminal. -/
namespace CanonicalResidual.SharedForcedOutputs

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset BitString
open AffineExpanderChain.SharedTerminal
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

private def positive (v : Nat) : AffineEquation Nat := ⟨[v],true⟩

private theorem positive_exact (v : Nat) (a : Nat → Bool) : (positive v).Holds a ↔ a v = true := by
  simp [positive,AffineEquation.Holds]

def report (f : CNF Nat) : Bool × List Bool :=
  AffineSharedElimination.request (f,f.distinctVars.map positive)

def ReportsTrue (f : CNF Nat) (v : Nat) : Prop :=
  ∃ i : Nat, f.distinctVars[i]? = some v ∧ (report f).2[i]? = some true

theorem report_poly : ComputableInPolyTime report encCNF (encPair encBool (encList encBool)) := by
  have equation : ComputableInPolyTime positive encNat (encAffineEquation encNat) :=
    encAffineEquation_mk_polyTime encNat (cons' id' (const [])) (const true)
  exact AffineSharedElimination.request_poly.comp (id'.prod
    ((map equation).comp (CNF.computableInPolyTime_distinctVars encNat)))

theorem report_sound {f : CNF Nat} {v : Nat} (hit : ReportsTrue f v) :
    ∀ a, f.eval a = true → a v = true := by
  obtain ⟨i,atI,got⟩ := hit
  obtain ⟨e,eAt,proof⟩ := AffineSharedElimination.request_entails (f := f) (qs := f.distinctVars.map positive) got
  have eExact : (f.distinctVars.map positive)[i]? = some (positive v) := by simp [List.getElem?_map,atI]
  rw [eExact] at eAt
  cases eAt
  exact fun a yes => (positive_exact v a).mp (proof a yes)

theorem reports_gate_union {gs : List AffineCertificate.Gate} {v : Nat}
    (live : v ∈ (CNF.distinctVars (gs.flatMap AffineCertificate.rows)))
    (forced : ∀ a, CNF.eval a (gs.flatMap AffineCertificate.rows) = true → a v = true) :
    ReportsTrue (gs.flatMap AffineCertificate.rows) v := by
  obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp live
  have atI := List.getElem?_eq_some_iff.mpr ⟨hi,same⟩
  refine ⟨i,atI,(AffineSharedElimination.request_gate_union_exact gs _ i).mpr ?_⟩
  exact ⟨positive v,by simp [List.getElem?_map,atI],fun a yes => (positive_exact v a).mpr (forced a yes)⟩

theorem report_live {f : CNF Nat} (sat : f.Satisfiable) : (report f).1 = true := by
  apply (AffineSharedElimination.run_live _).mpr
  obtain ⟨a,model⟩ := sat
  exact ⟨a,AffineCertificate.extract_holds model⟩

theorem negative_batch_unsat {f : CNF Nat} {picked : List Nat} (someOutput : picked ≠ [])
    (hits : ∀ x ∈ picked, ReportsTrue f x) :
    ¬ CNF.Satisfiable ((picked.map fun x => [(x,false)]) ++ BoundedInputResolution.normalizeRows f) := by
  rintro ⟨a,model⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ someOutput
  rw [CNF.eval_append,Bool.and_eq_true,BoundedInputResolution.normalizeRows_eval] at model
  have fixed := report_sound (hits x hx) a model.2
  have pin := (CNF.eval_eq_true_iff ..).mp model.1 [(x,false)] (List.mem_map_of_mem hx)
  simp [Clause.eval_cons,Literal.eval,fixed] at pin

private theorem normalized_width {f : CNF Nat} (width : RowBound f 3) (picked : List Nat) :
    RowBound ((picked.map fun v => [(v,false)]) ++ BoundedInputResolution.normalizeRows f) 3 := by
  intro r hr
  rcases List.mem_append.mp hr with units | body
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp units
    simp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp body
  exact (List.dedup_sublist _).length_le.trans (width q hq)

private def outName (i : Nat) : Nat := 2*i+1

private def evenName (A : Type*) [Encodable A] : A ↪ Nat :=
  ⟨fun x => 2*Encodable.encode x,fun _ _ equal => Encodable.encode_injective (by dsimp at equal; omega)⟩

/-- The expander law forces all outputs together, while separate use of branching misses each one. -/
theorem expander_shared_outputs (n m : Nat) (two : 2 ≤ n) :
    ∃ f : CNF Nat, ∃ outputs : List Nat,
      outputs.Nodup ∧ outputs.length = m ∧ RowBound f 3 ∧ f.length ≤ 488*n+4*m ∧ f.Satisfiable ∧
      (report f).1 = true ∧ (∀ x ∈ outputs, ReportsTrue f x) ∧
      (∀ picked : List Nat, picked ⊆ outputs → ∀ k, 2160000*(3+k) < n →
        Probe.scan k ((picked.map fun x => [(x,false)]) ++ BoundedInputResolution.normalizeRows f) = false) ∧
      (6480000 < n → ∀ x ∈ outputs, ∀ j r, r ∈ BoundedInputResolution.learn f j → ¬r ⊆ [(x,true)]) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr two
  let g := RotationMap.expander (Fin n)
  let e := Fintype.card g.edges
  let renumber : Fin e ≃ g.edges := (Fintype.equivFin g.edges).symm
  let ends := g.edgeEnds ∘ renumber
  let root : Fin n := ⟨0,by omega⟩
  let other : Fin n := ⟨1,by omega⟩
  let charge : Fin n → Bool := fun v => decide (v=other)
  let enc := evenName (AffineExpanderChain.Name (Fin n) (Fin e))
  let outputs := (List.range m).map outName
  let f := body enc ends charge root outputs
  have unique : outputs.Nodup := List.nodup_range.map (by intro a b h; unfold outName at h; omega)
  have apart : Apart enc outputs := by
    intro v hv x equal
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    change 2*i+1 = 2*Encodable.encode x at equal
    omega
  have deg (v : Fin n) : (Multigraph.incidence ends v).card ≤ 120 := by
    change (Multigraph.incidence (g.edgeEnds ∘ renumber) v).card ≤ 120
    rw [Multigraph.card_incidence_comp]
    simpa using g.card_incidence_edgeEnds_le v
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph ends).Connected := by
    change (Multigraph.toSimpleGraph (g.edgeEnds ∘ renumber)).Connected
    rw [Multigraph.toSimpleGraph_comp,g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have adequate : SemanticSupport.ScaledExpansion (Multigraph.edgeCut ends) 6000 := by
    intro s
    change min s.card (Fintype.card (Fin n)-s.card) ≤ 6000*(Multigraph.edgeCut (g.edgeEnds ∘ renumber) s).card
    rw [Multigraph.card_edgeCut_comp]
    exact SemanticSupport.scaled_expander g lower s
  have odd : parityOn univ charge = true := by simp [charge,parityOn,filter_eq']
  have atRoot : charge root = false := by simp [charge,root,other]
  have width : RowBound f 3 := fun r hr => (body_width enc ends charge root outputs r hr).le
  have size : f.length ≤ 488*n+4*m := by
    have base := body_length enc ends charge root outputs deg
    have len : outputs.length = m := by simp [outputs]
    rw [Fintype.card_fin,len] at base
    change f.length ≤ 488*n+4*m
    calc
      _ ≤ 4*(n*(120+2)+m) := base
      _ = _ := by ring
  have model : f.Satisfiable := body_sat apart connected odd atRoot
  have replies (x : Nat) (listed : x ∈ outputs) : ReportsTrue f x :=
    reports_gate_union (outputs_present listed) (fun _ yes => outputs_forced odd atRoot yes x listed)
  have misses (picked : List Nat) (listed : picked ⊆ outputs) (k : Nat) (short : 2160000*(3+k) < n) :
      Probe.scan k ((picked.map fun x => [(x,false)]) ++ BoundedInputResolution.normalizeRows f) = false := by
    apply Bool.eq_false_iff.mpr
    intro scan
    have proof := DenseHub.trace_width (Probe.scan_trace k _ scan) (normalized_width width picked)
    have cost := conditioned_refutation_lower apart atRoot listed connected adequate (by decide) deg proof
      (fun a => by simp [SemanticSupport.clauseFact])
    have scale : 6000*((3+k)*120)=720000*(3+k) := by ring
    have pos : 1 ≤ 720000*(3+k) := by omega
    have bound : n ≤ 2160000*(3+k) := by
      simpa only [Fintype.card_fin,scale,max_eq_right pos,Nat.reduceAdd,← Nat.mul_assoc,Nat.reduceMul] using cost
    omega
  refine ⟨f,outputs,unique,by simp [outputs],width,size,model,report_live model,replies,misses,?_⟩
  intro large x listed j r hr sub
  have no := misses [x] (fun y h => (List.mem_singleton.mp h).symm ▸ listed) 0 (by simpa using large)
  have yes := BoundedInputResolution.check_of_learned hr sub
  change Probe.scan 0 ([(x,false)] :: BoundedInputResolution.normalizeRows f) = false at no
  change Probe.scan 0 ([(x,false)] :: BoundedInputResolution.normalizeRows f) = true at yes
  rw [no] at yes
  contradiction

end CanonicalResidual.SharedForcedOutputs
