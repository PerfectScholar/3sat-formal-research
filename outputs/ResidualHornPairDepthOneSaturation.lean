import ResidualHornPairAdjacencyNative
import ResidualHornPairSaturationNative

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (Edge encEdge encEdges)

private def preferNearby (p : CNF Nat × List Edge) : List Edge :=
  if p.2.isEmpty then evidenceOne p.1 else p.2

def depthOneEdges (f : CNF Nat) : List Edge := preferNearby (f,nearbyEvidence f)

theorem depthOneEdges_subset (f : CNF Nat) : depthOneEdges f ⊆ evidenceOne f := by
  intro e hit
  by_cases h : nearbyEvidence f = []
  · simpa [depthOneEdges,preferNearby,h] using hit
  · exact nearbyEvidence_subset f (by simpa [depthOneEdges,preferNearby,List.isEmpty_iff,h] using hit)

theorem depthOneEdges_empty (f : CNF Nat) : depthOneEdges f = [] ↔ evidenceOne f = [] := by
  by_cases h : nearbyEvidence f = []
  · simp [depthOneEdges,preferNearby,h]
  · have nonempty : evidenceOne f ≠ [] := by
      obtain ⟨e,hit⟩ := List.exists_mem_of_ne_nil _ h
      intro nil
      have impossible := nearbyEvidence_subset f hit
      rw [nil] at impossible
      exact List.not_mem_nil impossible
    simp [depthOneEdges,preferNearby,List.isEmpty_iff,h,nonempty]

private theorem depthOneEdges_live : ExtractionLive depthOneEdges := by
  intro f e hit
  obtain ⟨u,v,b⟩ := e
  obtain ⟨hu,hv,lt⟩ := (pair_iff ..).mp (List.mem_filter.mp (depthOneEdges_subset f hit)).1
  exact ⟨CNF.mem_distinctVars.mp hu,CNF.mem_distinctVars.mp hv,lt⟩

private theorem depthOneEdges_sound : ExtractionSound depthOneEdges :=
  fun f _ model _ hit => evidenceOne_sound (depthOneEdges_subset f hit) model

set_option maxHeartbeats 800000 in
theorem depthOneEdges_poly : ComputableInPolyTime depthOneEdges encCNF encEdges := by
  let input := encPair encCNF encEdges
  let edge := snd encCNF encEdges
  have empty : ComputableInPolyTime (fun p : CNF Nat × List Edge => p.2.isEmpty) input encBool := by
    apply (decide_eq' ((length_list encEdge).comp edge) (const 0)).of_enc_eq
    rintro ⟨f,es⟩
    cases es <;> rfl
  have choose : ComputableInPolyTime preferNearby input encEdges :=
    empty.ite (evidenceOne_poly.comp (fst encCNF encEdges)) edge
  exact choose.comp (id'.prod nearbyEvidence_poly)

def runOne (f : CNF Nat) : CNF Nat := runWith depthOneEdges (clean f)

theorem runOne_sat (f : CNF Nat) : (runOne f).Satisfiable ↔ f.Satisfiable :=
  (runWith_sat depthOneEdges_sound (clean f)).trans (by simp only [CNF.Satisfiable,clean_eval])

theorem runOne_width (f : CNF Nat) (w : Nat) (h : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ runOne f, r.length ≤ w :=
  runWith_width depthOneEdges (clean f) w (clean_width f w h)

private theorem nextWith_unique (extract : EdgeExtractor) (s : SatState) (h : UniqueLits s.1) :
    UniqueLits (nextWith extract s).1 := by
  obtain ⟨f,done⟩ := s
  cases done
  · by_cases hnil : extract f = []
    · rw [nextWith_of_empty hnil]
      exact h
    · rw [nextWith_of_nonempty hnil]
      exact unique_clean _
  · exact h

theorem runOne_unique (f : CNF Nat) : UniqueLits (runOne f) := by
  have preserves (n : Nat) (s : SatState) (h : UniqueLits s.1) :
      UniqueLits ((nextWith depthOneEdges)^[n] s).1 := by
    induction n generalizing s with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ (nextWith_unique depthOneEdges s h)
  exact preserves _ _ (unique_clean f)

theorem runOne_exhausted (f : CNF Nat) : evidenceAt 1 (runOne f) = [] := by
  rw [← evidenceOne_eq (runOne_unique f)]
  exact (depthOneEdges_empty _).mp (runWith_exhausted depthOneEdges_live (clean f))

theorem runOne_poly : ComputableInPolyTime runOne encCNF encCNF :=
  (runWith_poly depthOneEdges_poly).comp clean_poly

theorem runOne_threeSAT_iff {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    runOne f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ runOne f, r.length ≤ 3) ∧ (runOne f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  exact ⟨fun h => ⟨width,(runOne_sat f).mp h.2⟩,
    fun h => ⟨runOne_width f 3 width,(runOne_sat f).mpr h.2⟩⟩

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.runOne_sat
#print axioms CanonicalResidual.HornPair.runOne_exhausted
#print axioms CanonicalResidual.HornPair.runOne_poly
