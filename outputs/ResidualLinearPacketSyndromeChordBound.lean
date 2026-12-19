import ResidualLinearPacketSyndrome

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Equations coefficient_mem)

set_option maxHeartbeats 2500000

def markedKeys (s : Finset Edge) (ms : Menus) : List Nat :=
  ((allEdges ms).filter fun e => decide (e ∈ s)).map Fundamental.key

private theorem markedKeys_mem {s : Finset Edge} {ms : Menus} {e : Edge} :
    Fundamental.key e ∈ markedKeys s ms ↔ e ∈ allEdges ms ∧ e ∈ s := by
  simp only [markedKeys,List.mem_map,List.mem_filter,decide_eq_true_eq,Fundamental.key_injective.eq_iff]
  exact ⟨fun ⟨_,hx,rfl⟩ => hx,fun hx => ⟨e,hx,rfl⟩⟩

theorem markedKeys_compatible {s : Finset Edge} {ms : Menus}
    (one : ∀ m ∈ ms, ¬ (m.1.1 ∈ s ∧ m.2.1 ∈ s)) :
    Compatible ms (markedKeys s ms) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have good := one m List.mem_cons_self
    have rest := ih (fun n hn => one n (List.mem_cons_of_mem m hn))
    let front := ([m.1.1,m.2.1].filter fun e => decide (e ∈ s)).map Fundamental.key
    have split : markedKeys s (m :: ms) = front ++ markedKeys s ms := by
      simp only [markedKeys,allEdges,List.flatMap_cons,List.filter_append,List.map_append,front]
    rw [split]
    refine ⟨front,?_,_,rest,rfl⟩
    by_cases a : m.1.1 ∈ s
    · have b : m.2.1 ∉ s := fun hb => good ⟨a,hb⟩
      have eq : front = [signedKey m.1] := by simp [front,a,b,signedKey]
      simp [eq,choices]
    · by_cases b : m.2.1 ∈ s
      · have eq : front = [signedKey m.2] := by simp [front,a,b,signedKey]
        simp [eq,choices]
      · have eq : front = [] := by simp [front,a,b]
        simp [eq,choices]

private theorem read_chord {ms : Menus} (nd : (allEdges ms).Nodup) {s : Finset Edge}
    (outside : ∀ t ∈ s,t ∉ greedyTree (allEdges ms)) {e : Edge} (available : e ∈ allEdges ms) :
    (((Fundamental.row (greedyTree (allEdges ms)) e).vars.map
      (XORSAT.coefficient (markedKeys s ms))).sum) = decide (e ∈ s) := by
  have keyNd : (markedKeys s ms).Nodup :=
    (nd.filter _).map Fundamental.key_injective
  have bit (t : Edge) (ht : t ∈ allEdges ms) :
      XORSAT.coefficient (markedKeys s ms) (Fundamental.key t) = decide (t ∈ s) := by
    rw [coefficient_mem _ keyNd]
    exact Bool.eq_iff_iff.mpr (by simp [markedKeys_mem,ht])
  have zero (t : Edge) (ht : t ∈ Fundamental.path (greedyTree (allEdges ms)) e) :
      XORSAT.coefficient (markedKeys s ms) (Fundamental.key t) = false := by
    have tree := (List.mem_filter.mp ht).1
    rw [bit t ((greedyTree_spans nd).subset.subset tree)]
    exact decide_eq_false (fun member => outside t member tree)
  simp only [Fundamental.row,List.map_cons,List.sum_cons,List.map_map,bit e available]
  have sum : ((Fundamental.path (greedyTree (allEdges ms)) e).map
      (fun t => XORSAT.coefficient (markedKeys s ms) (Fundamental.key t))).sum = 0 := by
    rw [List.map_congr_left (f := fun t => XORSAT.coefficient (markedKeys s ms) (Fundamental.key t))
      (g := fun _ => (0 : Bool)) (fun t ht => zero t ht)]
    simp
  rw [Function.comp_def,sum,add_zero]

/-- Every subset of marked chords gives a distinct reachable word as long as each menu
contains at most one mark. The condition is about the raw frontier of #1645. -/
theorem frontier_chord_lower_bound {ms : Menus} (nd : (allEdges ms).Nodup)
    (s : Finset Edge)
    (chords : ∀ e ∈ s,e ∈ Fundamental.chords (allEdges ms) (greedyTree (allEdges ms)))
    (one : ∀ m ∈ ms, ¬ (m.1.1 ∈ s ∧ m.2.1 ∈ s)) :
    2 ^ s.card ≤ (frontier (Batch.fullBoard ms) ms).length := by
  classical
  let rows := Batch.fullBoard ms
  let words := frontier rows ms
  have choose (t : ↥s.powerset) : charge rows (markedKeys t.1 ms) ∈ words := by
    have subset := Finset.mem_powerset.mp t.2
    exact (mem_frontier rows ms _).mpr ⟨_,markedKeys_compatible
      (fun m hm h => one m hm ⟨subset h.1,subset h.2⟩),rfl⟩
  let image (t : ↥s.powerset) : ↥words.toFinset :=
    ⟨charge rows (markedKeys t.1 ms),List.mem_toFinset.mpr (choose t)⟩
  have inj : Function.Injective image := by
    intro a b equal
    have sa := Finset.mem_powerset.mp a.2
    have sb := Finset.mem_powerset.mp b.2
    have values : charge rows (markedKeys a.1 ms) = charge rows (markedKeys b.1 ms) :=
      congrArg Subtype.val equal
    apply Subtype.ext
    ext e
    by_cases has : e ∈ s
    · have selected := List.mem_filter.mp (chords e has)
      have outA (t : Edge) (ht : t ∈ a.1) : t ∉ greedyTree (allEdges ms) := by
        simpa using (List.mem_filter.mp (chords t (sa ht))).2
      have outB (t : Edge) (ht : t ∈ b.1) : t ∉ greedyTree (allEdges ms) := by
        simpa using (List.mem_filter.mp (chords t (sb ht))).2
      have rowUsed : Fundamental.row (greedyTree (allEdges ms)) e ∈ rows :=
        List.mem_map_of_mem (chords e has)
      change (rows.map fun r => (r.vars.map (XORSAT.coefficient (markedKeys a.1 ms))).sum) =
        (rows.map fun r => (r.vars.map (XORSAT.coefficient (markedKeys b.1 ms))).sum) at values
      have bit := (List.map_inj_left.mp values) _ rowUsed
      rw [read_chord nd outA selected.1,read_chord nd outB selected.1] at bit
      simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp bit)
    · exact iff_of_false (fun ha => has (sa ha)) (fun hb => has (sb hb))
  have count := Fintype.card_le_of_injective image inj
  have distinct : words.Nodup := frontier_nodup rows ms
  simpa only [Fintype.card_coe,Finset.card_powerset,
    List.toFinset_card_of_nodup distinct] using count

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

