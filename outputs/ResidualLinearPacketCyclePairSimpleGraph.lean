import ResidualLinearPacketCyclePairDemands

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2400000

def normalEdge (e : Edge) : Edge := if e.1 < e.2 then e else (e.2,e.1)

def simpleCheck (es : List Edge) : Bool :=
  (es.all fun e => !(e.1 == e.2)) && decide (es.map normalEdge).Nodup

theorem normal_swap (e : Edge) : normalEdge (e.2,e.1) = normalEdge e := by
  obtain ⟨u,v⟩ := e
  rcases lt_trichotomy u v with less | rfl | more
  · have never : ¬v < u := by omega
    simp [normalEdge,less,never]
  · simp [normalEdge]
  · have never : ¬u < v := by omega
    simp [normalEdge,more,never]

theorem simple_exact (es : List Edge) : simpleCheck es = true ↔
    (∀ e ∈ es, e.1 ≠ e.2) ∧ (es.map normalEdge).Nodup := by
  simp [simpleCheck]

private theorem incident_one {e d : Edge} (strict : e.1 ≠ e.2)
    (same : normalEdge e ≠ normalEdge d) : ∃ p, edgeBit p e ≠ edgeBit p d := by
  by_cases first : e.1 = d.1 ∨ e.1 = d.2
  · by_cases second : e.2 = d.1 ∨ e.2 = d.2
    · exfalso
      apply same
      rcases first with a | a <;> rcases second with b | b
      · exact (strict (a.trans b.symm)).elim
      · exact congrArg normalEdge (Prod.ext a b)
      · exact (congrArg normalEdge (Prod.ext a b)).trans (normal_swap d)
      · exact (strict (a.trans b.symm)).elim
    · have a : d.1 ≠ e.2 := fun h => second (Or.inl h.symm)
      have b : d.2 ≠ e.2 := fun h => second (Or.inr h.symm)
      exact ⟨fun v => v == e.2,by simp [edgeBit,beq_eq_false_iff_ne.mpr strict,
        beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b]⟩
  · have a : d.1 ≠ e.1 := fun h => first (Or.inl h.symm)
    have b : d.2 ≠ e.1 := fun h => first (Or.inr h.symm)
    exact ⟨fun v => v == e.1,by simp [edgeBit,beq_eq_false_iff_ne.mpr (Ne.symm strict),
      beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b]⟩

def potentialCode (p : Potential) (k : Nat) : Bool := edgeBit p (k/2).unpair

theorem potentialCode_key (p : Potential) (e : Edge) : potentialCode p (Fundamental.key e) = edgeBit p e := by
  have half : Fundamental.key e / 2 = edgeId e := by unfold Fundamental.key port; omega
  unfold potentialCode
  rw [half,edgeId,Nat.unpair_pair]

private theorem board_potential {ms : Menus} (nd : (allEdges ms).Nodup) (p : Potential) :
    (Batch.fullBoard ms).Holds (potentialCode p) :=
  (Fundamental.build_exact nd _).mpr ⟨p,fun e _ => (potentialCode_key p e).symm⟩

theorem testKeys {ms : Menus} (nd : (allEdges ms).Nodup) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) {b : Block} (hb : b ∈ blocks) {r : Eqn} (hr : r ∈ tests b) :
    ∀ k ∈ r.vars, ∃ p ∈ Batch.catalogue ms, keyOf p = k := by
  intro k hk
  obtain ⟨q,hq,whereKey⟩ := List.mem_flatMap.mp (test_scope hr hk)
  exact catalogue_key nd ((ok.1 q).mp (List.mem_flatMap.mpr ⟨b,hb,hq⟩)) whereKey

theorem testDistinct {ms : Menus} (nd : (allEdges ms).Nodup) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) {b : Block} (hb : b ∈ blocks) {r : Eqn} (hr : r ∈ tests b) :
    r.vars.Nodup := by
  have original {q : Eqn} (hq : q ∈ originals b) : q.vars.Nodup :=
    Batch.board_row_nodup ms nd ((ok.1 q).mp (List.mem_flatMap.mpr ⟨b,hb,hq⟩))
  obtain ⟨u,_ | v⟩ := b
  · simp only [tests,List.mem_singleton] at hr
    exact hr ▸ original List.mem_cons_self
  · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact original List.mem_cons_self
    · exact original (by simp [originals])
    · exact (List.nodup_dedup _).filter _

private theorem test_zero_rhs {ms : Menus} {blocks : List Block} (ok : Layout (Batch.fullBoard ms) blocks)
    {b : Block} (hb : b ∈ blocks) {r : Eqn} (hr : r ∈ tests b) : r.rhs = false := by
  have original {q : Eqn} (hq : q ∈ originals b) : q.rhs = false := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ((ok.1 q).mp (List.mem_flatMap.mpr ⟨b,hb,hq⟩))
    rfl
  obtain ⟨u,_ | v⟩ := b
  · simp only [tests,List.mem_singleton] at hr
    exact hr ▸ original List.mem_cons_self
  · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact original List.mem_cons_self
    · exact original (by simp [originals])
    · have left := original (q := u) List.mem_cons_self
      have right := original (q := v) (by simp [originals])
      change u.rhs + v.rhs = false
      rw [left,right]
      rfl

theorem failed_width {ms : Menus} (simple : simpleCheck (allEdges ms) = true) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) {b : Block} (hb : b ∈ blocks) {r : Eqn}
    (hr : r ∈ failed (trueKeys (Batch.catalogue ms)) b) : 3 ≤ r.vars.length := by
  obtain ⟨loopless,unoriented⟩ := (simple_exact _).mp simple
  have nd := List.Nodup.of_map normalEdge unoriented
  obtain ⟨used,bad⟩ := List.mem_filter.mp hr
  have distinct := testDistinct nd ok hb used
  have target := test_zero_rhs ok hb used
  have modeled (p : Potential) : r.Holds (potentialCode p) := by
    apply tests_held (b := b) (a := potentialCode p) ?_ r used
    intro row hrow
    exact board_potential nd p row ((ok.1 row).mp (List.mem_flatMap.mpr ⟨b,hb,hrow⟩))
  have live {k : Nat} (hk : k ∈ r.vars) : ∃ e ∈ allEdges ms, Fundamental.key e = k := by
    obtain ⟨p,hp,eq⟩ := testKeys nd ok hb used k hk
    refine ⟨p.2.1,?_,eq⟩
    rw [← Batch.catalogue_edges ms]
    exact List.mem_map_of_mem hp
  cases rx : r.vars with
  | nil =>
    simp [fails,rx,target,Bool.zero_eq_false] at bad
  | cons i tail =>
    obtain ⟨e,he,ki⟩ := live (k := i) (by simp [rx])
    cases tail with
    | nil =>
      have neq := loopless e he
      have impossible := modeled (fun v => v == e.1)
      simp [AffineEquation.Holds,rx,← ki,potentialCode_key,edgeBit,Ne.symm neq,target,Bool.zero_eq_false] at impossible
    | cons j rest =>
      cases rest with
      | nil =>
        obtain ⟨d,hd,kj⟩ := live (k := j) (by simp [rx])
        have different : i ≠ j := by simpa [rx] using distinct
        have differentEdges : e ≠ d := fun eq => different (ki.symm.trans ((congrArg Fundamental.key eq).trans kj))
        have differentNormal : normalEdge e ≠ normalEdge d := fun eq =>
          differentEdges ((List.nodup_map_iff_inj_on nd).mp unoriented e he d hd eq)
        obtain ⟨p,hp⟩ := incident_one (loopless e he) differentNormal
        have same := modeled p
        simp only [AffineEquation.Holds,rx,← ki,← kj,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          potentialCode_key,target,Bool.add_eq_xor] at same
        cases ve : edgeBit p e <;> cases vd : edgeBit p d <;> simp_all
      | cons k rest => simp

theorem local_demands_spec {ms : Menus} (simple : simpleCheck (allEdges ms) = true) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) {b : Block} (hb : b ∈ blocks) :
    let keys := trueKeys (Batch.catalogue ms)
    DemandSpec (scope b) (failed keys b) (smallDemands (failed keys b)) := by
  have nd := List.Nodup.of_map normalEdge ((simple_exact _).mp simple).2
  apply small_spec (tests_failure_bound _ _)
  intro row used
  have test := (List.mem_filter.mp used).1
  exact ⟨testDistinct nd ok hb test,failed_width simple ok hb used,test_scope test⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple
