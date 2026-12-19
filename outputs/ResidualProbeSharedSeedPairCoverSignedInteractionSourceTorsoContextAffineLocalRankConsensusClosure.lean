import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensus

/-! Repeat exact phase consensus on the saved reports until no names can be fixed. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Closure

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open PhaseJoin.AffineClauseVolume (Satisfiable)
open scoped List

set_option maxHeartbeats 1000000

def names (batch : Batch) : List Nat :=
  batch.1.flatten.map Prod.fst ++ batch.2.flatMap Prod.fst

private theorem mem_exterior {f : CNF Nat} {v : Nat} :
    v ∈ f.flatten.map Prod.fst ↔ v ∈ f.vars := by
  rw [CNF.mem_vars]
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,used,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp used
    exact ⟨r,hr,b,hl⟩
  · rintro ⟨r,hr,b,hl⟩
    exact List.mem_map.mpr ⟨(v,b),List.mem_flatten.mpr ⟨r,hr,hl⟩,rfl⟩

private theorem base_condition_names {f : CNF Nat} {p : Pins} {v : Nat}
    (h : v ∈ (condition f p).vars) : v ∈ f.vars ∨ v ∈ p.map Prod.fst := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp h
  rcases List.mem_append.mp hr with old | pin
  · exact Or.inl (CNF.mem_vars.mpr ⟨r,old,b,hb⟩)
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pin
    have eq := List.mem_singleton.mp hb
    exact Or.inr (List.mem_map.mpr ⟨l,hl,congrArg Prod.fst eq.symm⟩)

private theorem accepted_name {batch : Batch} {r : Report} (ready : Ready batch)
    (hr : r ∈ batch.2) {p : Pins} (hp : p ∈ r.2.2) :
    ∀ v ∈ p.map Prod.fst, v ∈ r.1 := by
  have h := ((ready.2 r hr).1 p).mp ((ready.2 r hr).2 hp)
  obtain ⟨a,_,rfl⟩ := (ProjectedPins.projection_exact ready.1 r.1 p).mp h
  simp [Function.comp_def]

theorem learned_names {batch : Batch} (ready : Ready batch) {l : Literal Nat}
    (hl : l ∈ learn batch) : l.1 ∈ names batch := by
  rcases List.mem_append.mp hl with exterior | localPin
  · exact List.mem_append_left _ (mem_exterior.mpr (CNF.mem_distinctVars.mp
      (ForcedBatch.mem_forced.mp exterior).1))
  · obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp localPin
    cases replies : r.2.2 with
    | nil => simp [reportForced,common,replies] at used
    | cons p ps =>
      have hp : p ∈ r.2.2 := by simp [replies]
      have inContext : l ∈ ForcedBatch.forced (condition batch.1 p) :=
        mem_common_of_mem (List.mem_map_of_mem hp) used
      rcases base_condition_names (CNF.mem_distinctVars.mp (ForcedBatch.mem_forced.mp inContext).1) with old | inside
      · exact List.mem_append_left _ (mem_exterior.mpr old)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,accepted_name ready hr hp _ inside⟩)

private theorem restrict_flatten (f : CNF Nat) (pins : Pins) :
    (f.restrictList pins).flatten <+ f.flatten := by
  have one (l : Literal Nat) (g : CNF Nat) : (g.restrict l.1 l.2).flatten <+ g.flatten := by
    induction g with
    | nil => exact List.Sublist.refl _
    | cons r rs ih =>
      by_cases hs : l ∈ r
      · have skip : CNF.restrict (r :: rs) l.1 l.2 = CNF.restrict rs l.1 l.2 := by
          simp [CNF.restrict,hs]
        rw [skip,List.flatten_cons]
        exact ih.trans (List.sublist_append_right _ _)
      · have keep : CNF.restrict (r :: rs) l.1 l.2 =
            r.filter (· ≠ (l.1,!l.2)) :: CNF.restrict rs l.1 l.2 := by simp [CNF.restrict,hs]
        rw [keep,List.flatten_cons,List.flatten_cons]
        exact List.filter_sublist.append ih
  induction pins generalizing f with
  | nil => exact List.Sublist.refl _
  | cons l ls ih => exact (ih (f.restrict l.1 l.2)).trans (one l f)

private theorem report_names_sublist (rs : List Report) (f : CNF Nat) (fixed : List Nat) :
    ((rs.map (trimmed f fixed)).flatMap Prod.fst) <+ rs.flatMap Prod.fst := by
  induction rs with
  | nil => exact List.Sublist.refl _
  | cons r rs ih =>
    simp only [List.map_cons,List.flatMap_cons]
    exact List.filter_sublist.append ih

theorem restrict_names_sublist (batch : Batch) (pins : Pins) :
    names (restrict batch pins) <+ names batch :=
  ((restrict_flatten batch.1 pins).map Prod.fst).append (report_names_sublist ..)

theorem restrict_forgets (batch : Batch) (pins : Pins) {v : Nat} (h : v ∈ pins.map Prod.fst) :
    v ∉ names (restrict batch pins) := by
  intro used
  rcases List.mem_append.mp used with exterior | localName
  · have inside := mem_exterior.mp exterior
    exact (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset batch.1 pins
      (List.mem_toFinset.mpr inside))).2 (List.mem_toFinset.mpr h)
  · obtain ⟨t,ht,seen⟩ := List.mem_flatMap.mp localName
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
    have absent : v ∉ pins.map Prod.fst := by simpa using (List.mem_filter.mp seen).2
    exact absent h

private theorem compact_of_empty {batch : Batch} (h : learn batch = []) : compact batch = batch := by
  simp [compact,h,FloodClosure.collision]

private theorem compact_of_collision {batch : Batch}
    (bad : FloodClosure.collision (learn batch) = true) : compact batch = ([[]],[]) := by
  simp [compact,bad]

private theorem dead_empty : learn (([[]] : CNF Nat),[]) = [] := by rfl

theorem compact_decreases {batch : Batch} (ready : Ready batch) (h : learn batch ≠ []) :
    (names (compact batch)).length < (names batch).length := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
  have before := learned_names ready hl
  by_cases bad : FloodClosure.collision (learn batch) = true
  · rw [compact_of_collision bad]
    exact List.length_pos_of_mem before
  have empty : (learn batch).isEmpty = false := Bool.eq_false_iff.mpr fun yes => h (List.isEmpty_iff.mp yes)
  simp only [compact,bad,empty,Bool.false_eq_true,ite_false]
  have gone := restrict_forgets batch (learn batch) (List.mem_map_of_mem hl)
  have sub := restrict_names_sublist batch (learn batch)
  exact sub.length_le.lt_of_ne (fun same => gone ((sub.eq_of_length same).symm ▸ before))

theorem compact_fixed {batch : Batch} (ready : Ready batch) :
    compact batch = batch ↔ learn batch = [] := by
  refine ⟨fun h => ?_,compact_of_empty⟩
  by_contra live
  have decrease := compact_decreases ready live
  rw [h] at decrease
  exact (Nat.lt_irrefl _) decrease

private theorem repeat_fixed {batch : Batch} (h : compact batch = batch) (n : Nat) :
    compact^[n] batch = batch := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,h]

private theorem repeated_spec (n : Nat) {batch : Batch} (ready : Ready batch) :
    Ready (compact^[n] batch) ∧ ((∃ a, Model (compact^[n] batch) a) ↔ ∃ a, Model batch a) := by
  induction n with
  | zero => exact ⟨ready,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨next,law⟩ := compact_spec ih.1
    exact ⟨next,law.trans ih.2⟩

theorem enough_to_close {batch : Batch} {n : Nat} (ready : Ready batch)
    (fuel : (names batch).length < n) : learn (compact^[n] batch) = [] := by
  induction n generalizing batch with
  | zero => omega
  | succ n ih =>
    by_cases empty : learn batch = []
    · simpa only [repeat_fixed (compact_of_empty empty)] using empty
    rw [Function.iterate_succ_apply]
    exact ih (compact_spec ready).1 (by have step := compact_decreases ready empty; omega)

abbrev State := Bool × Batch

def tick (s : State) : State :=
  if s.1 then s else
    let next := compact s.2
    (next == s.2,next)

def close (batch : Batch) : Batch :=
  (tick^[(names batch).length + 1] (false,batch)).2

private theorem tick_view {s : State} (sound : s.1 = true → compact s.2 = s.2) :
    (tick s).2 = compact s.2 ∧ ((tick s).1 = true → compact (tick s).2 = (tick s).2) := by
  by_cases h : s.1 = true
  · simp [tick,h,sound h]
  · have view : tick s = (compact s.2 == s.2,compact s.2) := by simp [tick,h]
    rw [view]
    refine ⟨rfl,?_⟩
    intro hit
    have eq : compact s.2 = s.2 := beq_iff_eq.mp hit
    exact congrArg compact eq

theorem close_projection (batch : Batch) :
    close batch = compact^[(names batch).length + 1] batch := by
  have loop (n : Nat) :
      let s := tick^[n] (false,batch)
      s.2 = compact^[n] batch ∧ (s.1 = true → compact s.2 = s.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(tick_view ih.2).1.trans (congrArg compact ih.1),(tick_view ih.2).2⟩
  exact (loop _).1

theorem close_spec {batch : Batch} (ready : Ready batch) :
    Ready (close batch) ∧ ((∃ a, Model (close batch) a) ↔ ∃ a, Model batch a) ∧
      learn (close batch) = [] := by
  rw [close_projection]
  obtain ⟨next,law⟩ := repeated_spec ((names batch).length + 1) ready
  exact ⟨next,law,enough_to_close ready (Nat.lt_succ_self _)⟩

theorem close_of_one_more {batch : Batch} (h : learn (compact batch) = []) :
    close batch = compact batch := by
  rw [close_projection,Function.iterate_succ_apply,repeat_fixed (compact_of_empty h)]

def afterFirst (held width : Nat) (first : Batch) : Option Bool :=
  (Tables.decide held width first).orElse fun _ => Tables.decide held width (close first)

def decide (held width : Nat) (batch : Batch) : Option Bool :=
  (Tables.decide held width batch).orElse fun _ => afterFirst held width (compact batch)

theorem after_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (found : afterFirst held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases prior : Tables.decide held width batch with
  | none =>
    obtain ⟨next,law,_⟩ := close_spec ready
    exact (Tables.decide_exact next (by simpa [afterFirst,prior] using found)).trans law
  | some a =>
    have same : a = b := by simpa [afterFirst,prior] using found
    exact same ▸ Tables.decide_exact ready prior

theorem decide_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (found : decide held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases prior : Tables.decide held width batch with
  | none =>
    obtain ⟨next,law⟩ := compact_spec ready
    exact (after_exact next (by simpa [decide,prior] using found)).trans law
  | some a =>
    have same : a = b := by simpa [decide,prior] using found
    exact same ▸ Tables.decide_exact ready prior

theorem decide_retains {held width : Nat} {batch : Batch} {b : Bool}
    (h : Consensus.decide held width batch = some b) : decide held width batch = some b := by
  cases prior : Tables.decide held width batch with
  | some a => simpa [Consensus.decide,decide,prior] using h
  | none =>
    have same : Tables.decide held width (compact batch) = some b := by
      simpa [Consensus.decide,prior] using h
    simp [decide,afterFirst,prior,same]

def attempt (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide held width)

theorem attempt_exact {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (found : attempt rankCap phaseCap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ready,law⟩ := collect_spec collected
  exact (decide_exact ready answer).trans law

theorem attempt_retains {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (h : Consensus.attempt rankCap phaseCap held width s = some b) :
    attempt rankCap phaseCap held width s = some b := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp h
  simp [attempt,collected,decide_retains answer]

def solveMixed (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineRelativeBasis.solveRank rankCap s).orElse fun _ => attempt rankCap phaseCap held width s

theorem solve_mixed_exact {k cap held width : Nat} {s : Mixed} {b : Bool}
    (found : solveMixed k cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases prior : AffineRelativeBasis.solveRank k s with
  | none => exact attempt_exact (by simpa [solveMixed,prior] using found)
  | some a =>
    have eq : a = b := by simpa [solveMixed,prior] using found
    exact eq ▸ AffineRelativeBasis.solveRank_exact prior

def solveCNF (rankCap phaseCap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Affine.compile f).bind (solveMixed rankCap phaseCap held width)

theorem solve_cnf_exact {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF k cap held width f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_mixed_exact answer).trans (Affine.compile_exact compiled)

def fromSAT (rankCap phaseCap held width cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Horn.fromSAT cap oldCap f).orElse fun _ => solveCNF rankCap phaseCap held width f

theorem from_sat_exact {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : fromSAT k phases held width cap oldCap f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Horn.fromSAT cap oldCap f with
  | none => exact solve_cnf_exact (by simpa [fromSAT,prior] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,prior] using found
    exact eq ▸ Horn.from_sat_exact prior

theorem preserves_answer {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : Consensus.fromSAT k phases held width cap oldCap f = some b) :
    fromSAT k phases held width cap oldCap f = some b := by
  cases prior : Horn.fromSAT cap oldCap f with
  | some a => simpa [Consensus.fromSAT,fromSAT,prior] using old
  | none =>
    have viaRank : Consensus.solveCNF k phases held width f = some b := by
      simpa [Consensus.fromSAT,prior] using old
    obtain ⟨s,compiled,priorMixed⟩ := Option.bind_eq_some_iff.mp viaRank
    cases global : AffineRelativeBasis.solveRank k s with
    | some a =>
      have eq : a = b := by simpa [Consensus.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,eq]
    | none =>
      have oldLocal : Consensus.attempt k phases held width s = some b := by
        simpa [Consensus.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,attempt_retains oldLocal]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Closure

