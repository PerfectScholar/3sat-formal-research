import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankPrices

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1550000

def binary (r : Report) : Option (CNF Nat) := Context.summarize r.1 r.2.1 r.2.2

def binaryFinish (batch : Batch) : Option (CNF Nat) := Context.finish batch.1 (batch.2.map binary)

def decide (held width : Nat) (batch : Batch) : Option Bool :=
  match binaryFinish batch with
  | some g => some (TwoSAT.solve g)
  | none => CoverEliminate.Order.Interface.solve held 0 width (prices batch)

theorem binary_model {batch : Batch} (ready : Ready batch) {r : Report} (hr : r ∈ batch.2)
    {g : CNF Nat} (found : binary r = some g) {a : Nat → Bool} (base : batch.1.eval a = true) :
    g.eval a = true ↔ stamp r.1 a ∈ r.2.2 := by
  have inPhase : stamp r.1 a ∈ r.2.1 := ((ready.2 r hr).1 _).mpr
    ((ProjectedPins.projection_exact ready.1 r.1 _).mpr ⟨a,base,rfl⟩)
  obtain ⟨same,law⟩ := Context.summarize_output found
  have names : ∀ row ∈ g, ∀ l ∈ row, l.1 ∈ r.1 :=
    fun row used => (Context.hull_shape r.1 _ row (same ▸ used)).2
  exact (Context.accepts_exact names a).symm ▸ law _ inPhase

theorem binary_finish_exact {batch : Batch} {g : CNF Nat} (ready : Ready batch)
    (found : binaryFinish batch = some g) :
    ProjectedPins.Binary g ∧ (g.Satisfiable ↔ ∃ a, Model batch a) := by
  simp only [binaryFinish,Context.finish] at found
  split at found
  · rename_i complete
    obtain rfl := Option.some.inj found
    let reports := batch.2.map binary
    let family := reports.filterMap id
    have selected {d : CNF Nat} (hd : d ∈ family) : ∃ r ∈ batch.2, binary r = some d := by
      obtain ⟨opt,listed,computed⟩ := List.mem_filterMap.mp hd
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp listed
      exact ⟨r,hr,eq.trans computed⟩
    constructor
    · intro row hr
      rcases List.mem_append.mp hr with old | extra
      · exact ready.1 row old
      · obtain ⟨d,listed,live⟩ := List.mem_flatten.mp extra
        obtain ⟨r,_,wrote⟩ := selected listed
        obtain ⟨eq,_⟩ := Context.summarize_output wrote
        exact (Context.hull_shape r.1 r.2.2 row (eq ▸ live)).1
    · apply exists_congr fun a => ?_
      constructor
      · intro model
        have seen := (CNF.eval_eq_true_iff _ _).mp model
        have base : batch.1.eval a = true :=
          (CNF.eval_eq_true_iff _ _).mpr fun row hr => seen row (List.mem_append_left _ hr)
        refine ⟨base,?_⟩
        intro r hr
        have listed : binary r ∈ reports := List.mem_map_of_mem hr
        obtain ⟨d,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp complete _ listed)
        have member : d ∈ family := List.mem_filterMap.mpr ⟨_,listed,wrote⟩
        exact (binary_model ready hr wrote base).mp ((CNF.eval_eq_true_iff _ _).mpr fun row used =>
          seen row (List.mem_append_right _ (List.mem_flatten.mpr ⟨d,member,used⟩)))
      · rintro ⟨base,locals⟩
        apply (CNF.eval_eq_true_iff _ _).mpr
        intro row used
        rcases List.mem_append.mp used with old | extra
        · exact (CNF.eval_eq_true_iff _ _).mp base row old
        · obtain ⟨d,hd,hr⟩ := List.mem_flatten.mp extra
          obtain ⟨r,live,wrote⟩ := selected hd
          exact (CNF.eval_eq_true_iff _ _).mp
            ((binary_model ready live wrote base).mpr (locals r live)) row hr
  · contradiction

theorem decide_exact {held width : Nat} {batch : Batch} {b : Bool} (ready : Ready batch)
    (answer : decide held width batch = some b) : b = true ↔ ∃ a, Model batch a := by
  cases compiled : binaryFinish batch with
  | none =>
    have got : CoverEliminate.Order.Interface.solve held 0 width (prices batch) = some b := by
      simpa only [decide,compiled] using answer
    exact (CoverEliminate.Order.Interface.solve_exact got).trans (prices_exact batch ready)
  | some g =>
    have eq : TwoSAT.solve g = b := by simpa only [decide,compiled,Option.some.injEq] using answer
    have spec := binary_finish_exact ready compiled
    exact eq ▸ ((TwoSAT.solve_eq_true_iff_mem _).trans
      (mem_TwoSAT.trans ((and_iff_right spec.1).trans spec.2)))

private theorem collect_binary_maps (reports : List (Option Report))
    (all : (reports.map fun r => r.bind binary).all Option.isSome = true) :
    reports.all Option.isSome = true ∧
      (reports.filterMap id).map binary = reports.map (fun r => r.bind binary) := by
  induction reports with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rest ih =>
    cases r with
    | none => simp at all
    | some report =>
      simp only [List.map_cons,List.all_cons,Bool.and_eq_true,Option.bind_some] at all
      obtain ⟨complete,same⟩ := ih all.2
      refine ⟨by simp [complete],?_⟩
      change binary report :: (rest.filterMap id).map binary =
        binary report :: rest.map (fun r => r.bind binary)
      rw [same]

private theorem binary_gather (k cap : Nat) (s : Mixed) (out : Layout) :
    LocalRank.build k cap s out = (gather k cap s out).map (fun r => r.bind binary) := by
  unfold LocalRank.build gather
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  exact binary_from_observe ..

theorem collect_keeps_binary {k cap : Nat} {s : Mixed} {g : CNF Nat}
    (old : LocalRank.compile k cap s = some g) :
    ∃ batch, collect k cap s = some batch ∧ binaryFinish batch = some g := by
  by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
  · by_cases live : XORSAT.solve s.1 = true
    · let out := layout s
      let rs := gather k cap s out
      have compiled : Context.finish out.2 (rs.map (fun r => r.bind binary)) = some g := by
        simpa only [LocalRank.compile,thin,live,ite_true,binary_gather,out,rs] using old
      have all : (rs.map fun r => r.bind binary).all Option.isSome = true := by
        by_contra no
        simp only [Context.finish,ite_eq_right no] at compiled
        contradiction
      have ⟨complete,same⟩ := collect_binary_maps rs all
      refine ⟨(out.2,rs.filterMap id),?_,?_⟩
      · change (if s.2.all AffineBinaryAbsorption.binary then
          if XORSAT.solve s.1 then finish out.2 rs else some ([[]],[]) else none) = _
        simp [thin,live,finish,complete]
      · change Context.finish out.2 ((rs.filterMap id).map binary) = some g
        rw [same]
        exact compiled
    · have eq : ([[]] : CNF Nat) = g := Option.some.inj
        (by simpa only [LocalRank.compile,thin,ite_true,ite_eq_right live] using old)
      subst g
      exact ⟨([[]],[]),by simp [collect,thin,live],rfl⟩
  · simp [LocalRank.compile,thin] at old

def attempt (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide held width)

theorem attempt_exact {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (found : attempt rankCap phaseCap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp found
  have ⟨ready,exactModel⟩ := collect_spec collected
  exact (decide_exact ready answer).trans exactModel

theorem attempt_retains {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (old : LocalRank.attempt rankCap phaseCap s = some b) : attempt rankCap phaseCap held width s = some b := by
  obtain ⟨g,compiled,rfl⟩ := Option.map_eq_some_iff.mp old
  obtain ⟨batch,collected,answer⟩ := collect_keeps_binary compiled
  simp [attempt,collected,decide,answer]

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
    (old : LocalRank.fromSAT k phases cap oldCap f = some b) : fromSAT k phases held width cap oldCap f = some b := by
  cases prior : Horn.fromSAT cap oldCap f with
  | some a => simpa [LocalRank.fromSAT,fromSAT,prior] using old
  | none =>
    have viaRank : LocalRank.solveCNF k phases f = some b := by simpa [LocalRank.fromSAT,prior] using old
    obtain ⟨s,compiled,priorMixed⟩ := Option.bind_eq_some_iff.mp viaRank
    cases global : AffineRelativeBasis.solveRank k s with
    | some a =>
      have eq : a = b := by simpa [LocalRank.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,eq]
    | none =>
      have oldLocal : LocalRank.attempt k phases s = some b := by simpa [LocalRank.solveMixed,global] using priorMixed
      have newLocal : attempt k phases held width s = some b := attempt_retains oldLocal
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,newLocal]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
