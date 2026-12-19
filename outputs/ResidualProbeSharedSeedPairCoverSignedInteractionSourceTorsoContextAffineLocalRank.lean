import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalPhases

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1500000

def packet (rankCap phaseCap : Nat) (s : Mixed) (base : CNF Nat) (global b : Names) : Option (CNF Nat) :=
  inspect rankCap phaseCap base (piece s b) (boundary global b)

def build (rankCap phaseCap : Nat) (s : Mixed) (out : Layout) : List (Option (CNF Nat)) :=
  out.1.map (packet rankCap phaseCap s out.2 out.2.distinctVars)

def compile (rankCap phaseCap : Nat) (s : Mixed) : Option (CNF Nat) :=
  if s.2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve s.1 then
      let out := layout s
      Context.finish out.2 (build rankCap phaseCap s out)
    else some [[]]
  else none

theorem build_mem {k cap : Nat} {s : Mixed} {g : CNF Nat} :
    some g ∈ build k cap s (layout s) ↔
      ∃ b ∈ (layout s).1, packet k cap s (layout s).2 (layout s).2.distinctVars b = some g :=
  List.mem_map

theorem finish_width {k cap : Nat} {s : Mixed} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2)
    (found : Context.finish (layout s).2 (build k cap s (layout s)) = some g) :
    ∀ r ∈ g, r.length ≤ 2 := by
  unfold Context.finish at found
  split at found
  · obtain rfl := Option.some.inj found
    intro r hr
    rcases List.mem_append.mp hr with outside | extra
    · exact cross_width thin r outside
    · obtain ⟨out,used,inside⟩ := List.mem_flatten.mp extra
      have listed : some out ∈ build k cap s (layout s) := by simpa using List.mem_filterMap.mp used
      obtain ⟨b,_,packet⟩ := build_mem.mp listed
      exact inspect_width packet r inside
  · contradiction

theorem finish_exact {k cap : Nat} {s : Mixed} {g : CNF Nat} (thin : ProjectedPins.Binary s.2)
    (live : XORSAT.Satisfiable s.1)
    (found : Context.finish (layout s).2 (build k cap s (layout s)) = some g) :
    g.Satisfiable ↔ Satisfiable s := by
  let loc := layout s
  let report := build k cap s loc
  change Context.finish loc.2 report = some g at found
  unfold Context.finish at found
  split at found
  · rename_i ready
    obtain rfl := Option.some.inj found
    let out := assemble loc.2 report
    rw [← regional_sat s live]
    change (∃ a : Nat → Bool, out.eval a = true) ↔ ∃ a, RegionalModels s a
    have rule {b : Names} {a : Nat → Bool} {q : CNF Nat}
        (seen : packet k cap s loc.2 loc.2.distinctVars b = some q) (base : loc.2.eval a = true) :
        q.eval a = true ↔ Extends (piece s b) (boundary loc.2.distinctVars b) a :=
      inspect_exact seen (cross_width thin) (piece_width thin b) base
    apply exists_congr fun a => ?_
    constructor
    · intro model
      have allRows := (CNF.eval_eq_true_iff _ _).mp model
      have base : loc.2.eval a = true := (CNF.eval_eq_true_iff _ _).mpr
        fun r hr => allRows r (List.mem_append_left _ hr)
      refine ⟨base,?_⟩
      intro b hb
      have listed : packet k cap s loc.2 loc.2.distinctVars b ∈ report := List.mem_map_of_mem hb
      obtain ⟨q,selected⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ready _ listed)
      have qIn : q ∈ report.filterMap id := List.mem_filterMap.mpr ⟨_,listed,selected⟩
      have localYes : q.eval a = true := (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
        allRows r (List.mem_append_right _ (List.mem_flatten.mpr ⟨q,qIn,hr⟩))
      exact (rule selected base).mp localYes
    · rintro ⟨base,locals⟩
      apply (CNF.eval_eq_true_iff _ _).mpr
      intro r hr
      rcases List.mem_append.mp hr with short | extra
      · exact (CNF.eval_eq_true_iff _ _).mp base r short
      · obtain ⟨q,hq,inside⟩ := List.mem_flatten.mp extra
        have all : some q ∈ report := by simpa using List.mem_filterMap.mp hq
        obtain ⟨b,hb,ready⟩ := build_mem.mp all
        have holds := (rule ready base).mpr (locals b hb)
        exact (CNF.eval_eq_true_iff _ _).mp holds r inside
  · contradiction

theorem compile_width {k cap : Nat} {s : Mixed} {g : CNF Nat} (found : compile k cap s = some g) :
    ProjectedPins.Binary g := by
  by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
  · have width : ProjectedPins.Binary s.2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp thin r hr)
    by_cases live : XORSAT.solve s.1 = true
    · exact finish_width width (by simpa only [compile,thin,live,ite_true] using found)
    · obtain rfl := Option.some.inj (by simpa only [compile,thin,ite_true,ite_eq_right live] using found :
        some ([[]] : CNF Nat) = some g)
      intro r hr
      simp_all
  · simp [compile,thin] at found

theorem compile_exact {k cap : Nat} {s : Mixed} {g : CNF Nat} (found : compile k cap s = some g) :
    g.Satisfiable ↔ Satisfiable s := by
  by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
  · have width : ProjectedPins.Binary s.2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp thin r hr)
    by_cases live : XORSAT.solve s.1 = true
    · exact finish_exact width ((XORSAT.solve_eq_true_iff _).mp live)
        (by simpa only [compile,thin,live,ite_true] using found)
    · obtain rfl := Option.some.inj (by simpa only [compile,thin,ite_true,ite_eq_right live] using found :
        some ([[]] : CNF Nat) = some g)
      have no : ¬ Satisfiable s := fun ⟨a,hw,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,hw⟩)
      simp [CNF.Satisfiable,CNF.eval_cons,no]
  · simp [compile,thin] at found

def attempt (rankCap phaseCap : Nat) (s : Mixed) : Option Bool :=
  (compile rankCap phaseCap s).map TwoSAT.solve

theorem attempt_exact {rankCap phaseCap : Nat} {s : Mixed} {b : Bool}
    (found : attempt rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨g,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (TwoSAT.solve_eq_true_iff_mem _).trans
    (mem_TwoSAT.trans ((and_iff_right (compile_width selected)).trans (compile_exact selected)))

def solveMixed (rankCap phaseCap : Nat) (s : Mixed) : Option Bool :=
  (AffineRelativeBasis.solveRank rankCap s).orElse fun _ => attempt rankCap phaseCap s

theorem solve_mixed_exact {rankCap phaseCap : Nat} {s : Mixed} {b : Bool}
    (found : solveMixed rankCap phaseCap s = some b) : b = true ↔ Satisfiable s := by
  cases old : AffineRelativeBasis.solveRank rankCap s with
  | none => exact attempt_exact (by simpa [solveMixed,old] using found)
  | some a =>
    have eq : a = b := by simpa [solveMixed,old] using found
    subst b
    exact AffineRelativeBasis.solveRank_exact old

def solveCNF (rankCap phaseCap : Nat) (f : CNF Nat) : Option Bool :=
  (Affine.compile f).bind (solveMixed rankCap phaseCap)

theorem solve_cnf_exact {rankCap phaseCap : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF rankCap phaseCap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_mixed_exact answer).trans (Affine.compile_exact compiled)

def fromSAT (rankCap phaseCap cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Horn.fromSAT cap oldCap f).orElse fun _ => solveCNF rankCap phaseCap f

theorem from_sat_exact {rankCap phaseCap cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : fromSAT rankCap phaseCap cap oldCap f = some b) : b = true ↔ f.Satisfiable := by
  cases old : Horn.fromSAT cap oldCap f with
  | none => exact solve_cnf_exact (by simpa [fromSAT,old] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,old] using found
    subst b
    exact Horn.from_sat_exact old

theorem preserves_answer {rankCap phaseCap cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : Affine.fromSAT rankCap cap oldCap f = some b) : fromSAT rankCap phaseCap cap oldCap f = some b := by
  cases prior : Horn.fromSAT cap oldCap f with
  | some a => simpa [Affine.fromSAT,fromSAT,prior] using found
  | none =>
    have viaAffine : Affine.attempt rankCap f = some b := by simpa [Affine.fromSAT,prior] using found
    obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp viaAffine
    simp [fromSAT,prior,solveCNF,compiled,solveMixed,answer]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
