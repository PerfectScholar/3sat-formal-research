import ResidualColourPaletteBoundaryGateWitnessSparse

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse

open Cslib.Logic.PL
open Support (Bank Scope Table Setup)
open WitnessSplit (Covered)
open WitnessPath (Edges)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

private theorem marked_covers {s : Scope} {es : Edges} (original : es ⊆ WitnessPath.initial s)
    {a : Row → Literal Nat} (mark : Marked es (graph (s,es)) a) : Covered s.1 s.2 := by
  let g := graph (s,es)
  have inGraph {r : Row} (hr : r ∈ s.2) : liveRow (es,r) ∈ g.1 :=
    List.mem_dedup.mpr (List.mem_map_of_mem hr)
  have fromGraph {r : Row} (hr : r ∈ g.1) : a r ∈ s.2.flatten := by
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    exact List.mem_flatten.mpr ⟨old,ho,(liveRow_exact.mp (mark.1 _ hr).1).1⟩
  have allows {p q : Literal Nat} (used : (p,q) ∈ es) : Support.allowedPair s.1 p q = true :=
    (WitnessPairLearning.edges_exact.mp (original used)).2.2.2.2.1
  refine ⟨g.1.map a,?_,(Witness.clique_exact _).mpr ?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact fromGraph hr
  · intro p hp q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    by_cases eq : r = t
    · subst t
      exact allows (mark.1 r hr).2
    · by_cases joined : adjacent (g.2,(r,t)) = true
      · exact allows (mark.2 r hr t ht eq joined)
      · have noConflict : conflict (s.1,(r,t)) ≠ true := by
          intro bad
          have stored : (r,t) ∈ g.2 :=
            List.mem_filter.mpr ⟨links_exact.mpr ⟨hr,ht,fun reverse => eq reverse.symm⟩,bad⟩
          exact joined (adjacent_exact.mpr (Or.inl stored))
        have all : (r.all fun p => t.all fun l => WitnessSeparator.compatibleWith ((s.1,p),l)) = true := by
          cases h : r.all (fun p => t.all fun l => WitnessSeparator.compatibleWith ((s.1,p),l))
          · exact (noConflict (by unfold conflict; rw [h]; rfl)).elim
          · rfl
        have fit := List.all_eq_true.mp (List.all_eq_true.mp all _ (mark.1 r hr).1) _ (mark.1 t ht).1
        exact (Bool.and_eq_true_iff.mp fit).1
  · intro r hr
    let live := liveRow (es,r)
    have seen := inGraph hr
    exact ⟨a live,(liveRow_exact.mp (mark.1 live seen).1).1,List.mem_map_of_mem seen⟩

private theorem graph_marks {s : Scope} {es : Edges} (valid : WitnessPath.Supported s.2 es)
    (good : Regular es) (live : WitnessPath.killed (s.2,es) ≠ true)
    (empty : (sweep (graph (s,es))).1 = []) :
    ∃ a,Marked es (graph (s,es)) a := by
  apply sweep_lifts (es := es) (g := graph (s,es)) ?_ ?_ (live_support good valid) good empty
  · intro r hr
    exact live_nonempty live hr
  · intro r hr p hp
    obtain ⟨before,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    exact (liveRow_exact.mp hp).2

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) : b = true ↔ Covered s.1 s.2 := by
  let p : WitnessPath.State := (s.2,WitnessPath.initial s)
  let es := WitnessPath.close p
  unfold solve finish at hit
  split at hit
  · rename_i bad
    cases hit
    exact ⟨Bool.noConfusion,fun yes => (WitnessPath.killed_refutes bad yes).elim⟩
  · rename_i live
    split at hit
    · rename_i empty
      cases hit
      have noRows : (sweep (graph (s,es))).1 = [] := List.isEmpty_iff.mp empty
      have good := close_regular (q := p) (initial_regular s)
      obtain ⟨a,mark⟩ := graph_marks (s := s) (es := es) (WitnessPath.close_supported p) good live noRows
      have inside : es ⊆ WitnessPath.initial s := (WitnessPath.close_sublist p).subset
      exact ⟨fun _ => marked_covers (s := s) inside mark,fun _ => rfl⟩
    · cases hit

def direct (s : Scope) : Option Bool :=
  WitnessSeparator.meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessPath.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  unfold direct at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((solve_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (solve_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i live
    have sat : (Cones.board f).Satisfiable :=
      not_not.mp (fun no => live ((WitnessSeparator.board_flag f).mpr no))
    exact (direct_exact hit).trans ⟨fun each => (WitnessSplit.decomposition_exact f).mpr ⟨sat,each⟩,
      fun yes => ((WitnessSplit.decomposition_exact f).mp yes).2⟩

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessPath.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse
