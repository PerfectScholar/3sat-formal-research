import ResidualSeedAutarkyCompactBoundaryTablesQuartetParity

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open CoverEliminate.AffineFrame (prepareFrame withTape)

set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
attribute [local irreducible] ParityChain.decideLive

abbrev Exit := CoverEliminate.AffineFrame.Tape → AffineAbsorption.State → Option Bool

def solveWithExit (exit : Exit) (extra : XORSAT.System) (ts : CoverEliminate.Network) : Option Bool :=
  let combined := extra ++ CoverEliminate.AffineFrame.frame ts
  let tape := prepareFrame combined
  if AffineSharedElimination.Update.accepts tape [] then
    exit tape (combined,CoverEliminate.Clauses.decode (withTape tape ts))
  else some false

def solveWith (extra : XORSAT.System) (ts : CoverEliminate.Network) : Option Bool :=
  solveWithExit (fun _ => ParityChain.decideLive) extra ts

def solveUsing (exit : Exit) (s : AffineAbsorption.State) : Option Bool :=
  if s.2.all (fun r => decide (r.length ≤ 3)) then
    let learned := learn s.2
    if learned.isEmpty then none else solveWithExit exit (s.1 ++ learned) (Closure.pack s.2)
  else none

def solve : AffineAbsorption.State → Option Bool := solveUsing (fun _ => ParityChain.decideLive)

def sat (f : CNF Nat) : Option Bool := solve ([],f)

private theorem holds_append (u v : XORSAT.System) (a : Nat → Bool) :
    (u ++ v).Holds a ↔ u.Holds a ∧ v.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

private theorem live_exact (es : XORSAT.System) :
    AffineSharedElimination.Update.accepts (prepareFrame es) [] = true ↔ XORSAT.Satisfiable es := by
  unfold prepareFrame
  rw [AffineSharedElimination.Update.accepts_exact (by simp [AffineSharedElimination.Update.Covered])
    (by simp [AffineSharedElimination.Update.Covered])]
  simp [XORSAT.Satisfiable,AffineSystem.Holds]

def Models (extra : XORSAT.System) (ts : CoverEliminate.Network) (a : Nat → Bool) : Prop :=
  extra.Holds a ∧ ∀ t ∈ ts,CoverEliminate.read (t.1.filter a) t = 0

theorem combined_model {extra : XORSAT.System} {ts : CoverEliminate.Network}
    (width : CoverEliminate.Polarity.Bounded ts) (a : Nat → Bool) :
    let combined := extra ++ CoverEliminate.AffineFrame.frame ts
    (combined.Holds a ∧
      (CoverEliminate.Clauses.decode (withTape (prepareFrame combined) ts)).eval a = true) ↔
      Models extra ts a := by
  let combined := extra ++ CoverEliminate.AffineFrame.frame ts
  have extendsFrame : CoverEliminate.AffineFrame.frame ts ⊆ combined := fun _ h => List.mem_append_right _ h
  have read {h : combined.Holds a} := CoverEliminate.AffineFrame.withFrame_read extendsFrame width h
  constructor
  · rintro ⟨affine,okay⟩
    exact ⟨((holds_append ..).mp affine).1,(read (h := affine)).mp okay⟩
  · rintro ⟨prior,okay⟩
    have affine : combined.Holds a :=
      (holds_append ..).mpr ⟨prior,CoverEliminate.AffineFrame.frame_sound width okay⟩
    exact ⟨affine,(read (h := affine)).mpr okay⟩

def SoundExit (exit : Exit) : Prop :=
  ∀ {es : XORSAT.System} {f : CNF Nat} {b : Bool}, XORSAT.Satisfiable es →
    exit (prepareFrame es) (es,f) = some b → (b = true ↔ Satisfiable (es,f))

theorem solveWithExit_exact {exit : Exit} (sound : SoundExit exit)
    {extra : XORSAT.System} {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (hit : solveWithExit exit extra ts = some b) :
    b = true ↔ ∃ a,Models extra ts a := by
  unfold solveWithExit at hit
  dsimp only at hit
  split at hit
  · rename_i live
    exact (sound ((live_exact _).mp live) hit).trans (exists_congr (combined_model width))
  · rename_i dead
    cases Option.some.inj hit
    constructor
    · intro no
      cases no
    · rintro ⟨a,okay⟩
      have affine := ((combined_model width a).mpr okay).1
      exact (dead ((live_exact _).mpr ⟨a,affine⟩)).elim

theorem solveWith_exact {extra : XORSAT.System} {ts : CoverEliminate.Network} {b : Bool}
    (width : CoverEliminate.Polarity.Bounded ts) (hit : solveWith extra ts = some b) :
    b = true ↔ ∃ a,Models extra ts a :=
  solveWithExit_exact (fun live found => ParityChain.decideLive_exact live found) width hit

private theorem pack_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    CoverEliminate.Polarity.Bounded (Closure.pack f) := by
  intro t used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  change (clauseNames r).length ≤ 3
  exact (List.dedup_sublist _).length_le.trans (by simpa [clauseNames] using width r hr)

private theorem read_pack {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (∀ t ∈ Closure.pack f,CoverEliminate.read (t.1.filter a) t = 0) ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  simp only [Closure.pack,List.forall_mem_map]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  change CoverEliminate.read ((clauseNames r).filter a) (Closure.clauseFactor r) = 0 ↔ r.eval a = true
  rw [Closure.factor_read (width r hr)]
  have same : r.eval ((clauseNames r).filter a).contains = r.eval a := by
    apply Clause.eval_congr
    intro l used
    have covered : l.1 ∈ clauseNames r := List.mem_dedup.mpr (List.mem_map_of_mem used)
    simp [covered]
  rw [same]

theorem solveUsing_exact {exit : Exit} (sound : SoundExit exit) {s : AffineAbsorption.State} {b : Bool}
    (hit : solveUsing exit s = some b) : b = true ↔ Satisfiable s := by
  unfold solveUsing at hit
  split at hit
  · rename_i good
    have width : ∀ r ∈ s.2,r.length ≤ 3 :=
      fun r hr => of_decide_eq_true (List.all_eq_true.mp good r hr)
    dsimp only at hit
    split at hit
    · contradiction
    · refine (solveWithExit_exact sound (pack_width width) hit).trans ?_
      apply exists_congr
      intro a
      simp only [Models,holds_append,read_pack width]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,learn_sound h.2⟩,h.2⟩⟩
  · contradiction

theorem solve_exact {s : AffineAbsorption.State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Satisfiable s :=
  solveUsing_exact (fun live found => ParityChain.decideLive_exact live found) hit

theorem sat_exact {f : CNF Nat} {b : Bool} (hit : sat f = some b) :
    b = true ↔ f.Satisfiable := by
  refine (solve_exact hit).trans ?_
  exact ⟨fun ⟨a,_,model⟩ => ⟨a,model⟩,fun ⟨a,model⟩ => ⟨a,fun _ h => (List.not_mem_nil h).elim,model⟩⟩

#print axioms combined_model
#print axioms solveWithExit_exact
#print axioms solveUsing_exact
#print axioms solveWith_exact
#print axioms solve_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity
