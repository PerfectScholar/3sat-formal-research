import ResidualCyclicWindowAffineBinaryCutLinks

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)

set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

def offer (rankCap localCap : Nat) (s : State) (g : Names) : Option Bool :=
  Regional.attempt rankCap localCap (compile s g)

theorem offer_exact {rankCap localCap : Nat} {s : State} {g : Names} {b : Bool}
    (got : offer rankCap localCap s g = some b) : b = true ↔ Satisfiable s :=
  (Regional.attempt_exact got).trans (compile_exact s g)


namespace Sites
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (layout)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (localDirect attempt_isSome_of_direct)
end Sites

theorem offer_ready (rankCap localCap : Nat) (s : State) (g : Names) (width : ∀ c ∈ s.2,c.length ≤ 2)
    (ready : let q := compile s g; let catalog := Sites.layout q
      ∀ b ∈ catalog.1,(Sites.localDirect q catalog b).isSome = true) :
    (offer rankCap localCap s g).isSome = true :=
  Sites.attempt_isSome_of_direct rankCap localCap (compile_width width g) ready


def atCut (rankCap localCap : Nat) (p : ProjectedCut.Cache) (g : Names) : Option Bool :=
  offer rankCap localCap (LocalRebase.strengthen (ProjectedCut.catalog p g) g) g

theorem atCut_exact {rankCap localCap : Nat} {s : State} {g : Names} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (region : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (got : atCut rankCap localCap (ProjectedCut.prepare s) g = some b) : b = true ↔ Satisfiable s := by
  exact (offer_exact got).trans
    ((LocalRebase.strengthen_exact _ g (ProjectedCut.catalog_valid s width region)).trans
      (ProjectedCut.trim_exact s width region))

def pick (rankCap localCap : Nat) (s : State) : Option Bool :=
  let p := ProjectedCut.prepare s
  (Marginal.layout s).findSome? (atCut rankCap localCap p)

theorem pick_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : pick rankCap localCap s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨g,found,hit⟩ := List.exists_of_findSome?_eq_some got
  exact atCut_exact width (CutStream.layout_local found) hit

def solveResidual (rankCap localCap : Nat) (s : State) : Option Bool :=
  (pick rankCap localCap s).orElse fun _ => ProjectedCut.solveResidual rankCap localCap s

theorem solveResidual_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : solveResidual rankCap localCap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => pick_exact width)
    (fun _ => ProjectedCut.solveResidual_exact width) got

def branch (rankCap localCap n : Nat) (phase : Bool) (es : Rows) : Option Bool :=
  pick rankCap localCap (Orientation.reduced n phase es)

def attempt (rankCap localCap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch rankCap localCap (Boundary.header s) false s.1,
      branch rankCap localCap (Boundary.header s) true s.1)
  else none

private theorem attempt_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap localCap s = some b) : b = true ↔ Satisfiable s := by
  by_cases supported : Orientation.recognized s = true
  · have out : Orientation.merge (branch rankCap localCap (Boundary.header s) false s.1,
        branch rankCap localCap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,supported,ite_true] using hit
    have each (t x : Bool) (got : branch rankCap localCap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      pick_exact (Orientation.formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (known : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) out).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp supported)).symm
  · simp [attempt,supported] at hit

def tryCNF (rankCap localCap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rankCap localCap (TwoEdgePaths.image f)).orElse fun _ => ProjectedCut.tryCNF rankCap localCap f

theorem tryCNF_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryCNF rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f)) (fun _ => ProjectedCut.tryCNF_exact) hit

#print axioms tryCNF_exact
#print axioms offer_exact
#print axioms offer_ready
#print axioms atCut_exact
#print axioms pick_exact
#print axioms solveResidual_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks
