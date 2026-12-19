import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def direct (s : State) : Option Bool := decideDenied s []

theorem direct_exact {s : State} {b : Bool} (hit : direct s = some b) :
    b = true ↔ Satisfiable s := by
  simpa only [Clause.eval_nil,and_true,Satisfiable] using decide_denied_exact hit

def solveState (s : State) : Option Bool :=
  (direct s).orElse fun _ => Signed.Transposed.solveState s

theorem solveState_exact {s : State} {b : Bool} (hit : solveState s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => direct_exact)
    (fun _ => Signed.Transposed.solveState_exact) hit

def offer (s : State) (g : Names) : Option Bool :=
  solveState (BinaryCutLinks.compile s g)

theorem offer_exact {s : State} {g : Names} {b : Bool}
    (got : offer s g = some b) : b = true ↔ Satisfiable s :=
  (solveState_exact got).trans (BinaryCutLinks.compile_exact s g)

def atCut (p : ProjectedCut.Cache) (g : Names) : Option Bool :=
  offer (LocalRebase.strengthen (ProjectedCut.catalog p g) g) g

theorem atCut_exact {s : State} {g : Names} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (region : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (got : atCut (ProjectedCut.prepare s) g = some b) : b = true ↔ Satisfiable s :=
  (offer_exact got).trans
    ((LocalRebase.strengthen_exact _ g (ProjectedCut.catalog_valid s width region)).trans
      (ProjectedCut.trim_exact s width region))

def pick (s : State) : Option Bool :=
  let p := ProjectedCut.prepare s
  (Marginal.layout s).findSome? (atCut p)

theorem pick_exact {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : pick s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨g,found,hit⟩ := List.exists_of_findSome?_eq_some got
  exact atCut_exact width (CutStream.layout_local found) hit

def solveResidual (rankCap localCap : Nat) (s : State) : Option Bool :=
  (pick s).orElse fun _ => Signed.Transposed.solveResidual rankCap localCap s

theorem solveResidual_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : solveResidual rankCap localCap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => pick_exact width)
    (fun _ => Signed.Transposed.solveResidual_exact width) got

def branch (n : Nat) (phase : Bool) (es : Rows) : Option Bool :=
  pick (Orientation.reduced n phase es)

def attempt (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch (Boundary.header s) false s.1,branch (Boundary.header s) true s.1)
  else none

private theorem attempt_exact {s : State} {b : Bool}
    (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  by_cases supported : Orientation.recognized s = true
  · have out : Orientation.merge (branch (Boundary.header s) false s.1,
        branch (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,supported,ite_true] using hit
    have each (t x : Bool) (got : branch (Boundary.header s) t s.1 = some x) :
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
  (attempt (TwoEdgePaths.image f)).orElse fun _ => Signed.Transposed.tryCNF rankCap localCap f

theorem tryCNF_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryCNF rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f))
    (fun _ => Signed.Transposed.tryCNF_exact) hit

theorem direct_includes_synthesis {s : State} {b : Bool} (old : Synthesis.direct s = some b) :
    direct s = some b :=
  decide_on_includes_synthesis old

private theorem resolved_eq {P : Prop} {a b : Bool} (first : a = true ↔ P) (second : b = true ↔ P) :
    a = b := Bool.eq_iff_iff.mpr (first.trans second.symm)

theorem solve_state_includes_synthesis {s : State} {b : Bool} (old : Synthesis.solveState s = some b) :
    solveState s = some b := by
  cases now : direct s with
  | none =>
    have left : Synthesis.direct s = none := by
      cases prior : Synthesis.direct s with
      | none => rfl
      | some a =>
        have contrad := direct_includes_synthesis prior
        rw [now] at contrad
        contradiction
    simpa only [solveState,Synthesis.solveState,now,left,Option.orElse_none] using old
  | some a =>
    have same := resolved_eq (direct_exact now) (Synthesis.solveState_exact old)
    simpa only [solveState,now,Option.orElse_some] using congrArg some same

private theorem at_cut_includes_synthesis {p : ProjectedCut.Cache} {g : Names} {b : Bool}
    (old : Synthesis.atCut p g = some b) : atCut p g = some b :=
  solve_state_includes_synthesis old

theorem pick_includes_synthesis {s : State} {b : Bool} (width : ∀ c ∈ s.2,c.length ≤ 2)
    (old : Synthesis.pick s = some b) : pick s = some b := by
  cases now : pick s with
  | none =>
    obtain ⟨cut,used,hit⟩ := List.exists_of_findSome?_eq_some old
    have dead := List.findSome?_eq_none_iff.mp
      (show (Marginal.layout s).findSome? (atCut (ProjectedCut.prepare s)) = none from now)
    have sent := at_cut_includes_synthesis hit
    rw [dead cut used] at sent
    contradiction
  | some a =>
    exact congrArg some (resolved_eq (pick_exact width now) (Synthesis.pick_exact width old))

theorem solve_residual_includes_synthesis {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (old : Synthesis.solveResidual rankCap localCap s = some b) :
    solveResidual rankCap localCap s = some b := by
  cases now : pick s with
  | none =>
    have left : Synthesis.pick s = none := by
      cases prior : Synthesis.pick s with
      | none => rfl
      | some a =>
        have contrad := pick_includes_synthesis width prior
        rw [now] at contrad
        contradiction
    simpa only [solveResidual,Synthesis.solveResidual,now,left,Option.orElse_none] using old
  | some a =>
    have same := resolved_eq (pick_exact width now) (Synthesis.solveResidual_exact width old)
    simpa only [solveResidual,now,Option.orElse_some] using congrArg some same

private theorem merge_includes {l r l' r' : Option Bool} {b : Bool}
    (left : ∀ a, l = some a → l' = some a) (right : ∀ a, r = some a → r' = some a)
    (old : Orientation.merge (l,r) = some b) : Orientation.merge (l',r') = some b := by
  cases b
  · have shape : l = some false ∧ r = some false := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp [Orientation.merge] at old ⊢
    rw [left false shape.1,right false shape.2]
    rfl
  · have shape : l = some true ∨ r = some true := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp [Orientation.merge] at old ⊢
    rcases shape with known | known
    · rw [left true known]
      rfl
    · rw [right true known]
      rcases l' with _ | (_|_) <;> rfl

private theorem attempt_includes_synthesis {s : State} {b : Bool}
    (old : Synthesis.attempt s = some b) : attempt s = some b := by
  by_cases shape : Orientation.recognized s = true
  · have take (phase a : Bool) (prior : Synthesis.branch (Boundary.header s) phase s.1 = some a) :
        branch (Boundary.header s) phase s.1 = some a :=
      pick_includes_synthesis (Orientation.formula_width _ _) prior
    have prior : Orientation.merge (Synthesis.branch (Boundary.header s) false s.1,
        Synthesis.branch (Boundary.header s) true s.1) = some b := by
      simpa only [Synthesis.attempt,shape,ite_true] using old
    simpa only [attempt,shape,ite_true] using merge_includes (take false) (take true) prior
  · simp only [Synthesis.attempt,ite_eq_right shape] at old
    contradiction

theorem try_cnf_includes_synthesis {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (old : Synthesis.tryCNF rankCap localCap f = some b) : tryCNF rankCap localCap f = some b := by
  cases now : attempt (TwoEdgePaths.image f) with
  | none =>
    have left : Synthesis.attempt (TwoEdgePaths.image f) = none := by
      cases prior : Synthesis.attempt (TwoEdgePaths.image f) with
      | none => rfl
      | some a =>
        have contrad := attempt_includes_synthesis prior
        rw [now] at contrad
        contradiction
    simpa only [tryCNF,Synthesis.tryCNF,now,left,Option.orElse_none] using old
  | some a =>
    have same := resolved_eq ((attempt_exact now).trans (TwoEdgePaths.image_exact f)) (Synthesis.tryCNF_exact old)
    simpa only [tryCNF,now,Option.orElse_some] using congrArg some same

attribute [local irreducible] ComputableInPolyTime
private abbrev B := encBool
private abbrev K := encList encNat
private abbrev U := encUnary
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev Out := encOption B
private abbrev GuardOracle := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.encOracle
private abbrev Data := encPair S (encPair GuardOracle G)

private abbrev R := BatchBinary.encRow

attribute [local irreducible] decideDenied in
theorem direct_poly : ComputableInPolyTime direct S Out :=
  decide_denied_poly.comp (id'.prod (const (encOut := R) []))

attribute [local irreducible] direct Signed.Transposed.solveState in
theorem solveState_poly : ComputableInPolyTime solveState S Out :=
  BinaryTorsoPath.Mixed.orElse_poly direct_poly Signed.Transposed.solveState_poly

attribute [local irreducible] BinaryCutLinks.compile solveState in
theorem offer_poly : ComputableInPolyTime (fun p : State × Names => offer p.1 p.2) (encPair S K) Out :=
  solveState_poly.comp BinaryCutLinks.compile_poly

attribute [local irreducible] offer ProjectedCut.catalog LocalRebase.strengthen in
theorem atCut_poly :
    ComputableInPolyTime (fun p : ProjectedCut.Cache × Names => atCut p.1 p.2) (encPair Data K) Out := by
  let g := snd Data K
  let repl := LocalRebase.strengthen_poly.comp (ProjectedCut.catalog_poly.prod g)
  exact offer_poly.comp (repl.prod g)

attribute [local irreducible] Marginal.layout atCut in
theorem pick_poly : ComputableInPolyTime pick S Out := by
  let parts := Marginal.layout_poly.comp (fst S (encPair GuardOracle G))
  exact ((findSome_poly parts atCut_poly).comp ProjectedCut.prepare_poly).of_enc_eq fun _ => rfl

attribute [local irreducible] pick Signed.Transposed.solveResidual in
theorem solveResidual_poly (rankCap localCap : Nat) : ComputableInPolyTime (solveResidual rankCap localCap) S Out :=
  BinaryTorsoPath.Mixed.orElse_poly pick_poly (Signed.Transposed.solveResidual_poly rankCap localCap)

attribute [local irreducible] pick Orientation.reduced in
private theorem branch_poly :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch p.1.1 p.1.2 p.2)
      (encPair (encPair U B) G) Out :=
  pick_poly.comp Orientation.reduced_poly

attribute [local irreducible] branch Orientation.recognized Orientation.merge in
private theorem attempt_poly : ComputableInPolyTime attempt S Out := by
  have merge : ComputableInPolyTime Orientation.merge (encPair Out Out) Out := ComputableInPolyTime.of_finite _
  have header : ComputableInPolyTime Boundary.header S U :=
    unary_div' (unary_sub' ((length_list BatchBinary.encRow).comp (snd G F)) (const 2)) (const 3)
  let orient (t : Bool) := branch_poly.comp (((fst U G).prod (const (encOut := B) t)).prod (snd U G))
  exact Orientation.recognized_poly.ite ((merge.comp ((orient false).prod (orient true))).comp
    (header.prod (fst G F))) (const none)

attribute [local irreducible] attempt Signed.Transposed.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryCNF rankCap localCap) F Out :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp TwoEdgePaths.image_poly)
    (Signed.Transposed.tryCNF_poly rankCap localCap)

#print axioms direct_includes_synthesis
#print axioms try_cnf_includes_synthesis
#print axioms direct_exact
#print axioms direct_poly
#print axioms offer_exact
#print axioms offer_poly
#print axioms solveResidual_exact
#print axioms solveResidual_poly
#print axioms tryCNF_exact
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance
