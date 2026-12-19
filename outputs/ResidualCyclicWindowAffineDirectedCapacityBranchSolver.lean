import ResidualCyclicWindowAffineDirectedCapacityBranchCompile

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def chooseMask (s : State) : Option (Literal Nat) :=
  s.2.flatten.dedup.find? fun l => mask s l == some true

def finish (s : State) : Option Bool :=
  (chooseMask s).elim none fun l => Collective.solveState (ShortRepair.fix s l)

theorem finish_exact {s : State} {b : Bool} (hit : finish s = some b) :
    b = true ↔ Satisfiable s := by
  cases found : chooseMask s with
  | none => simp [finish,found] at hit
  | some l =>
    have chosen : (mask s l == some true) = true := List.find?_some
      (p := fun k => mask s k == some true) found
    have answer : Collective.solveState (ShortRepair.fix s l) = some b := by
      simpa only [finish,found,Option.elim_some] using hit
    exact (Collective.solveState_exact answer).trans (SourceEnvelope.fix_joint (mask_certifies (beq_iff_eq.mp chosen)))

def direct (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then decideDenied s [] else none

theorem direct_exact {s : State} {b : Bool} (hit : direct s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases thin : s.2.all AffineBinaryAbsorption.binary = true
  · have width : ∀ c ∈ s.2,c.length ≤ 2 := fun c used =>
      of_decide_eq_true (List.all_eq_true.mp thin c used)
    have known : decideDenied s [] = some b := by simpa only [direct,thin,ite_true] using hit
    simpa only [Clause.eval_nil, and_true, Satisfiable] using decide_denied_exact width known
  · simp [direct,thin] at hit

def solveState (s : State) : Option Bool :=
  (direct s).orElse fun _ => (Collective.solveState s).orElse fun _ => finish s

theorem solveState_exact {s : State} {b : Bool} (hit : solveState s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => direct_exact)
    (fun _ => BinaryTorsoPath.Mixed.orElse_sound (fun _ => Collective.solveState_exact)
      (fun _ => finish_exact)) hit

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
  (pick s).orElse fun _ => Collective.solveResidual rankCap localCap s

theorem solveResidual_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : solveResidual rankCap localCap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => pick_exact width)
    (fun _ => Collective.solveResidual_exact width) got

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
  (attempt (TwoEdgePaths.image f)).orElse fun _ => Collective.tryCNF rankCap localCap f

theorem tryCNF_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryCNF rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f))
    (fun _ => Collective.tryCNF_exact) hit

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

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

attribute [local irreducible] mask in
private theorem chooseMask_poly : ComputableInPolyTime chooseMask S (encOption L) := by
  let bank := ((AutarkyProfile.dedup_poly L).comp (flatten L)).comp (snd G F)
  exact findWithInput (test := fun (s : State) l => mask s l == some true)
    bank (beq mask_poly (const (encOut := Out) (some true)))

private theorem fix_poly : ComputableInPolyTime (fun p : State × Literal Nat => ShortRepair.fix p.1 p.2)
    (encPair S L) S := by
  let a := fst S L
  let l := snd S L
  let pin := encAffineEquation_mk_polyTime encNat (cons' l.fst' (const [])) l.snd'
  let body := TwoTerminal.restrict_poly.comp (a.snd'.prod l)
  exact (cons' pin a.fst').prod body

attribute [local irreducible] chooseMask ShortRepair.fix Collective.solveState in
theorem finish_poly : ComputableInPolyTime finish S Out :=
  optionElimWithInput (body := fun s l => Collective.solveState (ShortRepair.fix s l))
    chooseMask_poly (const none) (Collective.solveState_poly.comp fix_poly)

attribute [local irreducible] decideDenied in
theorem direct_poly : ComputableInPolyTime direct S Out :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    (decide_denied_poly.comp (id'.prod (const (encOut := R) []))) (const none)

attribute [local irreducible] direct finish Collective.solveState in
theorem solveState_poly : ComputableInPolyTime solveState S Out :=
  BinaryTorsoPath.Mixed.orElse_poly direct_poly
    (BinaryTorsoPath.Mixed.orElse_poly Collective.solveState_poly finish_poly)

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

attribute [local irreducible] pick Collective.solveResidual in
theorem solveResidual_poly (rankCap localCap : Nat) : ComputableInPolyTime (solveResidual rankCap localCap) S Out :=
  BinaryTorsoPath.Mixed.orElse_poly pick_poly (Collective.solveResidual_poly rankCap localCap)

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

attribute [local irreducible] attempt Collective.tryCNF TwoEdgePaths.image in
theorem tryCNF_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryCNF rankCap localCap) F Out :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp TwoEdgePaths.image_poly)
    (Collective.tryCNF_poly rankCap localCap)

#print axioms direct_exact
#print axioms direct_poly
#print axioms finish_exact
#print axioms finish_poly
#print axioms offer_exact
#print axioms offer_poly
#print axioms solveResidual_exact
#print axioms solveResidual_poly
#print axioms tryCNF_exact
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch
