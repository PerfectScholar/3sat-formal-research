import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForest
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelFixedCertificate

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open BinaryTorsoPath.Articulation (regions region_excludes region_closed)
open TwoTerminal (Names outsideRows mem_local)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow)

set_option maxRecDepth 19500
set_option maxHeartbeats 3200000
attribute [local irreducible] frame imprint Peel.code Peel.check regions bad SignedCover.solve narrow

def splice (inside : Names) (local_ outer : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ inside then local_ v else outer v

theorem splice_agrees {f : Rows} {root : Nat} {inside : Names} (region : inside ∈ regions (f,root))
    {a b : Nat → Bool} (atPort : b root = a root)
    {r : Clause'} (hr : r ∈ TwoTerminal.localRows f inside) {l : Literal Nat} (hl : l ∈ r) :
    splice inside b a l.1 = b l.1 := by
  by_cases eq : l.1 = root
  · rw [eq,splice,ite_eq_right (region_excludes region),atPort]
  · simp only [splice,region_closed region hr hl eq,ite_true]

theorem splice_frame {f : Rows} {root : Nat} {inside : Names} (region : inside ∈ regions (f,root))
    {a b : Nat → Bool} (atPort : b root = a root) (old : (frame (imprint f)).eval a = true)
    (localModel : (Peel.code (TwoTerminal.localRows f inside)).eval b = true) :
    (frame (imprint f)).eval (splice inside b a) = true := by
  apply (frame_exact ..).mpr
  intro e used
  obtain ⟨p,hit⟩ := findPair_exists ((basis (imprint f)).subset.subset used)
  obtain ⟨r,hr,code⟩ := findPair_from_source hit
  have key := (findPair_spec hit).2
  obtain ⟨one,two⟩ := endpoint_members code
  simp only [labels,hit,Option.map_some,Option.getD_some]
  rw [← key]
  by_cases touches : r ∈ TwoTerminal.localRows f inside
  · have good : (Peel.pairRows p.1 p.2).eval b = true := by
      rw [← endpoint_code code]
      exact Peel.Fixed.code_rows.mp localModel r touches
    have same : edgeBit (splice inside b a) (edge p) = edgeBit b (edge p) := by
      change (splice inside b a p.1.1 ^^ splice inside b a p.2.1) = (b p.1.1 ^^ b p.2.1)
      rw [splice_agrees region atPort touches one,splice_agrees region atPort touches two]
    exact same.trans ((pair_exact p b).mp good)
  · have off (l : Literal Nat) (hl : l ∈ r) : l.1 ∉ inside := fun h =>
      touches (mem_local.mpr ⟨hr,l,hl,h⟩)
    have same : edgeBit (splice inside b a) (edge p) = edgeBit a (edge p) := by
      simp only [edgeBit,edge,splice,off p.1 one,off p.2 two,ite_false]
    have oldLabel := (frame_exact _ a).mp old e used
    rw [labels,hit,Option.map_some,Option.getD_some] at oldLabel
    exact same.trans (by simpa only [key] using oldLabel)

theorem check_agrees {f : Rows} {root : Nat} {inside : Names}
    (region : inside ∈ regions (f,root)) :
    Peel.check (TwoTerminal.localRows f inside) = (TwoTerminal.localRows (bad f) inside).isEmpty := by
  classical
  apply Bool.eq_iff_iff.mpr
  let q := TwoTerminal.localRows f inside
  let badQ := TwoTerminal.localRows (bad f) inside
  have marks : badQ = [] ↔ ∀ r ∈ q, passes (_root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame (imprint f))) (endpoints r) = true := by
    rw [List.eq_nil_iff_forall_not_mem]
    constructor
    · intro clear r hr
      obtain ⟨raw,k,hk,insideK⟩ := mem_local.mp hr
      by_cases hp : passes (_root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame (imprint f))) (endpoints r) = true
      · exact hp
      · have flag : r ∈ bad f := mark_exact.mpr ⟨raw,Bool.eq_false_of_not_eq_true hp⟩
        exact (clear r (mem_local.mpr ⟨flag,k,hk,insideK⟩)).elim
    · intro ready r hr
      obtain ⟨badR,k,hk,insideK⟩ := mem_local.mp hr
      obtain ⟨raw,declines⟩ := mark_exact.mp badR
      exact Bool.false_ne_true (declines.symm.trans (ready r (mem_local.mpr ⟨raw,k,hk,insideK⟩)))
  change (Peel.check q = true) ↔ badQ.isEmpty = true
  rw [List.isEmpty_iff,marks]
  constructor
  · intro okay r hr
    obtain ⟨a,aModel⟩ := frame_live (imprint f)
    obtain ⟨b,bModel⟩ := (Peel.check_exact q).mp okay
    let phase (v : Nat) : Bool := if b root = a root then b v else !b v
    have phaseModel : (Peel.code q).eval phase = true := by
      by_cases same : b root = a root
      · simpa only [phase,same,ite_true] using bModel
      · simpa only [phase,same,ite_false] using Peel.Fixed.code_flip bModel
    have port : phase root = a root := by
      cases h : b root <;> cases k : a root <;> simp [phase,h,k]
    let c := splice inside phase a
    have cModel : (frame (imprint f)).eval c = true := splice_frame region port aModel phaseModel
    have rModel := Peel.Fixed.code_rows.mp phaseModel r hr
    cases h : endpoints r with
    | none =>
      rw [no_endpoint_code h] at rModel
      simp [CNF.eval_cons] at rModel
    | some p =>
      apply passes_exact.mpr
      refine ⟨c,cModel,(pair_exact ..).mpr ?_⟩
      have good := (pair_exact p phase).mp ((endpoint_code h) ▸ rModel)
      obtain ⟨one,two⟩ := endpoint_members h
      have same : edgeBit c (edge p) = edgeBit phase (edge p) :=
        congrArg₂ (fun l r : Bool => l ^^ r) (splice_agrees region port hr one)
          (splice_agrees region port hr two)
      exact same.trans good
  · intro all
    obtain ⟨a,treeOn⟩ := frame_live (imprint f)
    refine (Peel.check_exact q).mpr ⟨a,Peel.Fixed.code_rows.mpr ?_⟩
    intro r hr
    exact passes_all (mem_local.mp hr).1 (all r hr) treeOn

def qualified (f flagged : Rows) (root : Nat) : List Names :=
  (regions (f,root)).filter fun inside => (TwoTerminal.localRows flagged inside).isEmpty

def areas (f : Rows) : List Names :=
  let flagged := bad f
  f.distinctVars.flatMap (qualified f flagged)

def prepare (f : Rows) : Rows := outsideRows f (areas f).flatten

theorem qualified_exact (f : Rows) (root : Nat) :
    qualified f (bad f) root = Peel.qualified (f,root) := by
  unfold qualified Peel.qualified
  apply List.filter_congr
  intro s used
  exact (check_agrees used).symm

theorem areas_exact (f : Rows) : areas f = Peel.areas f := by
  unfold areas Peel.areas
  apply List.flatMap_congr
  intro v _
  exact qualified_exact f v

theorem prepare_exact (f : Rows) : prepare f = Peel.prepare f := by
  simp only [prepare,Peel.prepare,areas_exact]

def solve (f : Rows) : Option Bool :=
  if narrow f then (SignedCover.solve (prepare f)).orElse (fun _ => SignedCover.solve f)
  else SignedCover.solve f

theorem solve_agrees (f : Rows) : solve f = Peel.solve f := by
  simp only [solve,Peel.solve,prepare_exact]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT :=
  Peel.solve_exact (by simpa only [solve_agrees] using hit)

#print axioms splice_frame
#print axioms check_agrees
#print axioms areas_exact
#print axioms prepare_exact
#print axioms solve_agrees
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest
