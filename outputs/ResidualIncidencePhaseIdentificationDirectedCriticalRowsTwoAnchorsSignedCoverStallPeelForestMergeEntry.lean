import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestMerge

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest
  (Edge Labels Potential edgeBit Linked Realizes Forest greedyTree keepEdge forestCheck
   greedyTree_spans forest_nodup forestCheck_exact add_free_edge linked_labels_agree)
open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names outsideRows)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow)

set_option maxRecDepth 18500
set_option maxHeartbeats 1900000
attribute [local irreducible] Coherent step frame imprint SignedCover.solve narrow

def ends (e : Edge) : List Nat := [e.1,e.2]
def endpointNames (es : List Edge) : List Nat := es.flatMap ends

theorem endpointNames_covers (es : List Edge) : Covers (endpointNames es) es := by
  intro e he
  exact ⟨List.mem_flatMap.mpr ⟨e,he,by simp [ends]⟩,
    List.mem_flatMap.mpr ⟨e,he,by simp [ends]⟩⟩

theorem compile_domain (names : List Nat) (es : List Edge) (stamp : Labels) :
    Domain (compile names es stamp) names := by
  induction es with
  | nil => exact initial_domain _
  | cons e es ih => exact step_domain ih e (stamp e)

theorem roots_iff_linked {t : Table} {es : List Edge} {stamp : Labels} {e : Edge}
    (first : e.1 ∈ names) (second : e.2 ∈ names)
    (spec : ∀ a, Coherent t names a ↔ Realizes es stamp a) :
    (read t e.1).1 = (read t e.2).1 ↔ Linked es e.1 e.2 := by
  classical
  constructor
  · intro same
    by_contra free
    let a : Potential := fun v => (read t v).2
    have hₐ := coherent_live t names
    have old := (spec a).mp hₐ
    let trial : Labels := fun d => if d = e then !(edgeBit a e) else stamp d
    have off (d : Edge) (used : d ∈ es) : d ≠ e := by
      intro hit
      subst d
      exact free (Relation.EqvGen.rel _ _ (by simpa using used))
    have carried : Realizes es trial a :=
      fun d used => by simpa only [trial,ite_eq_right (off d used)] using old d used
    obtain ⟨b,model⟩ := add_free_edge free carried
    have again : Realizes es stamp b :=
      fun d used => by simpa only [trial,ite_eq_right (off d used)] using model d (List.mem_cons_of_mem _ used)
    have hᵦ := (spec b).mpr again
    have unchanged := (coherent_voltage hᵦ first second same).trans (coherent_voltage hₐ first second same).symm
    have flipped := model e List.mem_cons_self
    simp only [trial,ite_eq_left rfl] at flipped
    have contradiction : edgeBit a e = !(edgeBit a e) := unchanged.symm.trans flipped
    cases h : edgeBit a e <;> rw [h] at contradiction <;> contradiction
  · intro linked
    by_contra sep
    obtain ⟨a,ha,voltageA⟩ := coherent_free sep names false
    obtain ⟨b,hb,voltageB⟩ := coherent_free sep names true
    have old := (spec a).mp ha
    have new := (spec b).mp hb
    have agree := linked_labels_agree (fun d hd => (old d hd).trans (new d hd).symm) linked
    exact Bool.false_ne_true (voltageA.symm.trans (agree.trans voltageB))

theorem compile_exact {names : List Nat} {es : List Edge}
    (available : Covers names es) (nd : es.Nodup) (stamp : Labels) (a : Potential) :
    Coherent (compile names es stamp) names a ↔ Realizes (greedyTree es) stamp a := by
  induction es generalizing a with
  | nil =>
    exact ⟨fun _ => by simp [greedyTree,Realizes],fun _ => initial_coherent _ _⟩
  | cons e es ih =>
    have tail : Covers names es := fun d used => available d (List.mem_cons_of_mem _ used)
    obtain ⟨fresh,ndTail⟩ := List.nodup_cons.mp nd
    have prior := greedyTree_spans ndTail
    have key := compile_domain names es stamp
    obtain ⟨first,second⟩ := available e List.mem_cons_self
    let t := compile names es stamp
    let tree := greedyTree es
    have exactTail (p : Potential) : Coherent t names p ↔ Realizes tree stamp p := ih tail ndTail p
    have linked := roots_iff_linked first second exactTail
    have ndNew : (e :: tree).Nodup :=
      List.nodup_cons.mpr ⟨fun used => fresh (prior.subset.subset used),forest_nodup prior.forest⟩
    change Coherent (step t e (stamp e)) names a ↔ Realizes (keepEdge tree e) stamp a
    by_cases same : (read t e.1).1 = (read t e.2).1
    · have reject : forestCheck (e :: tree) ≠ true :=
        fun yes => ((forestCheck_exact ndNew).mp yes).1 (linked.mp same)
      have still : step t e (stamp e) = t := by simp only [step,ite_eq_left same]
      rw [still,keepEdge,ite_eq_right reject]
      exact exactTail a
    · have keep : forestCheck (e :: tree) = true :=
        (forestCheck_exact ndNew).mpr ⟨fun h => same (linked.mpr h),prior.forest⟩
      rw [keepEdge,ite_eq_left keep,step_exact key first second same]
      constructor
      · rintro ⟨h,j⟩ d hd
        rcases List.mem_cons.mp hd with sameEdge | older
        · simpa only [sameEdge] using j
        · exact (exactTail a).mp h d older
      · intro h
        exact ⟨(exactTail a).mpr (fun d hd => h d (List.mem_cons_of_mem _ hd)),h e List.mem_cons_self⟩

def table (rows : List Entry) : Table :=
  let support := edges rows
  compile (endpointNames support) support (labels rows)

theorem table_exact (rows : List Entry) (a : Potential) :
    Coherent (table rows) (endpointNames (edges rows)) a ↔ (frame rows).eval a = true :=
  (compile_exact (endpointNames_covers _) (List.nodup_dedup _) (labels rows) a).trans (frame_exact rows a).symm

def fits (t : Table) (p : Pair) : Bool :=
  let u := read t (edge p).1
  let v := read t (edge p).2
  if u.1 = v.1 then (u.2 ^^ v.2) == parity p else true

theorem fits_exact {t : Table} {p : Pair} (first : (edge p).1 ∈ names) (second : (edge p).2 ∈ names) :
    fits t p = true ↔ ∃ a, Coherent t names a ∧ (Peel.pairRows p.1 p.2).eval a = true := by
  rw [show (∃ a, Coherent t names a ∧ (Peel.pairRows p.1 p.2).eval a = true) ↔
      ∃ a, Coherent t names a ∧ edgeBit a (edge p) = parity p by simp only [pair_exact]]
  by_cases same : (read t (edge p).1).1 = (read t (edge p).2).1
  · simp only [fits,ite_eq_left same,beq_iff_eq]
    constructor
    · intro h
      refine ⟨_,coherent_live t names,?_⟩
      exact (coherent_voltage (coherent_live t names) first second same).trans h
    · rintro ⟨a,live,h⟩
      exact (coherent_voltage live first second same).symm.trans h
  · obtain ⟨a,live,h⟩ := coherent_free same names (parity p)
    simp only [fits,ite_eq_right same]
    exact ⟨fun _ => ⟨a,live,h⟩,fun _ => trivial⟩

def accepts (t : Table) (p : Option Pair) : Bool := p.elim false (fits t)

def flags (rows : List Entry) (t : Table) : Rows :=
  (rows.filter fun r => !accepts t r.2).map Prod.fst

def fastBad (f : Rows) : Rows :=
  let rows := imprint f
  flags rows (table rows)

theorem accept_agrees {rows : List Entry} {r : Entry} (used : r ∈ rows) :
    accepts (table rows) r.2 =
      passes (_root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build (frame rows)) r.2 := by
  cases h : r.2 with
  | none => simp only [accepts,passes,Option.elim_none]
  | some p =>
    have inSupport : edge p ∈ edges rows := support_mem.mpr ⟨r,used,p,h,rfl⟩
    obtain ⟨first,second⟩ := endpointNames_covers _ _ inSupport
    rw [accepts,Option.elim_some,Bool.eq_iff_iff,passes_exact,fits_exact first second]
    simp only [table_exact]

theorem fastBad_exact (f : Rows) : fastBad f = bad f := by
  dsimp only [fastBad,bad,flags,marked]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro r hr
  rw [accept_agrees hr]

def areas (f : Rows) : List Names :=
  let flagged := fastBad f
  f.distinctVars.flatMap (qualified f flagged)

def prepare (f : Rows) : Rows := outsideRows f (areas f).flatten

theorem prepare_exact (f : Rows) : prepare f = SharedForest.prepare f := by
  simp only [prepare,areas,fastBad_exact,SharedForest.prepare,SharedForest.areas]

def solve (f : Rows) : Option Bool :=
  if narrow f then (SignedCover.solve (prepare f)).orElse (fun _ => SignedCover.solve f)
  else SignedCover.solve f

theorem solve_agrees (f : Rows) : solve f = SharedForest.solve f := by
  simp only [solve,prepare_exact,SharedForest.solve]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT :=
  SharedForest.solve_exact (by simpa only [solve_agrees] using hit)

#print axioms roots_iff_linked
#print axioms compile_exact
#print axioms table_exact
#print axioms fits_exact
#print axioms fastBad_exact
#print axioms prepare_exact
#print axioms solve_agrees
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge
