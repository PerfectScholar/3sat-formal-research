import ResidualComponentCutAffineQuotientSchedule
import ResidualSemanticSupportFloodClosureNative

/-! Charge candidate construction, the shared query pass, and every subsequent reduction. -/
namespace CanonicalResidual.ComponentCutAffineQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity
open SemanticSupport
open ParityReach (Edge encEdge encEdges)
open ComponentCutLocalClosure (Stage StateBound)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

set_option maxHeartbeats 850000

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Es := encEdges
private abbrev E := encEdge
private abbrev R := BatchBinary.encRow
private abbrev S := encPair B C
private abbrev A := encPair B Es
private abbrev Bs := encList B
private abbrev Y := encPair B Bs

private theorem signs_poly : ComputableInPolyTime
    (fun p : Nat × Nat => signs p.1 p.2) (encPair N N) Es := by
  let base := fst N N
  let target := snd N N
  let no := base.prod (target.prod (const (encOut := B) false))
  let yes := base.prod (target.prod (const (encOut := B) true))
  exact cons' no (cons' yes (const (encOut := Es) []))

theorem candidates_poly : ComputableInPolyTime candidates C Es := by
  let P := encPair Ns N
  let src := (fst P N).snd'
  let dst := snd P N
  have bounded := filterWithInput
    (test := fun p : List Nat × Nat => fun v => decide (p.2 ≤ v))
    (fst Ns N) (binary_le' src dst)
  have make := flatMapWithInput (f := fun p : List Nat × Nat => signs p.2) bounded
    (signs_poly.comp (src.prod dst))
  have pool := flatMapWithInput
    (f := fun ns : List Nat => fun u => (ns.filter fun v => decide (u ≤ v)).flatMap (signs u))
    (id' (encIn := Ns)) make
  exact pool.comp (CNF.computableInPolyTime_distinctVars N)

theorem diagonal_poly : ComputableInPolyTime diagonal E B :=
  beq (fst N BatchBinary.encLit) (snd N BatchBinary.encLit).fst'

theorem equation_poly : ComputableInPolyTime equation E (encAffineEquation N) := by
  let x := fst N BatchBinary.encLit
  let y := (snd N BatchBinary.encLit).fst'
  let z := (snd N BatchBinary.encLit).snd'
  let empty := const (encIn := E) (encOut := Ns) []
  have arity := diagonal_poly.ite (cons' x empty) (cons' x (cons' y empty))
  have record : ComputableInPolyTime
      (fun p : List Nat × Bool => (⟨p.1,p.2⟩ : AffineEquation Nat)) (encPair Ns B) (encAffineEquation N) := by
    fun_prop
  apply (record.comp (arity.prod z)).of_enc_eq
  intro e
  by_cases same : e.1 = e.2.1 <;> simp [equation,diagonal,same]

private theorem selected_poly : ComputableInPolyTime selected (encPair Es Bs) Es := by
  exact (map (fst E B)).comp ((filter (snd E B)).comp (zip E B))

theorem report_poly : ComputableInPolyTime report C A := by
  let P := encPair C Es
  let jobs := snd C Es
  let request := AffineSharedElimination.request_poly.comp
    ((fst C Es).prod ((map equation_poly).comp jobs))
  let packet := encPair Es Y
  let live := (snd Es Y).fst'
  let answers := (snd Es Y).snd'
  have result := live.prod (selected_poly.comp ((fst Es Y).prod answers))
  exact (result.comp ((jobs.prod request).comp (id'.prod candidates_poly))).of_enc_eq (fun _ => rfl)

private theorem pins_poly : ComputableInPolyTime pins Es R :=
  (map (snd N BatchBinary.encLit)).comp (filter diagonal_poly)

private theorem links_poly : ComputableInPolyTime links Es Es :=
  filter (bool_not.comp diagonal_poly)

theorem pinAll_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => pinAll p.1 p.2) (encPair C R) C :=
  (AutarkyProfile.dedup_poly R).comp FloodClosure.restrictList_poly

theorem afterReport_poly : ComputableInPolyTime afterReport (encPair C A) S := by
  let source := fst C A
  let live := (snd C A).fst'
  let hits := (snd C A).snd'
  let withPins := (fst C Es).prod (pins_poly.comp (snd C Es))
  let unit := (const (encOut := B) false).prod (pinAll_poly.comp withPins)
  let merge := (const (encOut := B) false).prod (BinaryQuotient.contract_poly.comp
    ((fst C Es).prod (links_poly.comp (snd C Es))))
  let noPins := (listIsEmpty' BatchBinary.encLit).comp (pins_poly.comp (snd C Es))
  have active := (noPins.ite merge unit).comp (source.prod hits)
  let noHits := (listIsEmpty' E).comp hits
  exact (live.ite (noHits.ite ((const true).prod source) active) (const (true,[[]]))).of_enc_eq (fun p => by
    rcases p with ⟨f,live,tags⟩
    cases live <;> rfl)

theorem affineStep_poly : ComputableInPolyTime affineStep C S :=
  afterReport_poly.comp (id'.prod report_poly)

theorem step_poly : ComputableInPolyTime step S S := by
  have close := ComponentCutSignedQuotient.prepare_poly.comp (snd B C)
  exact (fst B C).ite id' (affineStep_poly.comp close)

theorem prepareState_poly : ComputableInPolyTime prepareState C S := by
  have count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have rounds := unary_add' count (const 1)
  exact (iterate_spec rounds ComponentCutLocalClosure.start_poly step_poly (fun f (_ : Nat) s => StateBound f s)
    ComponentCutLocalClosure.start_bound (fun _ _ _ _ h => step_bound h)
    ComponentCutLocalClosure.stageSize_poly (fun f _ _ _ h => ComponentCutLocalClosure.stageSize_bound f h)).1

theorem prepare_poly : ComputableInPolyTime prepare C C := (snd B C).comp prepareState_poly

def run (k : Nat) (f : CNF Nat) : Option Bool := ComponentCuts.solve k (prepare f)

theorem run_exact (k : Nat) : ComponentCuts.Sound (run k) := by
  intro f b got
  exact (ComponentCuts.solve_exact k got).trans (prepare_sat f)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C (encOption B) :=
  (ComponentCuts.solve_poly k).comp prepare_poly

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, Fixed f → (ask f = true ↔ f.Satisfiable))
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc := by
  let decideThree (f : CNF Nat) := if ComponentCutLocalClosure.widthCheck f then ask (prepare f) else false
  have code : ComputableInPolyTime decideThree C B :=
    ComponentCutLocalClosure.widthCheck_poly.ite (native.comp prepare_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideThree code _ enc
  intro f
  change decideThree f = true ↔ RowBound f 3 ∧ f.Satisfiable
  rw [← ComponentCutLocalClosure.widthCheck_iff]
  by_cases width : ComponentCutLocalClosure.widthCheck f = true
  · simpa [decideThree,width] using
      (correct (prepare f) (prepare_fixed ((ComponentCutLocalClosure.widthCheck_iff f).mp width))).trans (prepare_sat f)
  · simp [decideThree,width]

end CanonicalResidual.ComponentCutAffineQuotient
