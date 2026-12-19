import ResidualNAEQuadraticCliqueResidual
import ResidualNAEQuadraticCliqueTwoClassesNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Recover Recover.FiveBoundary
open Iteration (evalInteger Feasible evalInteger_exact)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
  (paired)

set_option maxHeartbeats 6700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev E := encEnergy
private abbrev B := encBool
private abbrev O := encOption B
private abbrev W := encCoupling
private abbrev Ws := encList W
abbrev encQuery := encPair U E
private abbrev Q := encQuery
private abbrev R := encPair O Q

attribute [local irreducible] TwoClasses.fast TripleBoundary.run in
theorem initial_poly : ComputableInPolyTime initial Q O :=
  Recover.FourBoundary.or_else_poly (TwoClasses.fast_poly.comp (snd U E)) TripleBoundary.run_poly

attribute [local irreducible] TwoClasses.fast PairBoundary.run in
theorem terminal_poly : ComputableInPolyTime terminal Q O :=
  Recover.FourBoundary.or_else_poly (TwoClasses.fast_poly.comp (snd U E)) PairBoundary.run_poly

theorem reduce_poly : ComputableInPolyTime reduce Q Q := (fst U E).prod Closure.close_poly

attribute [local irreducible] initial reduce terminal in
theorem prepare_poly : ComputableInPolyTime prepare Q R := by
  let pending := (terminal_poly.prod (id' (encIn := Q))).comp reduce_poly
  let done := ((optionSome B).comp (snd Q B)).prod (fst Q B)
  have code := optionElimWithInput (body := fun (q : Query) b => (some b,q)) initial_poly pending done
  exact code.of_enc_eq (fun q => by cases h : initial q <;> simp [prepare,h])

theorem run_poly : ComputableInPolyTime run Q O := (fst O Q).comp prepare_poly

attribute [local irreducible] prepare in
theorem finish_poly {fallback : Query → Bool} (time : ComputableInPolyTime fallback Q B) :
    ComputableInPolyTime (finish fallback) Q B := by
  let evaluate := optionElimWithInput (body := fun (_ : Option Bool × Query) b => b)
    (fst O Q) (time.comp (snd O Q)) (snd R B)
  exact (evaluate.comp prepare_poly).of_enc_eq (fun q => by cases h : (prepare q).1 <;> simp [finish,h])

theorem source_poly : ComputableInPolyTime source encCNF Q := by
  let pairedLength := (length_list _).comp Fixed.paired_poly
  let gather := (pairedLength.comp (fst encCNF E)).prod (snd encCNF E)
  have code := optionMapWithInput (f := fun (f : CNF Nat) e => ((paired f).length,e))
    (compile_poly.comp Fixed.paired_poly) gather
  have rejectInput : ComputableInPolyTime (fun _ : CNF Nat => (1,(-1,[]))) encCNF Q := const _
  exact EUThreeSAT.computableInPolyTime_syntaxCheck.ite (optionGetDWithInput code rejectInput) rejectInput

def closedCheck (q : Query) : Bool :=
  decide (Budget.mass q.2 ≤ 8*q.1) && ((Budget.normalize q.2 == q.2) && (Closure.next q.1 q.2).isNone)

def unresolvedCheck (q : Query) : Bool := closedCheck q && (terminal q).isNone

theorem closed_check_exact (q : Query) : closedCheck q = true ↔ closed q := by
  cases h : Closure.next q.1 q.2 <;> simp [closedCheck,closed,withinBudget,h]

theorem unresolved_check_exact (q : Query) : unresolvedCheck q = true ↔ unresolved q := by
  cases h : terminal q <;> simp [unresolvedCheck,unresolved,h,closed_check_exact]

theorem mass_check_poly (factor : Nat) :
    ComputableInPolyTime (fun q : Query => decide (Budget.mass q.2 ≤ factor*q.1)) Q B := by
  let target := intBin_natAbs.comp (snd U E).fst'
  let absWeight := intBin_natAbs.comp (snd encKey I)
  let edges := (binary_sum.comp (map absWeight)).comp (snd U E).snd'
  let mass := binary_add' target edges
  let cap := binary_mul' (const factor) (unary_to_binary.comp (fst U E))
  exact binary_le.comp (mass.prod cap)

theorem closed_check_poly : ComputableInPolyTime closedCheck Q B :=
  bool_and' (mass_check_poly 8)
    (bool_and' (beq (Recover.normalize_poly.comp (snd U E)) (snd U E))
      ((bool_not.comp Closure.next_poly.optionIsSome).of_enc_eq
        (fun q => by cases h : Closure.next q.1 q.2 <;> simp [h])))

theorem unresolved_check_poly : ComputableInPolyTime unresolvedCheck Q B :=
  bool_and' closed_check_poly ((bool_not.comp terminal_poly.optionIsSome).of_enc_eq
    (fun q => by cases h : terminal q <;> simp [h]))

private theorem energy_eq_on_live {es : List Coupling} {a b : Nat → Bool}
    (agree : ∀ v ∈ liveNames es, a v = b v) : evalInteger es a = evalInteger es b := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [agree _ (Iteration.live_hit.mpr ⟨r,hr,Or.inl rfl⟩),
    agree _ (Iteration.live_hit.mpr ⟨r,hr,Or.inr rfl⟩)]

theorem feasible_mem_NP : {q : Query | Feasible q.2} ∈ NP Q := by
  let names := fun q : Query => liveNames q.2.2
  let good := fun (q : Query) (s : Finset Nat) => evalInteger q.2.2 (fun v => decide (v ∈ s)) ≤ q.2.1
  have namesTime : ComputableInPolyTime names Q Ns := live_poly.comp (snd U E).snd'
  let input := encPair Q Ns
  let e := (fst Q Ns).snd'
  have cost := Iteration.evalInteger_poly.comp (e.snd'.prod (snd Q Ns))
  have test : ComputableInPolyTime (fun p : Query × List Nat => decide (evalInteger p.1.2.2 p.2.contains ≤ p.1.2.1))
      input B := intBin_le' cost e.fst'
  have language := mem_NP_of_subsetWitness (P := good) namesTime test (fun q values _ _ => by
    have eq : (fun v : Nat => decide (v ∈ values.toFinset)) = values.contains := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp
    change decide (evalInteger q.2.2 values.contains ≤ q.2.1) = true ↔
      (evalInteger q.2.2 (fun v => decide (v ∈ values.toFinset))) ≤ q.2.1
    rw [eq,decide_eq_true_eq])
  have recognized : {q | ∃ s : Finset Nat, (∀ v ∈ s, v ∈ names q) ∧ good q s} = {q : Query | Feasible q.2} := by
    ext q
    constructor
    · rintro ⟨s,_,h⟩
      refine ⟨fun v => decide (v ∈ s),?_⟩
      rw [← evalInteger_exact]
      exact_mod_cast h
    · rintro ⟨a,h⟩
      let s := (names q).toFinset.filter (fun v => a v = true)
      have support : ∀ v ∈ s, v ∈ names q := fun v hv => List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
      have agree : ∀ v ∈ names q, decide (v ∈ s) = a v := by
        intro v seen
        apply Bool.eq_iff_iff.mpr
        simp [s,seen]
      refine ⟨s,support,?_⟩
      have val := energy_eq_on_live agree
      change evalInteger q.2.2 (fun v => decide (v ∈ s)) ≤ q.2.1
      rw [val]
      rw [← evalInteger_exact] at h
      exact_mod_cast h
  exact recognized ▸ language

#print axioms prepare_poly
#print axioms finish_poly
#print axioms source_poly
#print axioms closed_check_poly
#print axioms unresolved_check_poly
#print axioms feasible_mem_NP

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual
