import ResidualNAEQuadraticFixedBarrier
import ResidualNAEQuadraticAlternatingNative
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Fixed

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
  (paired paired_eval)
open Iteration (Feasible)

set_option maxHeartbeats 2100000
set_option maxRecDepth 10000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption E
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem root_poly : ComputableInPolyTime root N N :=
  binary_add' (binary_mul.comp ((const 8).prod id')) (const 6)

private theorem fan_poly : ComputableInPolyTime fan N Ws := by
  let x := fst N N
  let j := snd N N
  let u := binary_add' (binary_mul.comp ((const 8).prod x)) j
  have twigCode : ComputableInPolyTime (fun p : Nat × Nat => twig p.1 p.2) (encPair N N) W :=
    (u.prod (root_poly.comp x)).prod (const (-1))
  exact mapWithInput (f := twig) (const slots) twigCode

private theorem reserves_poly : ComputableInPolyTime reserves I Ws :=
  mapWithInput (f := fun k p => (p,k)) (const reserveKeys) ((snd I encKey).prod (fst I encKey))

private theorem live_poly : ComputableInPolyTime liveNames Ws encCentres := by
  let r := snd Ws W
  have emit := flatMapWithInput (f := fun (_ : List Coupling) r => [r.1.1,r.1.2])
    (id' (encIn := Ws)) (cons' r.fst'.fst' (cons' r.fst'.snd' (const [])))
  let K := encPair Ws N
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
    emit (beq (fst K N).snd' (snd K N))

theorem pad_poly : ComputableInPolyTime pad E E := by
  let es := snd I Ws
  let target := fst I Ws
  let names := live_poly.comp es
  let count := intBin_natCast_unary.comp ((length_list N).comp names)
  have weight := intBin_natAbs.comp (snd encKey I)
  have edgeSum := binary_sum.comp ((map weight).comp es)
  let k := intBin_natCast.comp (binary_add' (binary_add' (const 1) (intBin_natAbs.comp target)) edgeSum)
  let shifted := intBin_sub' (intBin_sub' target (intBin_mul' (const 5) count)) (intBin_mul' (const 2) k)
  let ends := fst encKey I
  have relabel : ComputableInPolyTime rename W W :=
    ((root_poly.comp ends.fst').prod (root_poly.comp ends.snd')).prod (snd encKey I)
  have leafCode := flatMapWithInput (f := fun (_ : Centres) x => fan x)
    id' (fan_poly.comp (snd encCentres N))
  have wires := listAppend' ((map relabel).comp es) (leafCode.comp names)
  have records := listAppend' wires (reserves_poly.comp k)
  have init : ComputableInPolyTime Budget.normalize E E :=
    Budget.transport_poly.comp ((const []).prod id')
  exact (shifted.prod records).comp init

theorem run_poly : ComputableInPolyTime run E (encOption B) := by
  have finish := optionElimWithInput (body := fun (_ : Option Energy) e => Iteration.terminal e)
    id' (const (some false)) (Iteration.terminal_poly.comp (snd O E))
  have exactFinish : ComputableInPolyTime Alternating.finish O (encOption B) :=
    finish.of_enc_eq (fun e => by cases e <;> rfl)
  exact exactFinish.comp Alternating.close_poly

theorem paired_compile (f : CNF Nat) (shape : f.IsExactThreeDistinct) :
    ∃ e, compile (paired f) = some e := by
  have invol (r : Clause Nat) : (r.map flipLiteral).map flipLiteral = r := by
    induction r with
    | nil => rfl
    | cons l r ih =>
      obtain ⟨v,b⟩ := l
      cases b <;> simp only [List.map_cons,ih] <;> rfl
  have accepts : acceptsRaw (paired f) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply Bool.and_eq_true_iff.mpr
    rcases List.mem_append.mp hr with inside | flipped
    · exact ⟨beq_iff_eq.mpr (shape r inside).1,
        List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_map_of_mem inside))⟩
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp flipped
      refine ⟨beq_iff_eq.mpr (by rw [List.length_map]; exact (shape s hs).1),
        List.contains_iff_mem.mpr (List.mem_append_left _ ?_)⟩
      change (s.map flipLiteral).map flipLiteral ∈ f
      rwa [invol]
  exact ⟨(-((paired f).length : Int),coalesce (occurrences (paired f))),
    by simp only [compile,accepts,ite_true]⟩

private def rejected : Energy := (-1,[])

private theorem rejected_infeasible : ¬ Feasible rejected := by
  rintro ⟨a,h⟩
  norm_num [rejected,energyCost] at h

def image (f : CNF Nat) : Energy :=
  pad (if EUThreeSAT.syntaxCheck f then (compile (paired f)).getD rejected else rejected)

theorem image_exact (f : CNF Nat) : Feasible (image f) ↔ f ∈ NAEEUThreeSAT := by
  unfold image
  rw [pad_exact]
  by_cases check : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp check
    obtain ⟨e,compiled⟩ := paired_compile f shape
    simp only [check,ite_true,compiled,Option.getD_some,NAEEUThreeSAT,Set.mem_ofPred_eq,shape,true_and]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,by rw [← paired_eval]; exact (compile_exact a compiled).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a compiled).2.mpr (by rwa [paired_eval])⟩⟩
  · have no : ¬ f.IsExactThreeDistinct := fun shape => check ((EUThreeSAT.syntaxCheck_iff f).mpr shape)
    simp [check,NAEEUThreeSAT,no,rejected_infeasible]

theorem image_undecided (f : CNF Nat) : run (image f) = none := pad_undecided _

theorem paired_poly : ComputableInPolyTime paired C C := by
  have flipCode : ComputableInPolyTime flipLiteral L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact listAppend' id' (map (map flipCode))

theorem image_poly : ComputableInPolyTime image C E := by
  have compiled := compile_poly.comp paired_poly
  have pending := optionGetDWithInput compiled (const rejected)
  have guarded := EUThreeSAT.computableInPolyTime_syntaxCheck.ite pending (const rejected)
  exact pad_poly.comp guarded

def UnresolvedFeasible : Set Energy := {e | run e = none ∧ Feasible e}

theorem unresolved_npHard : NPHard E UnresolvedFeasible := by
  have reduction : PolyTimeReducible C E NAEEUThreeSAT UnresolvedFeasible := by
    refine ⟨image,image_poly,fun f => ?_⟩
    simpa only [UnresolvedFeasible,Set.mem_ofPred_eq,image_undecided,true_and] using (image_exact f).symm
  exact NAEEUThreeSAT_npHard.trans reduction

theorem arbitrary_three_fixed :
    ∃ lower : CNF Nat → Energy, ComputableInPolyTime lower C E ∧
      ∀ f, run (lower f) = none ∧ (Feasible (lower f) ↔ f ∈ ThreeSAT) := by
  obtain ⟨source,code,correct⟩ := NAEEUThreeSAT_npHard C ThreeSAT ThreeSAT_npComplete.1
  exact ⟨image ∘ source,image_poly.comp code,fun f =>
    ⟨image_undecided _,(image_exact _).trans (correct f).symm⟩⟩

theorem P_eq_NP_of_fixed_solver (solve : Energy → Bool) (native : ComputableInPolyTime solve E B)
    (correct : ∀ e, run e = none → (solve e = true ↔ Feasible e))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ image,native.comp image_poly,fun f =>
    ((correct _ (image_undecided f)).trans (image_exact f)).symm⟩

#print axioms pad_poly
#print axioms run_poly
#print axioms image_exact
#print axioms image_undecided
#print axioms image_poly
#print axioms unresolved_npHard
#print axioms arbitrary_three_fixed
#print axioms P_eq_NP_of_fixed_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.Fixed
