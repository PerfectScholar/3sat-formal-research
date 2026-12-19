import ResidualAffineDenialOrbitLinearUnitSimulation
import ResidualSemanticSupportFloodClosureNative
import ResidualAffineClauseLearningNative
import ResidualLinearPacketCycleBatchNative
import ResidualLinearThreePinBinaryControls

/-! Select unit propagation for the recognized linear clause family.
Every other input uses the existing compiled affine refutation test. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open DistinctSupports (support)
open AffineClauseLearning (pin)
open CanonicalResidual.AffinePrivateDenialPair

set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

abbrev Cut := CNF Nat × Clause Nat

private def exactThree (r : Clause Nat) : Bool :=
  decide (r.length = 3) && decide (r.map Prod.fst).Nodup

private def common (r s : Clause Nat) : List Nat :=
  (r.map Prod.fst).dedup.filter (fun v => (s.map Prod.fst).contains v)

private def separate (p : Clause Nat × Clause Nat) : Bool :=
  (p.1 == p.2) || decide ((common p.1 p.2).length ≤ 1)

def linearTest (f : CNF Nat) : Bool :=
  f.all exactThree && f.all (fun r => f.all fun s => separate (r,s))

private theorem exactThree_iff (r : Clause Nat) :
    exactThree r = true ↔ r.length = 3 ∧ (support r).card = 3 := by
  simp only [exactThree,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨width,nd⟩
    exact ⟨width,by rw [support,List.toFinset_card_of_nodup nd,List.length_map,width]⟩
  · rintro ⟨width,count⟩
    exact ⟨width,Twin.BinaryConsequences.nodup_of_full_card (count.trans (by simp [width]))⟩

private theorem common_card (r s : Clause Nat) : (common r s).length = (support r ∩ support s).card := by
  have nd : (common r s).Nodup := (List.nodup_dedup _).filter _
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext v
  simp [common,support]

theorem linearTest_exact (f : CNF Nat) : linearTest f = true ↔ HornPair.LinearThree f := by
  simp only [linearTest,Bool.and_eq_true,List.all_eq_true,exactThree_iff,separate,common_card,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,HornPair.LinearThree]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro all r hr s hs ne
    exact (all r hr s hs).resolve_left ne
  · intro all r hr s hs
    by_cases eq : r = s
    · exact Or.inl eq
    · exact Or.inr (all r hr s hs eq)

def unitCut (q : Cut) : Bool := Probe.scan 0 (q.1.restrictList q.2)

def useUnit (q : Cut) : Bool := linearTest q.1 && decide (q.2.map Prod.fst).Nodup

def recognizedRefutes (q : Cut) : Bool :=
  if useUnit q then unitCut q else PairClosure.refutes (rawPinnedInput q.1 q.2)

theorem recognizedRefutes_exact (q : Cut) :
    recognizedRefutes q = PairClosure.refutes (rawPinnedInput q.1 q.2) := by
  unfold recognizedRefutes
  split
  · rename_i accepted
    obtain ⟨shape,distinct⟩ := Bool.and_eq_true_iff.mp accepted
    exact (raw_affine_equals_unit ((linearTest_exact _).mp shape) (of_decide_eq_true distinct)).symm
  · rfl

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev G := encSystem
private abbrev D := encList G
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encPair C R

private theorem names_poly : ComputableInPolyTime (fun (r : Clause Nat) => r.map Prod.fst) R Ns :=
  map (fst N B)

private theorem distinct_poly : ComputableInPolyTime (fun (r : Clause Nat) => decide (r.map Prod.fst).Nodup) R B :=
  CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch.nodup_poly N |>.comp names_poly

private theorem exactThree_poly : ComputableInPolyTime exactThree R B :=
  bool_and' (decide_eq' (length_list L) (const (encOut := encUnary) 3)) distinct_poly

private theorem common_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => common p.1 p.2)
    (encPair R R) Ns := by
  let X := encPair R R
  let right := names_poly.comp (snd R R)
  let left := CanonicalResidual.AutarkyProfile.dedup_poly N |>.comp (names_poly.comp (fst R R))
  exact filterWithInput left (contains (right.comp (fst X N)) (snd X N))

private theorem separate_poly : ComputableInPolyTime separate (encPair R R) B :=
  bool_or' (beq (fst R R) (snd R R)) (unary_le' ((length_list N).comp common_poly) (const 1))

theorem linearTest_poly : ComputableInPolyTime linearTest C B := by
  let X := encPair C R
  have inner : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.all fun r => separate (p.2,r)) X B :=
    allWithInput (fst C R) (separate_poly.comp ((fst X R).snd'.prod (snd X R)))
  exact bool_and' (allWithInput id' (exactThree_poly.comp (snd C R))) (allWithInput id' inner)

theorem unitCut_poly : ComputableInPolyTime unitCut Q B :=
  (Probe.scan_poly 0).comp CanonicalResidual.SemanticSupport.FloodClosure.restrictList_poly

theorem rawPinnedInput_poly : ComputableInPolyTime
    (fun (q : Cut) => rawPinnedInput q.1 q.2)
    Q (encPair (encPair (encPair G G) encBits) (encList (encPair G (encList encBits)))) := by
  let raw := BranchHullExit.encode_poly.comp ((fst C R).prod (const (encOut := D) []))
  let pins := (map AffineClauseLearning.pin_poly).comp (snd C R)
  let frame := (pins.prod (const (encOut := G) [])).prod (const (encOut := encBits) [])
  exact frame.prod (OrderedOverlap.compileBanks_poly.comp raw)

attribute [local irreducible] unitCut PairClosure.refutes rawPinnedInput in
theorem recognizedRefutes_poly : ComputableInPolyTime recognizedRefutes Q B :=
  (bool_and' (linearTest_poly.comp (fst C R)) (distinct_poly.comp (snd C R))).ite
    unitCut_poly (PairClosure.refutes_poly.comp rawPinnedInput_poly)

open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame in
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.ThreePin in
theorem signed_binary_core_still_open :
    let f := lift (Controls.edges false)
    recognizedRefutes (f,pins) = false ∧ check (f,pins) = false := by
  have unit : unitCut (lift (Controls.edges false),pins) = false := by decide +kernel
  have recognized := (linearTest_exact _).mpr (lift_linear (Controls.paired_proper false))
  have distinct : (pins.map Prod.fst).Nodup := by decide +kernel
  exact ⟨by simpa [recognizedRefutes,useUnit,recognized,distinct] using unit,Controls.third_pin_changes_answer false⟩

#print axioms linearTest_exact
#print axioms recognizedRefutes_exact
#print axioms recognizedRefutes_poly
#print axioms signed_binary_core_still_open

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison
