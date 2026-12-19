import ResidualCyclicWindowAffineDirectedSourceEnvelopeSolver
import ResidualContextGroundConditionedBinaryNative

/-! Test forbidden source readings under their own pins before compiling any mask. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open PortSymmetry (Scope Bits scope words words_complete)

namespace Conditional
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned
  (Env zeroLabel core core_model setup summary query query_binary refuted setup_poly query_poly)
end Conditional

namespace BinarySide
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation (binaryFrame)
end BinarySide

open SharedAffineDenialReplay (survives condition)

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000

def sourceState (s : State) (l : Literal Nat) : State := (s.1,SourceEnvelope.envelope s l)

def readings (r : Clause Nat) : CNF Nat :=
  if r.isEmpty then [[]] else words.map (denyWord (scope r))

def threats (s : State) (l : Literal Nat) : CNF Nat :=
  ((PortSymmetry.Repair.retained s.2 l).flatMap readings).dedup

def setup (s : State) (l : Literal Nat) : Conditional.Env := Conditional.setup (sourceState s l)

def rejects (p : Conditional.Env) (c : Clause Nat) : Bool :=
  (GuardImplicationTable.build (Conditional.query p c)).1

theorem rejects_agrees (s : State) (c : Clause Nat) :
    rejects (Conditional.setup s) c = true ↔ Conditional.refuted (Conditional.setup s) c = true := by
  have width := Conditional.query_binary s c
  refine (GuardImplicationTable.conflict_exact width).trans ?_
  rw [Conditional.refuted,Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right width))).symm

def learned (s : State) (l : Literal Nat) : CNF Nat :=
  let table := setup s l
  (threats s l).filter (rejects table)

def augmented (s : State) (l : Literal Nat) : CNF Nat :=
  SourceEnvelope.envelope s l ++ learned s l

theorem readings_bound (r : Clause Nat) : (readings r).length ≤ 4 := by
  unfold readings
  split
  · decide
  · simp [words]

theorem threats_bound (s : State) (l : Literal Nat) : (threats s l).length ≤ 4 * s.2.length := by
  have length (rs : CNF Nat) : (rs.flatMap readings).length ≤ 4 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have size := readings_bound r
      omega
  exact (List.dedup_sublist _).length_le.trans
    ((length _).trans (Nat.mul_le_mul_left 4 (List.length_filter_le ..)))

theorem threatened {s : State} {l : Literal Nat} {r : Clause Nat} (used : r ∈ s.2) (retained : l ∉ r) :
    ∀ c ∈ readings r,c ∈ threats s l := by
  intro c hc
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr
    ⟨r,PortSymmetry.Repair.retained_mem.mpr ⟨used,retained⟩,hc⟩)

private theorem readings_width {r c : Clause Nat} (used : c ∈ readings r) : c.length ≤ 2 := by
  unfold readings at used
  split at used
  · have empty : c = [] := by simpa using used
    rw [empty]
    exact Nat.zero_le _
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
    exact le_rfl

private theorem scope_names {r : Clause Nat} (nonempty : r.isEmpty = false) :
    (∃ b : Bool,((scope r).1,b) ∈ r) ∧ (∃ b : Bool,((scope r).2,b) ∈ r) := by
  rcases r with _ | ⟨⟨u,a⟩,_ | ⟨⟨v,b⟩,tail⟩⟩
  · simp at nonempty
  · exact ⟨⟨a,by simp [scope]⟩,⟨a,by simp [scope]⟩⟩
  · exact ⟨⟨a,by simp [scope]⟩,⟨b,by simp [scope]⟩⟩

private theorem readings_names {r c : Clause Nat} (used : c ∈ readings r) :
    ∀ t ∈ c,∃ b : Bool,(t.1,b) ∈ r := by
  unfold readings at used
  split at used
  · have empty : c = [] := by simpa using used
    simp [empty]
  · rename_i live
    have nonempty : r.isEmpty = false := Bool.eq_false_iff.mpr live
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
    intro t ht
    simp only [denyWord,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (scope_names nonempty).1
    · exact (scope_names nonempty).2

private theorem source_names {s : State} {c : Clause Nat} (used : c ∈ s.2) :
    SharedAffineDenialReplay.Covers (Conditional.core s) c := by
  intro t ht
  have name := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,used,t.2,ht⟩)
  exact XORSAT.mem_labels.mpr ⟨Conditional.zeroLabel t.1,
    List.mem_append_right _ (List.mem_map_of_mem name),by simp [Conditional.zeroLabel]⟩

theorem threats_width {s : State} {l : Literal Nat} {c : Clause Nat} (used : c ∈ threats s l) :
    c.length ≤ 2 := by
  obtain ⟨_,_,hc⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  exact readings_width hc

theorem threats_covered_by {s q : State} {l : Literal Nat} {c : Clause Nat}
    (wider : s.2 ⊆ q.2) (used : c ∈ threats s l) :
    SharedAffineDenialReplay.Covers (Conditional.core q) c := by
  obtain ⟨r,atTarget,hc⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  have inFrame : r ∈ q.2 := wider (PortSymmetry.Repair.retained_mem.mp atTarget).1
  intro t ht
  obtain ⟨b,hb⟩ := readings_names hc t ht
  exact source_names inFrame (t.1,b) hb

private theorem threats_covered {s : State} {l : Literal Nat} {c : Clause Nat} (used : c ∈ threats s l) :
    SharedAffineDenialReplay.Covers (Conditional.core (sourceState s l)) c :=
  threats_covered_by (fun {_} hr => List.mem_append_left _ (List.mem_cons_of_mem _ hr)) used

private theorem catalog_covered (s : State) {c : Clause Nat} (used : c ∈ (Conditional.setup s).2.2) :
    SharedAffineDenialReplay.Covers (Conditional.core s) c := by
  intro t ht
  have name := ((BinaryCoreSummary.catalog_spec _ _).mp used).2 t ht
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp name)
  exact source_names (List.mem_filter.mp hr).1 (t.1,b) hb

theorem refuted_covered (s : State) {r : Clause Nat} (cover : SharedAffineDenialReplay.Covers (Conditional.core s) r)
    (hit : Conditional.refuted (Conditional.setup s) r = true) {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (BinarySide.binaryFrame s).eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro denial
  have shared := Conditional.core_model s board frame
  have compatible : (Conditional.query (Conditional.setup s) r).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    rcases List.mem_append.mp hc with old | new
    · exact (CNF.eval_eq_true_iff ..).mp frame _ old
    · obtain ⟨listed,off⟩ := List.mem_filter.mp new
      apply Bool.eq_true_of_not_eq_false
      intro counterexample
      have live := (SharedAffineDenialReplay.survives_exact (Conditional.core s) cover
        (catalog_covered s listed)).mpr ⟨a,shared,denial,counterexample⟩
      change (!(survives (SharedAffineDenialReplay.build (Conditional.core s))
        (condition (SharedAffineDenialReplay.build (Conditional.core s)) r) c)) = true at off
      simp [live] at off
  have live := (TwoSAT.solve_eq_true_iff _).mpr ⟨Conditional.query_binary s r,⟨a,compatible⟩⟩
  simp [Conditional.refuted,live] at hit

theorem augmented_width {s : State} (thin : ∀ r ∈ s.2,r.length ≤ 2) (l : Literal Nat) :
    ∀ c ∈ augmented s l,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with first | extra
  · exact SourceEnvelope.envelope_width thin l c first
  · obtain ⟨r,_,on⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (List.mem_filter.mp extra).1)
    exact readings_width on

theorem augmented_contains {s : State} {l : Literal Nat} {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (source s.2 l).eval a = true) : (augmented s l).eval a = true := by
  have inside := SourceEnvelope.envelope_contains board frame
  have sourceFrame : (BinarySide.binaryFrame (sourceState s l)).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp inside _ (List.mem_filter.mp hr).1
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact (CNF.eval_eq_true_iff ..).mp inside _ old
  · obtain ⟨inBank,hit⟩ := List.mem_filter.mp new
    exact refuted_covered (sourceState s l) (threats_covered inBank) ((rejects_agrees _ _).mp hit) board sourceFrame

theorem augmented_original {s : State} {l : Literal Nat} {a : Nat → Bool}
    (inside : (augmented s l).eval a = true) : (SourceEnvelope.envelope s l).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp inside r (List.mem_append_left _ hr)

theorem certified_removed {s : State} {l : Literal Nat} {c : Clause Nat} (inBank : c ∈ threats s l)
    (hit : rejects (setup s l) c = true) {a : Nat → Bool} (inside : (augmented s l).eval a = true) :
    c.eval a = true :=
  (CNF.eval_eq_true_iff ..).mp inside c (List.mem_append_right _ (List.mem_filter.mpr ⟨inBank,hit⟩))

def Complete (s : State) (l : Literal Nat) : Prop :=
  ∀ c ∈ threats s l, (¬ ∃ a, s.1.Holds a ∧ (source s.2 l).eval a = true ∧ c.eval a = false) →
    rejects (setup s l) c = true

theorem threatened_lift {s : State} {l : Literal Nat} (all : Complete s l)
    {c : Clause Nat} (inBank : c ∈ threats s l) {a : Nat → Bool}
    (inside : (augmented s l).eval a = true) (bad : c.eval a = false) :
    ∃ b, s.1.Holds b ∧ (source s.2 l).eval b = true ∧ c.eval b = false := by
  by_contra none
  exact Bool.false_ne_true (bad.symm.trans (certified_removed inBank (all c inBank none) inside))

#print axioms threats_bound
#print axioms refuted_covered
#print axioms augmented_contains
#print axioms threatened_lift

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure
