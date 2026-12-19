import ResidualGuardedParityDelayedSyndromeConditionalFano
import ResidualGuardedParityDelayedSyndromeLearningCycle

/-! Three equal-color denials on the Fano line force an inconsistent parity triangle. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoPaired

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fanoTriples fano)

private def HasLine (u v w : Nat) : Prop :=
  ∃ vs ∈ fanoTriples, vs.Perm [u,v,w]

private instance (u v w : Nat) : Decidable (HasLine u v w) :=
  decidable_of_iff (fanoTriples.any (fun vs => decide (vs.Perm [u,v,w])) = true) (by
    simp only [List.any_eq_true, decide_eq_true_eq, HasLine])

private structure Layout (u v w x y z t : Nat) : Prop where
  anchor : HasLine u v w
  ux : HasLine u x z
  vx : HasLine v x t
  uy : HasLine u y t
  vy : HasLine v y z
  rear : HasLine w z t
  finish : HasLine w x y

private theorem tail_swap {w z t : Nat} (h : HasLine w z t) : HasLine w t z := by
  obtain ⟨vs,hv,perm⟩ := h
  exact ⟨vs,hv,perm.trans (List.Perm.cons w (List.Perm.swap t z []))⟩

private theorem layout12 : Layout 1 2 3 4 7 5 6 := by
  constructor <;> decide +kernel

private theorem layout13 : Layout 1 3 2 4 6 5 7 := by
  constructor <;> decide +kernel

private theorem layout23 : Layout 2 3 1 4 5 6 7 := by
  constructor <;> decide +kernel

private abbrev P := encode fano

private theorem line_factor {u v w : Nat} (line : HasLine u v w) (b : Bool) :
    ∃ g ∈ P.2, ∀ a : Assignment, P.1.Holds a → Local g a →
      a (master u) = b ∨ a (master v) = b ∨ a (master w) = b := by
  obtain ⟨vs,hv,perm⟩ := line
  let c : Clause Nat := vs.map (·,b)
  have chosen : c ∈ fano := List.mem_flatMap.mpr ⟨vs,hv,by cases b <;> simp [c]⟩
  obtain ⟨g,hg,seen⟩ := clause_source fano chosen
  refine ⟨g,hg,fun a guard model => ?_⟩
  obtain ⟨l,hl,correct⟩ := (Clause.eval_eq_true_iff ..).mp (seen a guard model)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have whereVar := perm.mem_iff.mp hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at whereVar
  rcases whereVar with rfl | rfl | rfl
  · exact Or.inl correct
  · exact Or.inr (Or.inl correct)
  · exact Or.inr (Or.inr correct)

private theorem line_label {u v w q : Nat} (line : HasLine u v w) (listed : q ∈ [u,v,w]) :
    master q ∈ XORSAT.labels P.1 := by
  obtain ⟨vs,hv,perm⟩ := line
  let c : Clause Nat := vs.map (·,true)
  have chosen : c ∈ fano := List.mem_flatMap.mpr ⟨vs,hv,by simp [c]⟩
  exact master_in_guard chosen (l := (q,true)) (List.mem_map_of_mem (perm.mem_iff.mpr listed))

private theorem unary_candidate (H : Equations) {q : Nat} (hq : master q ∈ XORSAT.labels P.1)
    (containsBase : P.1 ⊆ H) (b : Bool) : pin (master q,b) ∈ Learning.pool H P.2 := by
  obtain ⟨r,hr,used⟩ := XORSAT.mem_labels.mp hq
  have available : master q ∈ XORSAT.labels (Learning.vocabulary H P.2) :=
    XORSAT.mem_labels.mpr ⟨r,List.mem_append_left _ (containsBase hr),used⟩
  apply List.mem_flatMap.mpr
  refine ⟨[master q],List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem available)),?_⟩
  cases b <;> simp [pin,AffineWidthTwo.alternatives]

private theorem three_in {g h j : Factor} (hg : g ∈ P.2) (hh : h ∈ P.2) (hj : j ∈ P.2) :
    [g,h,j] ⊆ P.2 := by
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact hg
  · exact hh
  · exact hj

private theorem different (b : Bool) : b ≠ !b := by cases b <;> decide

private theorem learn_pin (H : Equations) (containsBase : P.1 ⊆ H) {q : Nat} (b : Bool)
    (seen : master q ∈ XORSAT.labels P.1) (g h j : Factor) (sub : [g,h,j] ⊆ P.2)
    (entails : ∀ a : Assignment, (Learning.guard 3 H P.2).Holds a →
      Local g a → Local h a → Local j a → a (master q) = b) :
    pin (master q,b) ∈ Learning.close 3 H P.2 := by
  apply Learning.learned 3 H P.2 (unary_candidate H seen containsBase b)
  apply (Learning.learns_exact ..).mpr
  refine ⟨[g,h,j],rfl,sub,fun a board model => (AffineClauseVolume.pin_holds ..).mpr ?_⟩
  exact entails a board (model g List.mem_cons_self) (model h (by simp)) (model j (by simp))

private theorem equal_phase_denied {u v w x y z t : Nat} (layout : Layout u v w x y z t) (b : Bool) :
    Paired.denies 3 P.1 P.2 (pin (master u,b)) (pin (master v,b)) = true := by
  let H : Equations := pin (master u,b)::pin (master v,b)::P.1
  let L := Learning.guard 3 H P.2
  have containsBase : P.1 ⊆ H := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have shared (a : Assignment) (ha : L.Holds a) : P.1.Holds a :=
    fun r hr => ha r (List.mem_append_left _ (containsBase hr))
  have first (a : Assignment) (ha : L.Holds a) : a (master u) = b :=
    (AffineClauseVolume.pin_holds ..).mp (ha _ (List.mem_append_left _ List.mem_cons_self))
  have second (a : Assignment) (ha : L.Holds a) : a (master v) = b :=
    (AffineClauseVolume.pin_holds ..).mp (ha _ (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨g,hg,onLine⟩ := line_factor layout.anchor (!b)
  have wRow : pin (master w,!b) ∈ Learning.close 3 H P.2 := by
    apply learn_pin H containsBase (!b) (line_label layout.anchor (by simp)) g g g (three_in hg hg hg)
    intro a h model _ _
    have bit := onLine a (shared a h) model
    exact (bit.resolve_left (fun wrong => different b ((first a h).symm.trans wrong))).resolve_left
      (fun wrong => different b ((second a h).symm.trans wrong))
  have third (a : Assignment) (ha : L.Holds a) : a (master w) = !b :=
    (AffineClauseVolume.pin_holds ..).mp (ha _ (List.mem_append_right _ wRow))
  have force {q r s : Nat} (l : HasLine u q r) (m : HasLine v q s) (n : HasLine w r s) :
      pin (master q,!b) ∈ Learning.close 3 H P.2 := by
    obtain ⟨i,hi,underU⟩ := line_factor l (!b)
    obtain ⟨j,hj,underV⟩ := line_factor m (!b)
    obtain ⟨k,hk,underW⟩ := line_factor n b
    apply learn_pin H containsBase (!b) (line_label l (by simp)) i j k (three_in hi hj hk)
    intro a h modelI modelJ modelK
    by_contra no
    have rTrue := ((underU a (shared a h) modelI).resolve_left
      (fun wrong => different b ((first a h).symm.trans wrong))).resolve_left no
    have sTrue := ((underV a (shared a h) modelJ).resolve_left
      (fun wrong => different b ((second a h).symm.trans wrong))).resolve_left no
    rcases underW a (shared a h) modelK with bad | bad | bad
    · exact different b (bad.symm.trans (third a h))
    · exact different b (bad.symm.trans rTrue)
    · exact different b (bad.symm.trans sTrue)
  have xRow := force layout.ux layout.vx layout.rear
  have yRow := force layout.uy layout.vy (tail_swap layout.rear)
  obtain ⟨j,hj,last⟩ := line_factor layout.finish b
  have opposite : pin (master x,b) ∈ Learning.close 3 H P.2 := by
    apply learn_pin H containsBase b (line_label layout.finish (by simp)) j j j (three_in hj hj hj)
    intro a h model _ _
    have yBit := (AffineClauseVolume.pin_holds ..).mp (h _ (List.mem_append_right _ yRow))
    exact ((last a (shared a h) model).resolve_left (fun bad => different b (bad.symm.trans (third a h)))).resolve_right
      (fun bad => different b (bad.symm.trans yBit))
  apply (Paired.denies_exact ..).mpr
  rintro ⟨a,model⟩
  have xBit := (AffineClauseVolume.pin_holds ..).mp (model _ (List.mem_append_right _ xRow))
  have xOther := (AffineClauseVolume.pin_holds ..).mp (model _ (List.mem_append_right _ opposite))
  exact different b (xOther.symm.trans xBit)

private theorem opposite_pair {u v w x y z t : Nat} (layout : Layout u v w x y z t) :
    Paired.equation ((master u,master v),true) ∈ Paired.guard 3 P.1 P.2 := by
  apply Paired.row_learned (Paired.in_candidates true (line_label layout.anchor (by simp))
    (line_label layout.anchor (by simp)))
  exact Bool.and_eq_true_iff.mpr ⟨equal_phase_denied layout false,equal_phase_denied layout true⟩

private theorem no_triangle (x y z : Bool) : ¬ (x+y=true ∧ x+z=true ∧ y+z=true) := by
  cases x <;> cases y <;> cases z <;> decide

theorem fano_pair_rejects : Paired.probe 3 P.1 P.2 = some false := by
  apply Paired.probe_rejects
  rintro ⟨a,board⟩
  exact no_triangle (a (master 1)) (a (master 2)) (a (master 3))
    ⟨(Paired.equation_exact ..).mp (board _ (opposite_pair layout12)),
      (Paired.equation_exact ..).mp (board _ (opposite_pair layout13)),
      (Paired.equation_exact ..).mp (board _ (opposite_pair layout23))⟩

private theorem entry (f : CNF Nat) (admissible : AffinePropagationBarrier.admissible f = true)
    (old : unaryProbe (prepared f) = none)
    (found : Paired.probe 3 (encode f).1 (encode f).2 = some false) :
    inputProbe (prepared f) = some false ∧ decideThree f = false := by
  have result : inputProbe (prepared f) = some false := by
    unfold inputProbe
    rw [old]
    simpa only [prepared,Barrier.prepare,ite_eq_left admissible] using found
  exact ⟨result,decideThree_of_inputProbe f result⟩

theorem fano_decided_at_input :
    unaryProbe (prepared fano) = none ∧ inputProbe (prepared fano) = some false ∧ decideThree fano = false :=
  ⟨FanoConditional.fano_unary_probe_none,
    entry fano (by decide) FanoConditional.fano_unary_probe_none fano_pair_rejects⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoPaired

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoPaired.fano_decided_at_input
