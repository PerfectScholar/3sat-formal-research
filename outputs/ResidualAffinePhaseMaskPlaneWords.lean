import ResidualAffinePhaseMaskSeedBinary
import ResidualCNFParityEliminationSupportNative

/-! Surjectivity of an executable parity dictionary is certified by one
affine consistency test per requested unit word. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open TwoTerminal (Names)
open ParityElimination (evalSupport supportXor)

abbrev Axes := List Names

def coord (axes : Axes) (a : Assignment) (i : Nat) : Bool := evalSupport (axes[i]?.getD []) a

theorem coord_idx {axes : Axes} {s : Names} (used : s ∈ axes) (a : Assignment) :
    coord axes a (axes.idxOf s) = evalSupport s a := by
  simp [coord,List.idxOf_lt_length_iff.mpr used]

def unitSystem (axes : Axes) (i : Nat) : Equations :=
  (List.range axes.length).map fun j => ⟨axes[j]?.getD [],j == i⟩

def full (axes : Axes) : Bool :=
  (List.range axes.length).all fun i => XORSAT.solve (unitSystem axes i)

theorem unitSystem_exact (axes : Axes) (a : Assignment) (i : Nat) :
    (unitSystem axes i).Holds a ↔ ∀ j < axes.length, coord axes a j = (j == i) := by
  simp only [unitSystem,AffineSystem.Holds,List.forall_mem_map,List.mem_range,AffineEquation.Holds,
    coord,evalSupport]

private theorem coord_xor (axes : Axes) (a b : Assignment) (i : Nat) :
    coord axes (FlipNormalization.xor a b) i = coord axes a i + coord axes b i := by
  change ((List.map (fun v => a v + b v) (axes[i]?.getD [])).sum : Bool) = _
  exact List.sum_map_add

private theorem bit_flip (b c : Bool) (different : b ≠ c) : b + true = c := by
  cases b <;> cases c
  · exact (different rfl).elim
  · rfl
  · rfl
  · exact (different rfl).elim

def Surjective (axes : Axes) : Prop :=
  ∀ expected : Assignment, ∃ actual : Assignment,
    ∀ i < axes.length, coord axes actual i = expected i

theorem full_exact (axes : Axes) : full axes = true ↔ Surjective axes := by
  constructor
  · intro verified expected
    have realizePrefix (n : Nat) (within : n ≤ axes.length) :
        ∃ a : Assignment, ∀ j < n, coord axes a j = expected j := by
      induction n with
      | zero => exact ⟨fun _ => false,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      | succ n ih =>
        obtain ⟨a,old⟩ := ih ((Nat.le_succ n).trans within)
        by_cases current : coord axes a n = expected n
        · refine ⟨a,fun j hj => ?_⟩
          by_cases early : j < n
          · exact old j early
          · have eq : j = n := by omega
            simpa only [eq] using current
        · have listed : n ∈ List.range axes.length := List.mem_range.mpr within
          have check := List.all_eq_true.mp verified n listed
          obtain ⟨d,hd⟩ := (XORSAT.solve_eq_true_iff _).mp check
          have move := (unitSystem_exact axes d n).mp hd
          refine ⟨FlipNormalization.xor a d,fun j hj => ?_⟩
          rw [coord_xor,move j (by omega)]
          by_cases same : j = n
          · subst j
            simpa only [beq_self_eq_true] using bit_flip _ _ current
          · rw [beq_eq_false_iff_ne.mpr same,old j (by omega)]
            exact add_zero _
    exact realizePrefix axes.length (Nat.le_refl _)
  · intro surj
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨a,moves⟩ := surj (fun j => j == i)
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨a,(unitSystem_exact axes a i).mpr moves⟩

def canonical (ns s : Names) : Names := ns.filter s.contains

theorem canonical_support {ns s : Names} (within : s ⊆ ns) :
    (canonical ns s).toFinset = s.toFinset := by
  ext v
  simpa only [List.mem_toFinset,List.mem_filter,List.contains_iff_mem,canonical] using
    (show v ∈ ns ∧ v ∈ s ↔ v ∈ s from ⟨And.right,fun hv => ⟨within hv,hv⟩⟩)

theorem canonical_eval {ns s : Names} (unique : ns.Nodup) (small : s.Nodup) (inside : s ⊆ ns)
    (a : Assignment) : evalSupport (canonical ns s) a = evalSupport s a := by
  have canonUnique : (canonical ns s).Nodup := unique.filter _
  simp only [evalSupport,← List.sum_toFinset a canonUnique,← List.sum_toFinset a small,canonical_support inside]

theorem canonical_subset (ns s : Names) : canonical ns s ⊆ ns :=
  fun _ h => (List.mem_filter.mp h).1

def add (ns x y : Names) : Names := canonical ns (supportXor x y)

theorem add_eval {ns x y : Names} (unique : ns.Nodup) (left : x.Nodup) (right : y.Nodup)
    (hx : x ⊆ ns) (hy : y ⊆ ns) (a : Assignment) :
    evalSupport (add ns x y) a = evalSupport x a + evalSupport y a := by
  rw [add,canonical_eval unique (ParityElimination.supportXor_nodup left right)
    (ParityElimination.supportXor_subset hx hy),ParityElimination.evalSupport_xor left right]
  rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PlaneWords
