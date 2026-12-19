import ResidualBorrowedCoverHorn

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

def choiceDenials (ns : List Nat) : Rows :=
  ns.flatMap fun x => ((ns.filter (· != x)).map fun y => [(x,false),(y,false)])

def exclusiveGroup (ns : List Nat) : Rows :=
  (ns.map fun x => (x,true)) :: choiceDenials ns

theorem exclusive_group_satisfiable {ns : List Nat} {v : Nat} (member : v ∈ ns) :
    (exclusiveGroup ns).Satisfiable := by
  let a : Nat → Bool := fun w => w == v
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with same | repeated
  · rw [same]
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),List.mem_map_of_mem member,by simp [a]⟩
  · obtain ⟨x,_,part⟩ := List.mem_flatMap.mp repeated
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp part
    have ne : y ≠ x := by simpa using (List.mem_filter.mp hy).2
    by_cases eq : x = v
    · have away : y ≠ v := eq ▸ ne
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(y,false),by simp,by simp [a,away]⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(x,false),by simp,by simp [a,eq]⟩

private theorem checked_pair {ns : List Nat} {a b : Nat} (ha : a ∈ ns) (hb : b ∈ ns) (ne : b ≠ a) :
    [(a,false),(b,false)] ∈ Orientation.checks (exclusiveGroup ns) := by
  have raw : [(a,false),(b,false)] ∈ exclusiveGroup ns :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,ha,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,bne_iff_ne.mpr ne⟩)⟩)
  refine List.mem_flatMap.mpr ⟨_,raw,?_⟩
  rw [Orientation.rowChecks_cons]
  exact List.mem_append_left _ (by simp)

theorem exclusive_group_no_horn_renaming (a b c : Nat) (tail : List Nat)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬ Orientation.Renamable (exclusiveGroup (a :: b :: c :: tail)) := by
  rintro ⟨mask,oriented⟩
  let ns := a :: b :: c :: tail
  have holds := (CNF.eval_eq_true_iff ..).mp ((Orientation.checks_exact ..).mpr oriented)
  have use (x y : Literal Nat) (h : [x,y] ∈ Orientation.checks (exclusiveGroup ns)) :
      x.eval mask = true ∨ y.eval mask = true := by
    simpa [Clause.eval_cons,Clause.eval_nil] using holds [x,y] h
  have top (r : Clause') (h : r ∈ Orientation.rowChecks (ns.map fun x => (x,true))) :
      r ∈ Orientation.checks (exclusiveGroup ns) := List.mem_flatMap.mpr ⟨_,List.mem_cons_self,h⟩
  have pab : [(a,true),(b,true)] ∈ Orientation.checks (exclusiveGroup ns) := by
    apply top
    simp only [ns,List.map_cons]
    rw [Orientation.rowChecks_cons]
    exact List.mem_append_left _ (by simp)
  have pac : [(a,true),(c,true)] ∈ Orientation.checks (exclusiveGroup ns) := by
    apply top
    simp only [ns,List.map_cons]
    rw [Orientation.rowChecks_cons]
    exact List.mem_append_left _ (by simp)
  have pbc : [(b,true),(c,true)] ∈ Orientation.checks (exclusiveGroup ns) := by
    apply top
    simp only [ns,List.map_cons]
    rw [Orientation.rowChecks_cons]
    apply List.mem_append_right
    rw [Orientation.rowChecks_cons]
    exact List.mem_append_left _ (by simp)
  have nab := checked_pair (ns := ns) (by simp [ns] : a ∈ ns) (by simp [ns] : b ∈ ns) ab.symm
  have nac := checked_pair (ns := ns) (by simp [ns] : a ∈ ns) (by simp [ns] : c ∈ ns) ac.symm
  have nbc := checked_pair (ns := ns) (by simp [ns] : b ∈ ns) (by simp [ns] : c ∈ ns) bc.symm
  have p₁ := use _ _ pab
  have p₂ := use _ _ pac
  have p₃ := use _ _ pbc
  have n₁ := use _ _ nab
  have n₂ := use _ _ nac
  have n₃ := use _ _ nbc
  cases ha : mask a <;> cases hb : mask b <;> cases hc : mask c <;>
    simp [Literal.eval,ha,hb,hc] at p₁ p₂ p₃ n₁ n₂ n₃

#print axioms exclusive_group_satisfiable
#print axioms exclusive_group_no_horn_renaming

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented
