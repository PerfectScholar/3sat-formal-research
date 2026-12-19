import ResidualLinearPacketSyndromeFanoMenus
import ResidualHornPairAllDepthFixtures

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open PairBatch.SignSplit.Graph (Hit MenuModel menuModel_exact)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem line_not_monochromatic {r : Line} (hr : r ∈ lines) {p : Potential}
    (model : MenuModel (menus false) p) : p r.1 ≠ p r.2.1 ∨ p r.1 ≠ p r.2.2 := by
  obtain ⟨i,inLine⟩ := List.mem_iff_getElem?.mp hr
  have indexed : (r,i) ∈ lines.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr inLine
  have both (m : Menu) (used : m ∈ lineMenus false r i) : m ∈ menus false :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨(r,i),indexed,used⟩)
  have first : edgeBit p (r.1,r.2.1) = true ∨ edgeBit p (leaf i,r.2.2) = true :=
    model _ (both _ List.mem_cons_self)
  have second : edgeBit p (r.1,leaf i) = false ∨ edgeBit p (r.2.1,r.2.2) = true :=
    model _ (both _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  by_contra! mono
  have noFirst : edgeBit p (r.1,r.2.1) ≠ true := by simp [edgeBit,mono.1]
  have noSecond : edgeBit p (r.2.1,r.2.2) ≠ true := by simp [edgeBit,← mono.1,← mono.2]
  have right := first.resolve_left noFirst
  have left := second.resolve_right noSecond
  have equal : edgeBit p (r.1,leaf i) = edgeBit p (leaf i,r.2.2) := by
    simp [edgeBit,← mono.2,Bool.xor_comm]
  exact Bool.noConfusion (left.symm.trans (equal.trans right))

private def lineSet (r : Line) : Finset Nat := {r.1,r.2.1,r.2.2}

private theorem mixed_of_different {e : Finset Nat} {a b : Nat} (ha : a ∈ e) (hb : b ∈ e)
    {p : Potential} (different : p a ≠ p b) : NAE.Mixed e p := by
  cases xa : p a <;> cases xb : p b
  · exact (different (xa.trans xb.symm)).elim
  · exact ⟨b,hb,a,ha,xb,xa⟩
  · exact ⟨a,ha,b,hb,xa,xb⟩
  · exact (different (xa.trans xb.symm)).elim

theorem unsatisfiable_menus : ¬ ∃ p, MenuModel (menus false) p := by
  rintro ⟨p,model⟩
  apply NAE.fano_not_colored
  refine ⟨p,?_⟩
  intro e used
  have board : NAE.fanoEdges = (lines.map lineSet).toFinset := by decide +kernel
  rw [board,List.mem_toFinset] at used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  rcases line_not_monochromatic hr model with ab | ac
  · exact mixed_of_different (by simp [lineSet]) (by simp [lineSet]) ab
  · exact mixed_of_different (by simp [lineSet]) (by simp [lineSet]) ac

def coloring (v : Nat) : Bool := decide (4 ≤ v ∧ v ≤ 7)

theorem satisfiable_menus : MenuModel (menus true) coloring := by
  unfold MenuModel Hit
  decide +kernel

attribute [local irreducible] Closure.closed RePair.HasSum in
theorem opposite_answers :
    ¬ RePair.HasSum (Closure.closed (menus false)) ∧ RePair.HasSum (Closure.closed (menus true)) := by
  have nd (flip : Bool) : (allEdges (menus flip)).Nodup := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (menus_simple flip)).2
  constructor
  · intro hit
    obtain ⟨bs,p,fit⟩ := (Closure.closed_exact (ms := menus false) (nd false)).mp hit
    exact unsatisfiable_menus ⟨p,(menuModel_exact (menus false) p).mpr ⟨bs,fit⟩⟩
  · obtain ⟨bs,fit⟩ := (menuModel_exact (menus true) coloring).mp satisfiable_menus
    exact (Closure.closed_exact (ms := menus true) (nd true)).mpr ⟨bs,coloring,fit⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus
