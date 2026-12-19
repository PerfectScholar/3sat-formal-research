import ResidualPhaseGuardCoverOptimal

namespace CanonicalResidual.ProjectionWidth.GuardCover

open Cslib.Logic.PL
open WideAuxiliary.JointBoundary.GuardTable (Guard active)

private def cut : Finset Nat := {0,1}
private def first : ↥cut := ⟨0,by decide⟩
private def second : ↥cut := ⟨1,by decide⟩
private def unit : Row := {(2,true)}
private def constant (bit : Bool) : Context cut := fun _ => bit
private def mixed : Context cut := fun v => decide (v = second)
private def parityFaces (b : Context cut) : Key := if b first = b second then {unit} else ∅

private theorem parity_stable : Stable parityFaces (fun _ => true) := by
  intro b
  by_cases eq : b first = b second <;> simp [parityFaces,eq,PrimeBasis.Aligned,unit,cut]

private theorem parity_prime (b : Context cut) (r : Row) :
    r ∈ minimal (parityFaces b) ↔ r = unit ∧ b first = b second := by
  have singleton : minimal ({unit} : Key) = {unit} := by decide
  by_cases eq : b first = b second
  · simp [parityFaces,eq,singleton]
  · simp [parityFaces,eq,minimal]

private theorem mixed_illegal {gd : Guard cut} :
    Legal parityFaces ⟨unit,gd⟩ → ¬ active gd mixed := by
  intro legal on
  obtain ⟨s,hs,_⟩ := legal _ on
  have same := ((parity_prime mixed s).mp hs).2
  have apart : mixed first ≠ mixed second := by decide
  exact apart same

theorem diagonal_needs_two {g : CNF Nat} (exactRep : ∀ a, g.eval a = true ↔ Model parityFaces a) :
    2 ≤ g.length := by
  obtain ⟨es,legal,covers,count,_,_⟩ := normalize parity_stable exactRep
  obtain ⟨left,hl,bodyL,onL⟩ := covers (constant false) unit ((parity_prime ..).mpr ⟨rfl,rfl⟩)
  obtain ⟨right,hr,_,onR⟩ := covers (constant true) unit ((parity_prime ..).mpr ⟨rfl,rfl⟩)
  have apart : left ≠ right := by
    intro same
    subst right
    have empty : left.guard = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro p used
      have offL := onL p used
      have offR := onR p used
      cases v : p.2 <;> simp_all [constant]
    have legalL := (legal left hl).1
    have pair : left = ⟨unit,left.guard⟩ := by cases left; cases bodyL; rfl
    have activeMixed : active left.guard mixed := by simp [empty,active]
    exact mixed_illegal (pair ▸ legalL) activeMixed
  have subset : [left,right] ⊆ es := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hl
    · obtain rfl := List.mem_singleton.mp he
      exact hr
  have lower := (List.nodup_cons.mpr
    ⟨by simpa using apart,List.nodup_singleton right⟩ : [left,right].Nodup).length_le_of_subset subset
  exact lower.trans (by simpa only [compile,List.length_map] using count)

private def fullGuard (b : Context cut) : Guard cut :=
  Finset.univ.image fun v => (v,!b v)

private theorem full_active (b c : Context cut) : active (fullGuard b) c ↔ c = b := by
  constructor
  · intro on
    funext v
    have used : (v,!b v) ∈ fullGuard b := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have miss := on _ used
    change c v ≠ !b v at miss
    cases h₁ : b v <;> cases h₂ : c v <;> simp_all
  · intro same p hp
    subst c
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
    change b v ≠ !b v
    cases h : b v <;> decide

theorem diagonal_attains_two :
    ∃ g : CNF Nat, g.length = 2 ∧ (∀ c ∈ g, c.length ≤ 3) ∧
      ∀ a, g.eval a = true ↔ Model parityFaces a := by
  let pieces (bit : Bool) : Piece cut := ⟨unit,fullGuard (constant bit)⟩
  let es := [pieces false,pieces true]
  have legal (v : Bool) : Legal parityFaces (pieces v) := by
    intro b on
    have eq := (full_active (constant v) b).mp on
    subst b
    exact ⟨unit,(parity_prime ..).mpr ⟨rfl,rfl⟩,Finset.Subset.refl _⟩
  have cover : Covers parityFaces es := by
    intro b r hr
    obtain ⟨rfl,same⟩ := (parity_prime b r).mp hr
    have eq : b = constant (b first) := by
      funext v
      have elem : v = first ∨ v = second := by
        have mem := v.property
        change v.val ∈ ({0,1} : Finset Nat) at mem
        rcases Finset.mem_insert.mp mem with name | name
        · exact Or.inl (Subtype.ext name)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp name))
      rcases elem with rfl | rfl
      · rfl
      · exact same.symm
    have used : pieces (b first) ∈ es := by cases h : b first <;> simp [es]
    exact ⟨pieces (b first),used,rfl,(full_active _ _).mpr eq⟩
  refine ⟨compile es,rfl,?_,compile_exact ?_ cover⟩
  · intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    change p ∈ [pieces false,pieces true] at hp
    rcases List.mem_cons.mp hp with rfl | tail
    · rw [Finset.length_toList]
      change (rowOf ⟨unit,fullGuard (constant false)⟩).card ≤ 3
      decide
    · obtain rfl := List.mem_singleton.mp tail
      rw [Finset.length_toList]
      change (rowOf ⟨unit,fullGuard (constant true)⟩).card ≤ 3
      decide
  · intro p hp
    change p ∈ [pieces false,pieces true] at hp
    rcases List.mem_cons.mp hp with rfl | tail
    · exact legal false
    · obtain rfl := List.mem_singleton.mp tail
      exact legal true

end CanonicalResidual.ProjectionWidth.GuardCover
