import ResidualUniqueAutarkyNative
import ResidualUniqueAutarkyShape
import ResidualUniqueAutarkyPhase

/-! The joint fallback remains hard on inputs with no repeated support. -/
namespace CanonicalResidual.AutarkyProfile.UniqueBlocks

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem row_in_copy (f : CNF Nat) (i : Nat) (hi : i ∈ indices f) :
    ∃ r ∈ image f, r ≠ [] ∧ ∀ l ∈ r, (Nat.unpair l.1).1 = i := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (block_anchor f i (v := 2) (by decide))
  let s := r.relabel (tag i)
  have inside : s ∈ image f := copy_mem hi (List.mem_map_of_mem hr)
  have h : (tag i 2,b) ∈ s := List.mem_map_of_mem hb
  refine ⟨s,inside,(fun nil => by simp [nil] at h),?_⟩
  intro l hl
  obtain ⟨⟨v,sign⟩,_,rfl⟩ := List.mem_map.mp hl
  change (Nat.unpair (tag i v)).1 = i
  rw [Nat.unpair_pair]

private theorem enough (f : CNF Nat) : 3 ≤ (image f).length := by
  classical
  have each (i : Fin 3) : ∃ r ∈ image f, r ≠ [] ∧ ∀ l ∈ r, (Nat.unpair l.1).1 = i.val :=
    row_in_copy f i.val (List.mem_range.mpr (by have h := i.isLt; unfold demand; omega))
  choose row used body using each
  let key (i : Fin 3) : ↑((image f).toFinset) := ⟨row i,List.mem_toFinset.mpr (used i)⟩
  have inj : Function.Injective key := by
    intro i j eq
    have same : row i = row j := congrArg Subtype.val eq
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (body i).1
    exact Fin.ext (((body i).2 l hl).symm.trans ((body j).2 l (same ▸ hl)))
  have count := Fintype.card_le_of_injective key inj
  simp only [Fintype.card_fin,Fintype.card_coe] at count
  exact count.trans (List.toFinset_card_le _)

private theorem no_common {f : CNF Nat} (form : DistinctSupports.DistinctThree f) :
    CommonPivot.tryCommon (image f) = none := by
  obtain ⟨r,hr,_,first⟩ := row_in_copy f 0 (by simp [indices])
  obtain ⟨s,hs,_,second⟩ := row_in_copy f 1 (by simp [indices])
  have no : CommonPivot.find (image f) = none := by
    cases found : CommonPivot.find (image f) with
    | none => rfl
    | some l =>
      have hit := (CommonPivot.common_iff ..).mp (CommonPivot.find_sound found)
      obtain ⟨p,hp,shared₁⟩ := hit r hr
      obtain ⟨q,hq,shared₂⟩ := hit s hs
      have bad : (0 : Nat) = 1 := by
        calc
          0 = (Nat.unpair p.1).1 := (first p hp).symm
          _ = (Nat.unpair q.1).1 := by rw [shared₁,shared₂]
          _ = 1 := second q hq
      omega
  unfold CommonPivot.tryCommon CommonPivot.tryPivot
  rw [BinaryPairScan.start_ternary (image f) (fun r hr => ((image_shape form).1 r hr).1)]
  simp [no]

attribute [local irreducible] image

private theorem image_declines (f : CNF Nat)
    (shape : DistinctSupports.DistinctThree (BinaryLookahead.protect f))
    (model : (image (BinaryLookahead.protect f)).Satisfiable) :
    tryUnique (image (BinaryLookahead.protect f)) = none := by
  let g := image (BinaryLookahead.protect f)
  have form : DistinctSupports.DistinctThree g := image_shape shape
  have width : BinaryLookahead.widthTest g = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (form.1 r hr).1.le
  have scanDeclines : BinaryLookahead.scan g = none :=
    BinaryLookahead.scan_of_nonclosed_phases (f := g) model
      (fun _ _ live => phase_nonclosed (f := f) live)
  have skip : BinaryLookahead.tryLook g = none := by
    simp only [BinaryLookahead.tryLook,width,ite_true,scanDeclines]
  change tryUnique g = none
  rw [tryUnique,(image_nodup (BinaryLookahead.protect f)).dedup]
  exact tryProfiles_declines width (image_fixed (BinaryLookahead.protect f)) (no_common shape) skip
    (BinaryPairScan.distinct_falls_through g form (enough (BinaryLookahead.protect f)))

def DistinctFallbackSAT : Set (CNF Nat) := {f |
  f.Nodup ∧ DistinctSupports.DistinctThree f ∧ tryUnique f = none ∧ f ∈ ThreeSAT}

private theorem hard_of_protected_image (make : CNF Nat → CNF Nat)
    (runtime : ComputableInPolyTime make encCNF encCNF)
    (preserves : ∀ f, (make f).Satisfiable ↔ f.Satisfiable)
    (unique : ∀ f, (make f).Nodup)
    (shape : ∀ f, DistinctSupports.DistinctThree f → DistinctSupports.DistinctThree (make f))
    (declines : ∀ f, DistinctSupports.DistinctThree (BinaryLookahead.protect f) →
      (make (BinaryLookahead.protect f)).Satisfiable → tryUnique (make (BinaryLookahead.protect f)) = none) :
    NPHard encCNF DistinctFallbackSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨make ∘ BinaryLookahead.reduce,runtime.comp BinaryLookahead.reduce_poly,fun f => ?_⟩
  let src := BinaryLookahead.reduce f
  have good : (make src).Satisfiable ↔ f ∈ ThreeSAT := (preserves src).trans (BinaryLookahead.reduce_sat f)
  have original : DistinctSupports.DistinctThree src := BinaryLookahead.reduceShape f
  have new : DistinctSupports.DistinctThree (make src) := shape src original
  constructor
  · intro yes
    have model := good.mpr yes
    exact ⟨unique src,new,declines (SupportBlindReduction.reduceThreeSAT f) original model,
      fun r hr => (new.1 r hr).1.le,model⟩
  · rintro ⟨_,_,_,_,yes⟩
    exact good.mp yes

theorem fallback_npHard : NPHard encCNF DistinctFallbackSAT :=
  hard_of_protected_image image image_poly image_sat image_nodup (fun _ => image_shape) image_declines

end CanonicalResidual.AutarkyProfile.UniqueBlocks

#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.fallback_npHard
