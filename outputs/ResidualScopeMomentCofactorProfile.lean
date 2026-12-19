import ResidualScopeMomentCofactor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! At the first possible degree the cofactor test becomes an intersection of linear images. -/
namespace CanonicalResidual.PinSummary.MomentCofactor

open scoped BigOperators

variable {I : Type}

theorem eval_injective : Function.Injective (fun p : Polynomial I => eval p) := by
  classical
  intro p q same
  funext t
  refine t.strongInductionOn ?_
  intro t ih
  have seen : t ∈ t.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  have equalSmall : (∑ s ∈ t.powerset.erase t, p s) = ∑ s ∈ t.powerset.erase t, q s := by
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨different,inside⟩ := Finset.mem_erase.mp hs
    exact ih s (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp inside,different⟩)
  have equalEval := congrFun same t
  change (∑ s ∈ t.powerset, p s) = ∑ s ∈ t.powerset, q s at equalEval
  have pSplit := Finset.sum_erase_add _ p seen
  have qSplit := Finset.sum_erase_add _ q seen
  rw [← pSplit,← qSplit,equalSmall] at equalEval
  exact add_left_cancel equalEval

def evaluation (s : Finset I) : Polynomial I →ₗ[Field] Field where
  toFun p := eval p s
  map_add' p q := by simpa only [eval,Pi.add_apply] using
    (Finset.sum_add_distrib (s := s.powerset) (f := p) (g := q))
  map_smul' c p := by simpa only [eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] using
    (Finset.mul_sum (s := s.powerset) (f := p) c).symm

def certificateSpace (d : Nat) (bad : Set (Finset I)) : Submodule Field (Polynomial I) where
  carrier := {p | DegreeLE d p ∧ Vanishes bad p}
  zero_mem' := ⟨fun _ _ => rfl,fun s _ => (evaluation s).map_zero⟩
  add_mem' := by
    rintro p q ⟨sp,zp⟩ ⟨sq,zq⟩
    refine ⟨fun s high => by simp [sp s high,sq s high],fun s seen => ?_⟩
    change evaluation s (p+q) = 0
    rw [map_add,show evaluation s p = 0 from zp s seen,show evaluation s q = 0 from zq s seen,add_zero]
  smul_mem' := by
    rintro c p ⟨sp,zp⟩
    refine ⟨fun s high => by simp [sp s high],fun s seen => ?_⟩
    change evaluation s (c • p) = 0
    rw [map_smul,show evaluation s p = 0 from zp s seen,smul_zero]

abbrev ExactDegree (I : Type) (d : Nat) := {s : Finset I // s.card = d}

def leadingMap (d : Nat) : Polynomial I →ₗ[Field] (ExactDegree I d → Field) :=
  LinearMap.pi (fun s => LinearMap.proj s.val)

def leadingSpace (d : Nat) (bad : Set (Finset I)) : Submodule Field (ExactDegree I d → Field) :=
  (certificateSpace d bad).map (leadingMap d)

theorem leading_iff {d : Nat} {p q : Polynomial I} (lp : DegreeLE d p) (lq : DegreeLE d q) :
    LeadingMatch d p q ↔ leadingMap d p = leadingMap d q := by
  constructor
  · intro same
    funext s
    exact same s.val (by rw [s.property])
  · intro same s high
    by_cases above : d < s.card
    · exact (lp s above).trans (lq s above).symm
    · exact congrFun same (⟨s,by omega⟩ : ExactDegree I d)

theorem profile_count [DecidableEq I] [Fintype I] (d : Nat) :
    Fintype.card (ExactDegree I d) = (Fintype.card I).choose d := by
  classical
  change Fintype.card {s : Finset I // s.card = d} = _
  have shape : ((Finset.univ : Finset (Finset I)).filter (fun s => s.card = d)) =
      (Finset.univ : Finset I).powersetCard d := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype,shape,Finset.card_powersetCard,Finset.card_univ]

private theorem nonzero_leading_of_first {bad : Set (Finset I)} {d : Nat} {p : Polynomial I}
    (small : DegreeLE d p) (zeros : Vanishes bad p) (hit : ∃ s, eval p s ≠ 0)
    (earlier : ∀ e < d, ¬ HasCertificate e bad) : leadingMap d p ≠ 0 := by
  intro zero
  have topZero (s : Finset I) (high : d ≤ s.card) : p s = 0 := by
    by_cases above : d < s.card
    · exact small s above
    · exact congrFun zero (⟨s,by omega⟩ : ExactDegree I d)
  cases d with
  | zero =>
    have pzero : p = 0 := funext (fun s => topZero s (Nat.zero_le _))
    obtain ⟨s,hs⟩ := hit
    simp [pzero,eval] at hs
  | succ e =>
    apply earlier e (Nat.lt_succ_self e)
    exact ⟨p,fun s high => topZero s high,zeros,hit⟩

private theorem hit_of_nonzero_leading {d : Nat} {p : Polynomial I} (nonzero : leadingMap d p ≠ 0) :
    ∃ s, eval p s ≠ 0 := by
  classical
  by_contra! absent
  have pzero : p = 0 := eval_injective (funext fun s => by
    change eval p s = eval 0 s
    rw [absent s]
    simp [eval])
  exact nonzero (by rw [pzero,map_zero])

theorem first_degree_iff_shared_profile {d : Nat} {bad : Set (Finset (Option I))}
    (minimal : ∀ e < d, ¬ HasCertificate e (side bad false) ∧ ¬ HasCertificate e (side bad true)) :
    HasCertificate d bad ↔
      ∃ v ∈ leadingSpace d (side bad false) ⊓ leadingSpace d (side bad true), v ≠ 0 := by
  constructor
  · rintro hit
    obtain ⟨p,q,lp,lq,match_,zp,zq,nonzero⟩ := (cofactor_criterion d bad).mp hit
    have equal := (leading_iff lp lq).mp match_
    refine ⟨leadingMap d p,⟨⟨p,⟨lp,zp⟩,rfl⟩,⟨q,⟨lq,zq⟩,equal.symm⟩⟩,?_⟩
    rcases nonzero with hp | hq
    · exact nonzero_leading_of_first lp zp hp (fun e he => (minimal e he).1)
    · rw [equal]
      exact nonzero_leading_of_first lq zq hq (fun e he => (minimal e he).2)
  · rintro ⟨v,⟨⟨p,⟨lp,zp⟩,hp⟩,⟨q,⟨lq,zq⟩,hq⟩⟩,nonzero⟩
    apply (cofactor_criterion d bad).mpr
    exact ⟨p,q,lp,lq,(leading_iff lp lq).mpr (hp.trans hq.symm),zp,zq,
      Or.inl (hit_of_nonzero_leading (fun zero => nonzero (hp.symm.trans zero)))⟩

theorem shared_profile_rank [DecidableEq I] [Fintype I]
    (d : Nat) (a b : Set (Finset I)) :
    Module.finrank Field ↥(leadingSpace d a ⊔ leadingSpace d b) +
        Module.finrank Field ↥(leadingSpace d a ⊓ leadingSpace d b) =
      Module.finrank Field ↥(leadingSpace d a) + Module.finrank Field ↥(leadingSpace d b) :=
  Submodule.finrank_sup_add_finrank_inf_eq _ _

end CanonicalResidual.PinSummary.MomentCofactor
