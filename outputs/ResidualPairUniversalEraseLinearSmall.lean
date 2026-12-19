import ResidualPairUniversalEraseLinear
import ResidualPairUniversalEraseClosure

namespace CanonicalResidual.PairUniversalErase.Linear

open Cslib.Logic.PL Finset DistinctSupports
open HornPair (LinearThree)

set_option maxHeartbeats 720000

private theorem few_rows_few_names {f : CNF Nat} (shape : LinearThree f) (small : f.length ≤ 1) : f.distinctVars.length ≤ 3 := by
  cases f with
  | nil => decide
  | cons r tail =>
    have none : tail = [] := by
      change tail.length+1 ≤ 1 at small
      exact List.length_eq_zero_iff.mp (by omega)
    subst tail
    have same : (CNF.distinctVars ([r] : CNF Nat)).toFinset = support r := by
      ext v
      rw [List.mem_toFinset,CNF.mem_distinctVars,CNF.mem_vars,support_mem]
      constructor
      · rintro ⟨q,hq,b,hit⟩
        rw [List.mem_singleton.mp hq] at hit
        exact ⟨(v,b),hit,rfl⟩
      · rintro ⟨l,hl,rfl⟩
        exact ⟨r,by simp,l.2,by simpa only [Prod.eta] using hl⟩
    have count := congrArg Finset.card same
    rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),(shape.1 r (by simp)).2] at count
    exact count.le

theorem closure_small_of_four {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) (width : f.length ≤ 4)
    {p : Nat × Nat} (uLive : p.1 ∈ f.vars) (vLive : p.2 ∈ f.vars) (ready : safe (f,p) = true) :
    (closure f).distinctVars.length ≤ 3 := by
  have found : ∃ q,pick f = some q := by
    rcases p with ⟨u,v⟩
    cases h : pick f with
    | none => exact (Bool.false_ne_true (((pick_none_iff f).mp h u uLive v vLive).symm.trans ready)).elim
    | some q => exact ⟨q,rfl⟩
  obtain ⟨⟨x,y⟩,picked⟩ := found
  obtain ⟨hx,hy,hit⟩ := pick_sound picked
  obtain ⟨apart,total⟩ := (safe_iff _).mp hit
  have centers := (total_iff_centered shape both hx hy apart).mp total
  have three := centered_local_three shape both apart hx hy centers
  change 3 ≤ (PairProjection.localRows (f,(x,y))).length at three
  have split := (List.filter_append_perm (PairProjection.touches (x,y)) f).length_eq
  change ((PairProjection.localRows (f,(x,y))) ++ PairProjection.outsideRows (f,(x,y))).length = f.length at split
  rw [List.length_append] at split
  have smallStep : (step f).length ≤ 1 := by
    rw [step,picked,Option.elim_some]
    omega
  have size : (closure f).length ≤ 1 := by
    cases h : f.length with
    | zero => have shorter := step_drops picked; omega
    | succ n =>
      rw [closure,h,Function.iterate_succ_apply]
      exact (rounds_sublist (step f) n).length_le.trans smallStep
  have preserved := (rounds_sublist f f.length).subset
  exact few_rows_few_names ⟨fun r hr => shape.1 r (preserved hr),
    fun r hr s hs => shape.2 r (preserved hr) s (preserved hs)⟩ size

end CanonicalResidual.PairUniversalErase.Linear
