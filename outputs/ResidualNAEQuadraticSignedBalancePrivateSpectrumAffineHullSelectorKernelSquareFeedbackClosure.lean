import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

open Gram (Vector Weight)
set_option maxHeartbeats 2600000

def tick (state : Option System) : Option System := state.bind step

def measure (state : Option System) : Nat := state.elim 0 (fun vs=>(names vs).length+1)

def Live (state : Option System) : Prop := state.elim False (fun vs=>∃ a,Satisfies vs a)

theorem tick_exact (state : Option System) : Live (tick state)↔Live state := by
  cases state with
  | none => rfl
  | some vs =>
    cases h : step vs with
    | none =>
      change Live (step vs)↔_
      rw [h]
      exact (iff_false_intro (step_none vs h)).symm
    | some after =>
      change Live (step vs)↔_
      rw [h]
      exact step_some vs after h

theorem tick_decreases (state : Option System) (changeState : tick state≠state) :
    measure (tick state)<measure state := by
  cases state with
  | none => exact False.elim (changeState rfl)
  | some vs =>
    cases h : step vs with
    | none => simp [tick,h,measure]
    | some after =>
      rcases step_contracts vs after h with same|smaller
      · exact False.elim (changeState (by simp [tick,h,same]))
      · simpa [tick,h,measure] using Nat.add_lt_add_right smaller 1

theorem fixed_iterate (state : Option System) (n : Nat) (fixed : tick state=state) :
    tick^[n] state=state := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem iterate_fixed (state : Option System) (n : Nat) (enough : measure state≤n) :
    tick (tick^[n] state)=tick^[n] state := by
  induction n generalizing state with
  | zero =>
    cases state with
    | none => rfl
    | some vs => simp [measure] at enough
  | succ n ih =>
    by_cases fixed : tick state=state
    · rw [fixed_iterate state (n+1) fixed,fixed]
    · have smaller := tick_decreases state fixed
      rw [Function.iterate_succ_apply]
      exact ih (tick state) (by omega)

theorem iterate_exact (state : Option System) (n : Nat) : Live (tick^[n] state)↔Live state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_exact _).trans ih

def close (vs : System) : Option System := tick^[(names vs).length+1] (some vs)

theorem close_fixed (vs : System) : tick (close vs)=close vs :=
  iterate_fixed _ _ (by simp [measure])

theorem close_exact (vs : System) : Live (close vs)↔∃ a,Satisfies vs a :=
  iterate_exact _ _

theorem canonical_length (v : Vector) : (canonical v).length≤v.length := by
  unfold canonical nonzero
  exact (List.length_filter_le _ _).trans (by
    simp only [List.length_map]
    exact (List.Sublist.length_le (List.dedup_sublist (TallyProject.names v))).trans (by simp [TallyProject.names]))

theorem canonical_mass (v : Vector) : TallyProject.mass (canonical v)≤TallyProject.mass v := by
  let ns := (TallyProject.names v).dedup
  let joined := ns.map fun x=>(x,JointReach.coeffAt v x)
  have filter : TallyProject.mass (nonzero joined)≤TallyProject.mass joined :=
    List.Sublist.sum_le_sum (List.filter_sublist.map (fun w : Weight=>w.2.natAbs)) (fun _ _=>Nat.zero_le _)
  have coeff : TallyProject.mass joined≤(ns.map (JointReach.absAt v)).sum := by
    change (joined.map (fun w : Weight=>w.2.natAbs)).sum≤_
    simp only [joined,List.map_map,Function.comp_def]
    exact List.sum_le_sum (fun x _=>JointReach.coeff_abs v x)
  have mass := JointReach.abs_reindex v ns (List.nodup_dedup _) (fun x xm=>List.mem_dedup.mpr xm)
  exact filter.trans (coeff.trans mass.le)

theorem rename_abs (link : Link) (w : Weight) : (rename link w).2.natAbs=w.2.natAbs := by
  by_cases eq : w.1=link.1
  · cases f : link.2.2 <;> simp [rename,eq,f]
  · simp [rename,eq]

theorem rename_mass (link : Link) (v : Vector) : TallyProject.mass (v.map (rename link))=TallyProject.mass v := by
  unfold TallyProject.mass Reach.magnitudes
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  exact rename_abs link w

theorem merge_length (link : Link) (v : Vector) : (mergeRow link v).length≤v.length :=
  (canonical_length _).trans (by simp)

theorem merge_mass (link : Link) (v : Vector) : TallyProject.mass (mergeRow link v)≤TallyProject.mass v :=
  (canonical_mass _).trans (rename_mass link v).le

structure Bounded (initial current : System) : Prop where
  labels : names current⊆names initial
  row_count : current.length ≤ initial.length
  rows : ∀ v∈current,∃ old∈initial,v.length ≤ old.length ∧ TallyProject.mass v ≤ TallyProject.mass old

theorem initial_bounded (vs : System) : Bounded vs vs :=
  ⟨fun _ h=>h,le_rfl,fun v vm=>⟨v,vm,le_rfl,le_rfl⟩⟩

theorem merge_bounded (initial vs : System) (bound : Bounded initial vs) (link : Link)
    (target : link.2.1∈names vs) (ne : link.1≠link.2.1) : Bounded initial (mergeSystem link vs) := by
  constructor
  · intro x xm
    have old := (List.erase_sublist (a:=link.1) (l:=names vs)).subset (merge_names vs link target ne xm)
    exact bound.labels old
  · simpa [mergeSystem] using bound.row_count
  · intro v vm
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp vm
    obtain ⟨old,om,len,mass⟩ := bound.rows w wm
    exact ⟨old,om,(merge_length link w).trans len,(merge_mass link w).trans mass⟩

theorem step_bounded (initial vs after : System) (bound : Bounded initial vs) (h : step vs=some after) :
    Bounded initial after := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · obtain rfl := Option.some.inj h
      exact bound
    · rename_i link hl
      obtain rfl := Option.some.inj h
      obtain ⟨_,ym,ne,_⟩ := choose_link_sound (names vs) (Kernel.prepare (liftSystem vs)) link hl
      exact merge_bounded initial vs bound link ym ne

theorem reachable_bounded (initial : System) (n : Nat) (after : System)
    (h : tick^[n] (some initial)=some after) : Bounded initial after := by
  induction n generalizing after with
  | zero =>
    obtain rfl := Option.some.inj h
    exact initial_bounded initial
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases prior : tick^[n] (some initial) with
    | none => simp [prior,tick] at h
    | some vs =>
      have bound := ih vs prior
      rw [prior] at h
      exact step_bounded initial vs after bound h

#print axioms tick_exact
#print axioms tick_decreases
#print axioms iterate_fixed
#print axioms close_fixed
#print axioms close_exact
#print axioms merge_length
#print axioms merge_mass
#print axioms reachable_bounded

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

