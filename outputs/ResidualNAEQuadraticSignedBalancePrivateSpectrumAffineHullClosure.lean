import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHull

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2400000

def Good (r : TallyRow) (anchor : Mask) (g : Equations) : Prop :=
  Period.Learn.Homogeneous g ∧ Period.Learn.Full g ∧ Period.Learn.Scoped r g ∧
    (∀ m : Mask, Constant r anchor m → g.Holds m.contains)

def step (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations) : Equations :=
  match offer cap r anchor g with
  | none=>g
  | some f=>Period.Learn.equation f::g

theorem good_empty (r : TallyRow) (anchor : Mask) : Good r anchor [] := by
  have prior := Period.Learn.good_empty r
  exact ⟨prior.1,prior.2.1,prior.2.2.1,fun _ _ _ em=>False.elim (List.not_mem_nil em)⟩

theorem good_step (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations) (valid : TallyProject.Valid cap r)
    (before : Good r anchor g) : Good r anchor (step cap r anchor g) := by
  obtain ⟨zero,full,scope,sound⟩ := before
  cases found : offer cap r anchor g with
  | none => simpa [step,found] using (show Good r anchor g from ⟨zero,full,scope,sound⟩)
  | some f =>
    obtain ⟨⟨m,fit,fail⟩,necessary,within,unique⟩ := offer_some cap r anchor g valid zero f found
    rw [step,found]
    refine ⟨?_,Period.Learn.full_cons g f zero full m fit fail,?_,?_⟩
    · intro e em
      rcases List.mem_cons.mp em with rfl|old
      · have z (xs : Mask) : (xs.map fun _=>false).sum=false := by
          induction xs with
          | nil => rfl
          | cons x xs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
        exact z f
      · exact zero e old
    · intro e em
      rcases List.mem_cons.mp em with rfl|old
      · exact ⟨unique,within⟩
      · exact scope e old
    · intro n constant e em
      rcases List.mem_cons.mp em with rfl|old
      · exact necessary n constant
      · exact sound n constant e old

theorem good_length (r : TallyRow) (anchor : Mask) (g : Equations) (good : Good r anchor g) : g.length≤r.1.length := by
  obtain ⟨zero,full,scope,_⟩ := good
  have minimal := GuardBasis.rowMinimal_of_realizes g zero full
  have zeroUnits : (Period.Learn.units r).Holds (fun _=>false) := by
    intro e em
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp em
    rfl
  have recovers (a : Nat→Bool) (pins : (Period.Learn.units r).Holds a) : g.Holds a := by
    intro e em
    have all (v : Nat) (vm : v∈e.vars) : a v=false := by
      have h := pins (Period.Learn.equation [v]) (List.mem_map_of_mem ((scope e em).2 vm))
      change a v+false=false at h
      simpa only [show (false:Bool)=0 from rfl,add_zero] using h
    have same : e.vars.map a=e.vars.map (fun _=>false) := List.map_congr_left all
    unfold AffineEquation.Holds
    rw [same]
    exact zero e em
  have bound := GuardBasis.minimal_rows_ge_of_linear_pullback minimal zero zeroUnits id
    (fun _ _=>rfl) recovers
  simpa [Period.Learn.units,TallyProject.names] using bound

theorem step_length (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations) :
    (step cap r anchor g).length≤g.length+1 := by
  cases found : offer cap r anchor g <;> simp [step,found]

theorem progress_length (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations)
    (diff : step cap r anchor g≠g) : (step cap r anchor g).length=g.length+1 := by
  cases found : offer cap r anchor g with
  | none => exact False.elim (diff (by simp [step,found]))
  | some _ => simp [step,found]

theorem iterate_good (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (n : Nat) (g : Equations) (good : Good r anchor g) : Good r anchor ((step cap r anchor)^[n] g) := by
  induction n with
  | zero => exact good
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact good_step cap r anchor _ valid ih

theorem fixed_after (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (n : Nat) (g : Equations) (good : Good r anchor g) (room : r.1.length<g.length+n) :
    step cap r anchor ((step cap r anchor)^[n] g)= (step cap r anchor)^[n] g := by
  induction n generalizing g with
  | zero => have size := good_length r anchor g good; omega
  | succ n ih =>
    by_cases same : step cap r anchor g=g
    · rw [Function.iterate_fixed same]; exact same
    · have size := progress_length cap r anchor g same
      rw [Function.iterate_succ_apply]
      exact ih _ (good_step cap r anchor g valid good) (by omega)

def close (cap : Nat) (r : TallyRow) (anchor : Mask) : Equations := (step cap r anchor)^[r.1.length+1] []

theorem close_good (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) :
    Good r anchor (close cap r anchor) :=
  iterate_good cap r anchor valid _ [] (good_empty r anchor)

theorem close_fixed (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) :
    step cap r anchor (close cap r anchor)=close cap r anchor :=
  fixed_after cap r anchor valid _ [] (good_empty r anchor) (by simp)

theorem close_exact (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) (m : Mask) :
    (close cap r anchor).Holds m.contains↔Constant r anchor m := by
  have good := close_good cap r anchor valid
  have fixed := close_fixed cap r anchor valid
  constructor
  · intro fit
    have none : offer cap r anchor (close cap r anchor)=none := by
      cases h : offer cap r anchor (close cap r anchor) with
      | none => rfl
      | some f =>
        have length : (step cap r anchor (close cap r anchor)).length=(close cap r anchor).length+1 := by simp [step,h]
        rw [fixed] at length
        omega
    exact offer_none cap r anchor _ valid good.1 none m fit
  · exact good.2.2.2 m

theorem close_length (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) :
    (close cap r anchor).length≤r.1.length :=
  good_length r anchor _ (close_good cap r anchor valid)

def initial (cap : Nat) (r : TallyRow) : Option Mask := AffineObservation.witness cap r [] false

theorem initial_sound (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (found : initial cap r=some anchor) : Direction.Holds anchor.contains r :=
  (AffineObservation.witness_sound cap r [] false valid.2 anchor found).1

theorem initial_none (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) :
    initial cap r=none↔¬∃ a,Direction.Holds a r := by
  have exact := AffineObservation.possible_exact cap r [] false valid.2
  have total := AffineObservation.witness_total cap r [] false
  constructor
  · intro no
    rintro ⟨a,fit⟩
    have yes := total.mpr (exact.mpr ⟨a,fit,rfl⟩)
    change (initial cap r).isSome=true at yes
    rw [no] at yes
    contradiction
  · intro no
    cases h : initial cap r with
    | none => rfl
    | some anchor => exact False.elim (no ⟨anchor.contains,initial_sound cap r anchor valid h⟩)

#print axioms good_step
#print axioms good_length
#print axioms close_fixed
#print axioms close_exact
#print axioms close_length
#print axioms initial_sound
#print axioms initial_none

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull
