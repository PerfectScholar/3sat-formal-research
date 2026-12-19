import ResidualAffineBoundarySyndromeGuardPathProjectionNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Factors

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Edge Graph Wire Arc ReachEnd Respects active active_mem on full clash clash_exact
    reach_iff_no_model reachable_reads paint)

set_option maxHeartbeats 1400000

abbrev Between (g : Graph) (u v : Nat) := Relation.ReflTransGen (Arc g) u v

theorem between_no_cut (g : Graph) (u v : Nat) :
    Between g u v ↔ ¬ ∃ a : Assignment, a u = true ∧ a v = false ∧ Respects g a := by
  constructor
  · rintro route ⟨a,source,target,rules⟩
    exact Bool.noConfusion ((reachable_reads rules route source).symm.trans target)
  · intro no
    by_contra h
    classical
    let a : Assignment := fun j => decide (Between g u j)
    refine no ⟨a,by simp [a,Relation.ReflTransGen.refl],by simp [a,h],?_⟩
    intro e edge start
    have seen : Between g u e.1 := by simpa [a] using start
    have next := seen.tail (show Arc g e.1 e.2 from edge)
    simp [a,next]

def liftWire (w : Wire) : Wire := (w.1,(w.2.1+2,w.2.2+2))

def localize (ws : List Wire) (u v : Nat) : List Wire :=
  (none,(0,u+2)) :: (none,(v+2,1)) :: ws.map liftWire

theorem localize_exact (ws : List Wire) (u v : Nat) (flag : Literal Nat → Bool) :
    ReachEnd (active (localize ws u v) flag) ↔ Between (active ws flag) u v := by
  rw [reach_iff_no_model,between_no_cut]
  apply not_congr
  constructor
  · rintro ⟨a,start,stop,rules⟩
    have first : (0,u+2) ∈ active (localize ws u v) flag :=
      active_mem.mpr ⟨_,List.mem_cons_self,rfl,rfl⟩
    have last : (v+2,1) ∈ active (localize ws u v) flag :=
      active_mem.mpr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl⟩
    have off : a (v+2) = false := by
      cases hx : a (v+2)
      · rfl
      · exact Bool.noConfusion ((rules _ last hx).symm.trans stop)
    refine ⟨fun i => a (i+2),rules _ first start,off,?_⟩
    intro e edge yes
    obtain ⟨w,hw,opened,rfl⟩ := active_mem.mp edge
    have present : (liftWire w).2 ∈ active (localize ws u v) flag :=
      active_mem.mpr ⟨liftWire w,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hw)),
        opened,rfl⟩
    exact rules _ present yes
  · rintro ⟨a,start,stop,rules⟩
    refine ⟨paint a,rfl,rfl,?_⟩
    intro e edge yes
    obtain ⟨w,hw,opened,rfl⟩ := active_mem.mp edge
    rcases List.mem_cons.mp hw with h | rest
    · subst w
      exact start
    · rcases List.mem_cons.mp rest with h | other
      · subst w
        exact Bool.noConfusion (stop.symm.trans yes)
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp other
        exact rules q.2 (active_mem.mpr ⟨q,hq,opened,rfl⟩) yes

theorem full_active (ws : List Wire) : full ws = active ws (fun _ => true) := by
  unfold full active
  have keep (w : Wire) : on (fun _ => true) w.1 = true := by cases w.1 <;> rfl
  simp [keep]

def away (pivot : Nat) (e : Edge) : Bool := (e.1 != pivot) && (e.2 != pivot)

def prune (ws : List Wire) (pivot : Nat) : List Wire := ws.filter fun w => away pivot w.2

theorem split_or_avoid {g : Graph} {s t : Nat} (route : Between g s t) (pivot : Nat) :
    (Between g s pivot ∧ Between g pivot t) ∨ Between (g.filter (away pivot)) s t := by
  induction route with
  | refl =>
    by_cases h : s = pivot
    · subst pivot
      exact Or.inl ⟨.refl,.refl⟩
    · exact Or.inr .refl
  | @tail u v prior edge ih =>
    rcases ih with ⟨left,right⟩ | other
    · exact Or.inl ⟨left,right.tail edge⟩
    · by_cases h : v = pivot
      · subst v
        exact Or.inl ⟨prior.tail edge,.refl⟩
      · by_cases hx : u = pivot
        · subst u
          exact Or.inl ⟨prior,.single edge⟩
        · exact Or.inr (other.tail (List.mem_filter.mpr ⟨edge,by simp [away,hx,h]⟩))

def precedes (ws : List Wire) (u v : Nat) : Bool :=
  u == 0 || u == v || !(clash (full (localize (prune ws u) 0 v)))

theorem precedes_extract {ws : List Wire} {u v : Nat} (known : precedes ws u v = true)
    {flag : Literal Nat → Bool} (route : Between (active ws flag) 0 v) :
    Between (active ws flag) 0 u ∧ Between (active ws flag) u v := by
  by_cases start : u = 0
  · subst u
    exact ⟨.refl,route⟩
  by_cases finish : u = v
  · subst u
    exact ⟨route,.refl⟩
  have unavailable : clash (full (localize (prune ws u) 0 v)) = false := by
    simpa [precedes,start,finish] using known
  rcases split_or_avoid route u with pair | bypass
  · exact pair
  · have lifts {a b : Nat} (edge : Arc ((active ws flag).filter (away u)) a b) :
        Arc (active (prune ws u) (fun _ => true)) a b := by
      obtain ⟨seen,avoid⟩ := List.mem_filter.mp edge
      obtain ⟨w,hw,_,same⟩ := active_mem.mp seen
      apply active_mem.mpr
      refine ⟨w,List.mem_filter.mpr ⟨hw,?_⟩,?_,same⟩
      · simpa [same] using avoid
      · cases w.1 <;> rfl
    have through := Relation.ReflTransGen.mono (fun _ _ e => lifts e) _ _ bypass
    have localized := (localize_exact (prune ws u) 0 v (fun _ => true)).mpr through
    have positive := (clash_exact (full (localize (prune ws u) 0 v))).mpr (by
      rw [full_active]
      exact localized)
    rw [unavailable] at positive
    contradiction

end CanonicalResidual.PhaseJoin.GuardPathProjection.Factors
