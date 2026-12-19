import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverEntry
import ResidualWidePairCentralClauseCofactor
import ResidualScopeGuardStarTriangleFreePadding

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall

open Cslib.Logic.PL Cslib.Complexity Finset DistinctSupports
open CanonicalResidual.LinearTwoPinMinimum (withoutNames without_support)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Shape)

namespace Matching
export CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame
  (Shape Extends Tracks Conflict JointClause pair_extends_iff opposite_exact same_row_of_shared_name)
end Matching

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000

def frame (f : Rows) (center : Clause') : Rows :=
  ((f.filter fun r => decide (r ≠ center ∧ ¬Disjoint (support r) (support center))).map
    fun r => withoutNames r (support center))

theorem frame_mem {f : Rows} {center q : Clause'} :
    q ∈ frame f center ↔ ∃ r ∈ f,r ≠ center ∧
      ¬Disjoint (support r) (support center) ∧ withoutNames r (support center) = q := by
  simp only [frame,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨used,apart,touch⟩,eq⟩
    exact ⟨r,used,apart,touch,eq⟩
  · rintro ⟨r,used,apart,touch,eq⟩
    exact ⟨r,⟨used,apart,touch⟩,eq⟩

theorem two_intersect {r s : Clause'} (one : (support r ∩ support s).card ≤ 1)
    {v w : Nat} (vr : v ∈ support r) (vs : v ∈ support s) (wr : w ∈ support r) (ws : w ∈ support s) :
    v = w := by
  by_contra ne
  exact (Nat.not_lt_of_ge one) (Finset.one_lt_card.mpr
    ⟨v,Finset.mem_inter.mpr ⟨vr,vs⟩,w,Finset.mem_inter.mpr ⟨wr,ws⟩,ne⟩)

theorem row_distinct {f : Rows} (shape : HornPair.LinearThree f) {r : Clause'} (hr : r ∈ f) :
    (r.map Prod.fst).Nodup := by
  apply Twin.BinaryConsequences.nodup_of_full_card
  rw [List.length_map,(shape.1 r hr).1]
  exact (shape.1 r hr).2

theorem literal_sign_unique {r : Clause'} (nd : (r.map Prod.fst).Nodup)
    {v : Nat} {a b : Bool} (ha : (v,a) ∈ r) (hb : (v,b) ∈ r) : a = b :=
  congrArg Prod.snd (List.inj_on_of_nodup_map nd ha hb rfl)

theorem frame_shape {f : Rows} (shape : Shape f) {c : Clause'} (hc : c ∈ f) :
    Matching.Shape (frame f c) := by
  constructor
  · intro q hq
    obtain ⟨r,hr,rc,touch,eq⟩ := frame_mem.mp hq
    have cardOne : (support r ∩ support c).card = 1 := by
      have low : 0 < (support r ∩ support c).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp touch)
      have high := shape.1.2 r hr c hc rc
      omega
    have number := Finset.card_sdiff_add_card_inter (support r) (support c)
    rw [(shape.1.1 r hr).2,cardOne,← without_support,eq] at number
    have names : (q.map Prod.fst).Nodup :=
      (show q.Sublist r from eq ▸ List.filter_sublist).map Prod.fst |>.nodup (row_distinct shape.1 hr)
    have width : q.length = 2 := by
      have length : (support q).card = q.length := by
        rw [support,List.toFinset_card_of_nodup names,List.length_map]
      omega
    obtain ⟨l,k,rfl⟩ := List.length_eq_two.mp width
    exact ⟨l,k,rfl,by simpa using names⟩
  · intro q hq p hp different
    obtain ⟨r,hr,rc,rt,eq⟩ := frame_mem.mp hq
    obtain ⟨s,hs,sc,st,ep⟩ := frame_mem.mp hp
    have rs : r ≠ s := fun same => different (eq.symm.trans (same ▸ ep))
    obtain ⟨u,hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp rt
    obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp st
    obtain ⟨ur,uc⟩ := Finset.mem_inter.mp hu
    obtain ⟨vs,vc⟩ := Finset.mem_inter.mp hv
    apply Finset.disjoint_left.mpr
    intro x xq xp
    rw [← eq,without_support] at xq
    rw [← ep,without_support] at xp
    obtain ⟨xr,away⟩ := Finset.mem_sdiff.mp xq
    have xs := (Finset.mem_sdiff.mp xp).1
    have links := shape.2 r hr s hs c hc rs sc rc.symm
      x (Finset.mem_inter.mpr ⟨xr,xs⟩)
      v (Finset.mem_inter.mpr ⟨vs,vc⟩)
      u (Finset.mem_inter.mpr ⟨uc,ur⟩)
    rcases links with xv | vu | ux
    · exact away (xv ▸ vc)
    · have xu := two_intersect (shape.1.2 r hr s hs rs) xr xs ur (vu ▸ vs)
      exact away (xu ▸ uc)
    · exact away (ux.symm ▸ uc)

theorem frame_avoids {f : Rows} {c : Clause'} {v : Nat} (inside : v ∈ support c) :
    v ∉ (frame f c).vars := by
  intro member
  obtain ⟨q,hq,p,l⟩ := CNF.mem_vars.mp member
  obtain ⟨r,_,_,_,eq⟩ := frame_mem.mp hq
  have use : v ∈ support q := support_mem.mpr ⟨(v,p),l,rfl⟩
  rw [← eq,without_support] at use
  exact (Finset.mem_sdiff.mp use).2 inside

private theorem bad_unique {g : Rows} (shape : Matching.Shape g) {x z : Nat} (apart : x ≠ z)
    {a b a' b' : Bool} (no : ¬ Matching.Extends g [(x,a),(z,b)])
    (also : ¬ Matching.Extends g [(x,a'),(z,b')]) : a = a' ∧ b = b' := by
  classical
  have hit : Matching.Conflict g (x,a) (z,b) := by
    by_contra h
    exact no ((Matching.pair_extends_iff shape _ _).mpr h)
  have hit' : Matching.Conflict g (x,a') (z,b') := by
    by_contra h
    exact also ((Matching.pair_extends_iff shape _ _).mpr h)
  have impossible (p q : Bool) : ((x,p) : Literal Nat) ≠ Std.Sat.Literal.negate (z,q) :=
    fun h => apart ((Matching.opposite_exact _ _).mp h).1
  obtain ⟨_,r,hr,l,k⟩ := hit.resolve_left (impossible _ _)
  obtain ⟨_,s,hs,l',k'⟩ := hit'.resolve_left (impossible _ _)
  have same := Matching.same_row_of_shared_name shape hr hs
    (support_mem.mpr ⟨_,l,rfl⟩) (support_mem.mpr ⟨_,l',rfl⟩)
  subst s
  obtain ⟨u,v,rfl,uv⟩ := shape.endpoints r hr
  have nd : ([(u : Literal Nat),v].map Prod.fst).Nodup := by simp [uv]
  change (x,!a) ∈ [u,v] at l
  change (x,!a') ∈ [u,v] at l'
  change (z,!b) ∈ [u,v] at k
  change (z,!b') ∈ [u,v] at k'
  exact ⟨by simpa using literal_sign_unique nd l l',by simpa using literal_sign_unique nd k k'⟩

theorem common_phase {g h : Rows} (one : Matching.Shape g) (two : Matching.Shape h)
    {x z : Nat} (apart : x ≠ z) : ∃ a b,Matching.Extends g [(x,a),(z,b)] ∧
      Matching.Extends h [(x,a),(z,b)] := by
  classical
  by_contra! none
  have skip (a b : Bool) : ¬ Matching.Extends g [(x,a),(z,b)] ∨ ¬ Matching.Extends h [(x,a),(z,b)] :=
    not_and_or.mp (fun h => none a b h.1 h.2)
  rcases skip false false with g₀ | h₀
  · have h₁ : ¬ Matching.Extends h [(x,false),(z,true)] := (skip false true).resolve_left
      (fun bad => Bool.false_ne_true (bad_unique one apart g₀ bad).2)
    rcases skip true false with g₂ | h₂
    · exact Bool.false_ne_true (bad_unique one apart g₀ g₂).1
    · exact Bool.false_ne_true (bad_unique two apart h₁ h₂).1
  · have g₁ : ¬ Matching.Extends g [(x,false),(z,true)] := (skip false true).resolve_right
      (fun bad => Bool.false_ne_true (bad_unique two apart h₀ bad).2)
    rcases skip true false with g₂ | h₂
    · exact Bool.false_ne_true (bad_unique one apart g₁ g₂).1
    · exact Bool.false_ne_true (bad_unique two apart h₀ h₂).1

#print axioms frame_shape
#print axioms frame_avoids
#print axioms common_phase

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall
