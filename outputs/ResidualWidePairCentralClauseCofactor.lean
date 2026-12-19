import ResidualWidePairQuietDenialGuard

/-! Assigning the entire support of one ternary clause produces a
matching-shaped binary frame if the original supports are linear and
Berge-triangle-free and the chosen clause has been satisfied. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Lit)
open LinearTwoPinMinimum (withoutNames without_support restrict_view support_length_of_residual)
open PooledUnits.QuietFrame (Layout)
open PooledUnits.TriangleFree (NoTriangle)

set_option maxHeartbeats 2100000

abbrev pinNames (ps : Clause Nat) : Finset Nat := (ps.map Prod.fst).toFinset

private structure Origin (f : CNF Nat) (ps : Clause Nat) (r : Clause Nat) where
  before : Clause Nat
  listed : before ∈ f
  clipped : r = withoutNames before (pinNames ps)

private theorem readOrigin {f : CNF Nat} {ps : Clause Nat} {r : Clause Nat}
    (used : r ∈ f.restrictList ps) : Nonempty (Origin f ps r) := by
  obtain ⟨q,hq,eq⟩ := restrict_view used
  exact ⟨⟨q,hq,eq⟩⟩

private theorem Origin.names {f : CNF Nat} {ps : Clause Nat} {r : Clause Nat} (p : Origin f ps r) :
    support r = support p.before \ pinNames ps :=
  (congrArg support p.clipped).trans (without_support p.before (pinNames ps))

private theorem Origin.live {f : CNF Nat} {ps : Clause Nat} {r : Clause Nat} (p : Origin f ps r)
    {x : Nat} (hx : x ∈ support r) : x ∈ support p.before ∧ x ∉ pinNames ps := by
  rw [p.names] at hx
  exact Finset.mem_sdiff.mp hx

private theorem Origin.disagree {f : CNF Nat} {ps : Clause Nat} {r s : Clause Nat}
    (p : Origin f ps r) (q : Origin f ps s) (different : r ≠ s) : p.before ≠ q.before := by
  intro same
  exact different (p.clipped.trans ((congrArg (fun c => withoutNames c (pinNames ps)) same).trans q.clipped.symm))

private theorem Origin.count {f : CNF Nat} {ps : Clause Nat} {r : Clause Nat}
    (p : Origin f ps r) (linear : HornPair.LinearThree f) (used : r ∈ f.restrictList ps) :
    r.length + (support p.before ∩ pinNames ps).card = 3 := by
  rw [← support_length_of_residual linear used,p.names,Finset.card_sdiff_add_card_inter,(linear.1 _ p.listed).2]

private theorem common_eq {a b : Finset Nat} (bound : (a ∩ b).card ≤ 1)
    {u v : Nat} (ua : u ∈ a) (ub : u ∈ b) (va : v ∈ a) (vb : v ∈ b) : u = v := by
  by_contra different
  exact (Nat.not_lt_of_ge bound)
    (Finset.one_lt_card.mpr ⟨u,Finset.mem_inter.mpr ⟨ua,ub⟩,v,Finset.mem_inter.mpr ⟨va,vb⟩,different⟩)

private theorem Origin.not_center {f : CNF Nat} {ps : Clause Nat} {r center : Clause Nat}
    (p : Origin f ps r) (centerNames : pinNames ps = support center) (nonempty : r ≠ []) :
    p.before ≠ center := by
  intro same
  apply nonempty
  rw [p.clipped,same,centerNames,withoutNames]
  apply List.filter_eq_nil_iff.mpr
  intro l used
  have scope : l.1 ∈ support center := support_mem.mpr ⟨l,used,rfl⟩
  simp [scope]

private theorem Origin.anchor {f : CNF Nat} {ps : Clause Nat} {r : Clause Nat}
    (p : Origin f ps r) (linear : HornPair.LinearThree f) (used : r ∈ f.restrictList ps)
    (short : r.length ≤ 2) : ∃ x ∈ support p.before,x ∈ pinNames ps := by
  have count := p.count linear used
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (support p.before ∩ pinNames ps).card by omega)
  exact ⟨x,(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩

theorem central_frame_shape {f : CNF Nat} (linear : HornPair.LinearThree f) (triangle : NoTriangle f)
    {center : Clause Nat} (listed : center ∈ f) {ps : Clause Nat} (centerNames : pinNames ps = support center)
    (noEmpty : ([] : Clause Nat) ∉ f.restrictList ps) : MatchingFrame.Shape (base (f.restrictList ps)) := by
  constructor
  · intro r used
    have raw : r ∈ f.restrictList ps := (List.mem_filter.mp used).1
    have nonempty : r ≠ [] := fun eq => noEmpty (eq ▸ raw)
    obtain ⟨p⟩ := readOrigin raw
    have distinct := p.not_center centerNames nonempty
    have small : (support p.before ∩ pinNames ps).card ≤ 1 := by
      rw [centerNames]
      exact linear.2 _ p.listed center listed distinct
    have count := p.count linear raw
    have short := base_width _ r used
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (show r.length = 2 by omega)
    refine ⟨a,b,rfl,?_⟩
    intro equal
    have size := support_length_of_residual linear raw
    simp [support,equal] at size
  · intro r hr s hs different
    have keptR : r ∈ f.restrictList ps := (List.mem_filter.mp hr).1
    have keptS : s ∈ f.restrictList ps := (List.mem_filter.mp hs).1
    have neR : r ≠ [] := fun eq => noEmpty (eq ▸ keptR)
    have neS : s ≠ [] := fun eq => noEmpty (eq ▸ keptS)
    obtain ⟨p⟩ := readOrigin keptR
    obtain ⟨q⟩ := readOrigin keptS
    obtain ⟨a,ap,ac⟩ := p.anchor linear keptR (base_width _ r hr)
    obtain ⟨b,bq,bc⟩ := q.anchor linear keptS (base_width _ s hs)
    have pq := p.disagree q different
    apply Finset.disjoint_left.mpr
    intro x xr xs
    obtain ⟨xp,outside⟩ := p.live xr
    obtain ⟨xq,_⟩ := q.live xs
    have ab : a ≠ b := by
      intro eq
      have clash := common_eq (linear.2 _ p.listed _ q.listed pq) xp xq ap (eq.symm ▸ bq)
      exact outside (clash.symm ▸ ac)
    have bad := triangle _ p.listed _ q.listed center listed
      pq (q.not_center centerNames neS) (p.not_center centerNames neR).symm
      x (Finset.mem_inter.mpr ⟨xp,xq⟩)
      b (Finset.mem_inter.mpr ⟨bq,centerNames ▸ bc⟩)
      a (Finset.mem_inter.mpr ⟨centerNames ▸ ac,ap⟩)
    rcases bad with xb | ba | ax
    · exact outside (xb.symm ▸ bc)
    · exact ab ba.symm
    · exact outside (ax ▸ ac)

theorem central_frame_menus {f : CNF Nat} (linear : HornPair.LinearThree f)
    {ps : Clause Nat} (shape : MatchingFrame.Shape (base (f.restrictList ps))) :
    Menus (wideRows (f.restrictList ps)) (MatchingFrame.classOf (base (f.restrictList ps))) := by
  let g := f.restrictList ps
  let cls := MatchingFrame.classOf (base g)
  constructor
  · intro r hr
    obtain ⟨used,large⟩ := List.mem_filter.mp hr
    have upper := LinearTwoPinMinimum.residual_at_most_three linear used
    have size := support_length_of_residual linear used
    have low : 2 < r.length := of_decide_eq_true large
    omega
  · intro r hr
    obtain ⟨used,large⟩ := List.mem_filter.mp hr
    have low : 2 < r.length := of_decide_eq_true large
    have noDup : (r.map Prod.fst).Nodup := by
      apply Twin.BinaryConsequences.nodup_of_full_card
      rw [List.length_map]
      exact support_length_of_residual linear used
    have distinct := List.Nodup.of_map Prod.fst noDup
    apply (List.nodup_map_iff_inj_on distinct).mpr
    intro a ha b hb same
    apply (List.nodup_map_iff_inj_on distinct).mp noDup _ ha _ hb
    change cls a.1 = cls b.1 at same
    rcases (MatchingFrame.classOf_exact shape a.1 b.1).mp same with eq | ⟨q,hq,aq,bq⟩
    · exact eq
    · have short := base_width g q hq
      have unequal : r ≠ q := fun eq => (Nat.not_le_of_gt low) (eq.symm ▸ short)
      have fromFrame : q ∈ g := (List.mem_filter.mp hq).1
      obtain ⟨p⟩ := readOrigin used
      obtain ⟨s⟩ := readOrigin fromFrame
      have ar := support_mem.mpr ⟨a,ha,rfl⟩
      have br := support_mem.mpr ⟨b,hb,rfl⟩
      exact common_eq (linear.2 _ p.listed _ s.listed (p.disagree s unequal))
        (p.live ar).1 (s.live aq).1 (p.live br).1 (s.live bq).1

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.UnitDenial

