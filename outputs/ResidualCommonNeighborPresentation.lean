import ResidualCommonNeighborBinary

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 20000
set_option maxHeartbeats 11500000

structure Presentation (ren : Nat ↪ Nat) (source target : Formula) : Prop where
  forward : ∀ r ∈ source, ∃ s ∈ target, (r.relabel ren).Perm s
  backward : ∀ s ∈ target, ∃ r ∈ source, (r.relabel ren).Perm s

theorem Presentation.literal_iff {ren : Nat ↪ Nat} {r s : Clause Nat}
    (order : (r.relabel ren).Perm s) {v : Nat} {b : Bool} :
    (ren v,b) ∈ s ↔ (v,b) ∈ r := by
  rw [← order.mem_iff]
  change (ren v,b) ∈ r.map (fun l => (ren l.1,l.2)) ↔ (v,b) ∈ r
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨w,t⟩,member,eq⟩
    have norm := Prod.mk.inj eq
    exact (ren.injective norm.1) ▸ (norm.2 ▸ member)
  · intro member
    exact ⟨(v,b),member,rfl⟩

theorem Presentation.pull_literal {ren : Nat ↪ Nat} {r s : Clause Nat}
    (order : (r.relabel ren).Perm s) {l : Literal Nat} (used : l ∈ s) :
    ∃ v, l.1 = ren v ∧ (v,l.2) ∈ r := by
  have image : l ∈ r.map (fun l => (ren l.1,l.2)) := order.mem_iff.mpr used
  obtain ⟨⟨w,t⟩,onRow,rfl⟩ := List.mem_map.mp image
  exact ⟨w,rfl,onRow⟩

theorem Presentation.adjacent_eq {ren : Nat ↪ Nat} {f g : Formula} (layout : Presentation ren f g)
    (u v : Nat) : adjacent g (ren u) (ren v) = adjacent f u v := by
  rw [Bool.eq_iff_iff,adjacent_iff,adjacent_iff]
  constructor
  · rintro ⟨ne,s,hs,⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨r,hr,order⟩ := layout.backward s hs
    exact ⟨fun eq => ne (congrArg ren eq),r,hr,⟨a,Presentation.literal_iff order |>.mp ha⟩,
      ⟨b,Presentation.literal_iff order |>.mp hb⟩⟩
  · rintro ⟨ne,r,hr,⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨s,hs,order⟩ := layout.forward r hr
    exact ⟨fun eq => ne (ren.injective eq),s,hs,⟨a,Presentation.literal_iff order |>.mpr ha⟩,
      ⟨b,Presentation.literal_iff order |>.mpr hb⟩⟩

theorem Presentation.active_iff {ren : Nat ↪ Nat} {f g : Formula} (layout : Presentation ren f g) {w : Nat} :
    w ∈ g.distinctVars ↔ ∃ v ∈ f.distinctVars, ren v = w := by
  simp only [CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨s,hs,b,hb⟩
    obtain ⟨r,hr,order⟩ := layout.backward s hs
    obtain ⟨v,eq,hl⟩ := Presentation.pull_literal order hb
    exact ⟨v,⟨r,hr,b,hl⟩,eq.symm⟩
  · rintro ⟨v,⟨r,hr,b,hl⟩,rfl⟩
    obtain ⟨s,hs,order⟩ := layout.forward r hr
    exact ⟨s,hs,b,(Presentation.literal_iff order).mpr hl⟩

theorem Presentation.score_eq {ren : Nat ↪ Nat} {f g : Formula} (layout : Presentation ren f g)
    (u v : Nat) : score g (ren u) (ren v) = score f u v := by
  have exactNames : (common g (ren u) (ren v)).toFinset = (common f u v).toFinset.image ren := by
    ext w
    simp only [List.mem_toFinset,common,List.mem_filter,Bool.and_eq_true,Finset.mem_image]
    constructor
    · rintro ⟨listed,au,av⟩
      obtain ⟨x,hx,rfl⟩ := layout.active_iff.mp listed
      exact ⟨x,⟨hx,(layout.adjacent_eq u x) ▸ au,(layout.adjacent_eq v x) ▸ av⟩,rfl⟩
    · rintro ⟨x,⟨hx,au,av⟩,rfl⟩
      exact ⟨layout.active_iff.mpr ⟨x,hx,rfl⟩,(layout.adjacent_eq u x).symm ▸ au,
        (layout.adjacent_eq v x).symm ▸ av⟩
  have clean (h : Formula) (a b : Nat) : (common h a b).Nodup := (CNF.nodup_distinctVars h).filter _
  rw [score,score,← List.toFinset_card_of_nodup (clean g _ _),
    ← List.toFinset_card_of_nodup (clean f _ _),exactNames,Finset.card_image_of_injective _ ren.injective]

#print axioms Presentation.adjacent_eq
#print axioms Presentation.score_eq

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
