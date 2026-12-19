import ResidualWidePairMatchingFrameEntry
import ResidualScopeGuardStarQuietFrame

/-! Components of a quiet binary frame are single clauses or touching
pairs. Name classes can include a free name as a singleton. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit letters letters_mem)
open OneRowAbsorption (seed_model_iff)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.QuietFrame
  (Layout Touch Separated IsUnit extend_base)

set_option maxHeartbeats 1950000

def Near (r s : Clause Nat) : Prop := r = s ∨ Touch r s

theorem near_symm {r s : Clause Nat} (h : Near r s) : Near s r :=
  h.elim (fun eq => .inl eq.symm) (fun meets => .inr meets.symm)

theorem near_trans {g : CNF Nat} (layout : Layout g) {r s t : Clause Nat}
    (hr : r ∈ base g) (hs : s ∈ base g) (ht : t ∈ base g) (rs : Near r s) (st : Near s t) :
    Near r t := by
  rcases rs with rfl | left
  · exact st
  rcases st with rfl | right
  · exact .inr left
  by_cases same : s = r
  · exact .inr (same ▸ right)
  by_cases eq : s = t
  · exact .inr (eq ▸ left)
  exact .inl (layout.partner s hs r hr t ht same eq left.symm right)

def Related (g : CNF Nat) (v w : Nat) : Prop :=
  v = w ∨ ∃ r ∈ base g,∃ s ∈ base g,Near r s ∧ v ∈ support r ∧ w ∈ support s

theorem related_symm {g : CNF Nat} {v w : Nat} (h : Related g v w) : Related g w v := by
  rcases h with eq | ⟨r,hr,s,hs,near,vr,ws⟩
  · exact .inl eq.symm
  · exact .inr ⟨s,hs,r,hr,near_symm near,ws,vr⟩

theorem related_trans {g : CNF Nat} (layout : Layout g) {u v w : Nat}
    (uv : Related g u v) (vw : Related g v w) : Related g u w := by
  rcases uv with rfl | ⟨r,hr,s,hs,near,ur,vs⟩
  · exact vw
  rcases vw with rfl | ⟨t,ht,p,hp,near',vt,wp⟩
  · exact .inr ⟨r,hr,s,hs,near,ur,vs⟩
  have middle : Near s t := .inr ⟨v,vs,vt⟩
  exact .inr ⟨r,hr,p,hp,near_trans layout hr ht hp (near_trans layout hr hs ht near middle) near',ur,wp⟩

private theorem exists_related (g : CNF Nat) (v : Nat) : ∃ w,Related g v w :=
  ⟨v,.inl rfl⟩

noncomputable def classOf (g : CNF Nat) (v : Nat) : Nat :=
  open Classical in Nat.find (exists_related g v)

private theorem class_in (g : CNF Nat) (v : Nat) : Related g v (classOf g v) := by
  classical
  unfold classOf
  exact Nat.find_spec (exists_related g v)

private theorem class_le {g : CNF Nat} {v w : Nat} (h : Related g v w) : classOf g v ≤ w := by
  classical
  unfold classOf
  exact Nat.find_min' (exists_related g v) h

theorem classOf_exact {g : CNF Nat} (layout : Layout g) (v w : Nat) :
    classOf g v = classOf g w ↔ Related g v w := by
  constructor
  · intro eq
    exact related_trans layout (class_in g v) (related_symm (eq ▸ class_in g w))
  · intro h
    exact Nat.le_antisymm (class_le (related_trans layout h (class_in g w)))
      (class_le (related_trans layout (related_symm h) (class_in g v)))

theorem covered_component {g : CNF Nat} (layout : Layout g) {r : Clause Nat}
    (hr : r ∈ base g) {x : Nat} (hx : x ∈ support r) :
    ∃ s ∈ base g, Near r s ∧
      (∀ v,Related g x v ↔ v ∈ support r ∪ support s) ∧
      ∀ t ∈ base g, (∃ v ∈ support t,Related g x v) → t = r ∨ t = s := by
  classical
  have choose : ∃ s ∈ base g,Near r s ∧ ∀ t ∈ base g,Near r t → t = r ∨ t = s := by
    by_cases extra : ∃ s ∈ base g,r ≠ s ∧ Touch r s
    · obtain ⟨s,hs,diff,near⟩ := extra
      refine ⟨s,hs,.inr near,fun t ht reaches => ?_⟩
      by_cases same : r = t
      · exact .inl same.symm
      · exact .inr (layout.partner r hr s hs t ht diff same near (reaches.resolve_left same)).symm
    · exact ⟨r,hr,.inl rfl,fun t ht near => .inl (by
        by_contra different
        exact extra ⟨t,ht,(Ne.symm different),near.resolve_left (Ne.symm different)⟩)⟩
  obtain ⟨s,hs,rs,includes⟩ := choose
  have linked (t : Clause Nat) (ht : t ∈ base g) {v : Nat} (vt : v ∈ support t)
      (near : Related g x v) : Near r t := by
    rcases near with rfl | ⟨p,hp,q,hq,pq,xp,vq⟩
    · exact .inr ⟨x,hx,vt⟩
    · exact near_trans layout hr hq ht (near_trans layout hr hp hq (.inr ⟨x,hx,xp⟩) pq)
        (.inr ⟨v,vq,vt⟩)
  refine ⟨s,hs,rs,fun v => ?_,fun t ht ⟨v,vt,same⟩ => includes t ht (linked t ht vt same)⟩
  constructor
  · intro near
    rcases near with rfl | ⟨p,hp,q,hq,pq,xp,vq⟩
    · exact Finset.mem_union.mpr (.inl hx)
    · have link := near_trans layout hr hp hq (.inr ⟨x,hx,xp⟩) pq
      rcases includes q hq link with rfl | rfl
      · exact Finset.mem_union.mpr (.inl vq)
      · exact Finset.mem_union.mpr (.inr vq)
  · intro here
    rcases Finset.mem_union.mp here with vr | vs
    · exact .inr ⟨r,hr,r,hr,.inl rfl,hx,vr⟩
    · exact .inr ⟨r,hr,s,hs,rs,hx,vs⟩

theorem wide_menus_of_layout {g : CNF Nat} (layout : Layout g)
    (width : ∀ r ∈ g,r.length ≤ 3) : Menus (wideRows g) (classOf g) := by
  have literalNames (r : Clause Nat) (used : r ∈ g) : (r.map Prod.fst).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    rw [List.length_map]
    exact (layout.arity r used).symm
  constructor
  · intro r hr
    obtain ⟨inG,wide⟩ := List.mem_filter.mp hr
    have big : 2 < r.length := of_decide_eq_true wide
    have maxThree := width r inG
    omega
  · intro r hr
    obtain ⟨inG,wide⟩ := List.mem_filter.mp hr
    have big : 2 < r.length := of_decide_eq_true wide
    have unique := literalNames r inG
    apply (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mpr
    intro a ha b hb same
    apply (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique _ ha _ hb
    have ab := (classOf_exact layout a.1 b.1).mp same
    rcases ab with eq | ⟨p,hp,q,hq,near,ap,bq⟩
    · exact eq
    · exact layout.separated r inG big p hp q hq near
        a.1 (Finset.mem_inter.mpr ⟨ap,support_mem.mpr ⟨a,ha,rfl⟩⟩)
        b.1 (Finset.mem_inter.mpr ⟨bq,support_mem.mpr ⟨b,hb,rfl⟩⟩)

def UnitFree (g : CNF Nat) : Prop := ∀ v,¬ IsUnit g v

theorem base_model {g : CNF Nat} (layout : Layout g) : (base g).Satisfiable := by
  obtain ⟨a,model,_⟩ := extend_base layout ∅ (by simp [Separated]) (by simp) (fun _ => false)
  exact ⟨a,model⟩

theorem base_two_distinct_names {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    {r : Clause Nat} (hr : r ∈ base g) : ∃ x y : Lit,r = [x,y] ∧ x.1 ≠ y.1 := by
  have positive : 0 < r.length := by
    rw [layout.arity r (List.mem_filter.mp hr).1]
    exact Finset.card_pos.mpr (layout.nonempty r hr)
  have short := base_width g r hr
  have notOne : r.length ≠ 1 := by
    intro eq
    obtain ⟨⟨v,b⟩,rfl⟩ := List.length_eq_one_iff.mp eq
    exact noUnit v ⟨b,hr⟩
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp (show r.length = 2 by omega)
  have n : 2 = (support [x,y]).card := layout.arity _ (List.mem_filter.mp hr).1
  refine ⟨x,y,rfl,?_⟩
  intro eq
  simp [support,eq] at n

theorem seed_diagonal {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    (l : Lit) (used : l ∈ letters (wideRows g)) : (l,l) ∈ (prepare g).2.2 := by
  have spaced : Separated g {l.1} := by
    intro r hr s hs near x hx y hy
    exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2).trans
      (Finset.mem_singleton.mp (Finset.mem_inter.mp hy).2).symm
  obtain ⟨a,model,agrees⟩ := extend_base layout {l.1} spaced (fun v _ => noUnit v) (fun _ => l.2)
  have yes := agrees l.1 (by simp)
  exact seed_model_iff.mpr ⟨used,used,a,model,yes,yes⟩

theorem seed_cross_class {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    (l : Lit) (left : l ∈ letters (wideRows g)) (r : Lit) (right : r ∈ letters (wideRows g))
    (different : classOf g l.1 ≠ classOf g r.1) : (l,r) ∈ (prepare g).2.2 := by
  let pins : Finset Nat := {l.1,r.1}
  have spaced : Separated g pins := by
    intro p hp q hq near x hx y hy
    have reach : Related g x y := .inr ⟨p,hp,q,hq,near,(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩
    have sx : x = l.1 ∨ x = r.1 := by simpa [pins] using (Finset.mem_inter.mp hx).2
    have sy : y = l.1 ∨ y = r.1 := by simpa [pins] using (Finset.mem_inter.mp hy).2
    rcases sx with rfl | rfl <;> rcases sy with rfl | rfl
    · rfl
    · exact (different ((classOf_exact layout _ _).mpr reach)).elim
    · exact (different ((classOf_exact layout _ _).mpr (related_symm reach))).elim
    · rfl
  have naming : r.1 ≠ l.1 := fun eq => different (congrArg (classOf g) eq.symm)
  let set (v : Nat) : Bool := if v = l.1 then l.2 else r.2
  obtain ⟨a,model,agrees⟩ := extend_base layout pins spaced (fun v _ => noUnit v) set
  exact seed_model_iff.mpr ⟨left,right,a,model,by simpa [set] using agrees l.1 (by simp [pins]),
    by simpa [set,naming] using agrees r.1 (by simp [pins])⟩

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

