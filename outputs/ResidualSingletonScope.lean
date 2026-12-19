import ResidualScopedComponentProjectionNative

/-! For singleton interiors, the choice of exterior scope can be solved exactly. -/
namespace CanonicalResidual.SingletonScope

open Cslib.Logic.PL Finset DistinctSupports
open TwoTerminal (Names Region Allowed localRows mem_local)
open ScopedParallelProjection (Covered inScope_iff)

def neighbors (f : CNF Nat) (v : Nat) : Names :=
  (localRows f [v]).distinctVars.filter (fun w => w != v)

def low (f : CNF Nat) (v : Nat) : Bool := decide ((neighbors f v).length ≤ 2)

def pool (f : CNF Nat) : Names := f.distinctVars.filter (low f)

def pick (ready : Names) (r : Clause Nat) : Option Nat := ready.find? (fun v => CommonPivot.touches v r)

def removed (f : CNF Nat) : Names :=
  (f.filter (fun r => decide (2 < r.length))).filterMap (pick (pool f))

def scope (f : CNF Nat) : Names := f.distinctVars.filter (fun v => !(removed f).contains v)

def Clean (f : CNF Nat) : Prop := ∀ r ∈ f, (r.map Prod.fst).Nodup

def Criterion (f : CNF Nat) : Prop :=
  ∀ r ∈ f, 2 < r.length → ∃ v ∈ support r, low f v = true

theorem neighbors_mem {f : CNF Nat} {v w : Nat} :
    w ∈ neighbors f v ↔ w ≠ v ∧ ∃ r ∈ f, v ∈ support r ∧ w ∈ support r := by
  simp only [neighbors,List.mem_filter,bne_iff_ne,CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨⟨r,hr,b,hl⟩,ne⟩
    obtain ⟨orig,l,hl',vOn⟩ := mem_local.mp hr
    exact ⟨ne,r,orig,support_mem.mpr ⟨l,hl',List.mem_singleton.mp vOn⟩,
      support_mem.mpr ⟨(w,b),hl,rfl⟩⟩
  · rintro ⟨ne,r,hr,vOn,wOn⟩
    obtain ⟨l,hl,eq⟩ := support_mem.mp vOn
    obtain ⟨⟨u,b⟩,lit,same⟩ := support_mem.mp wOn
    change u = w at same
    subst u
    exact ⟨⟨r,mem_local.mpr ⟨hr,l,hl,List.mem_singleton.mpr eq⟩,b,lit⟩,ne⟩

private theorem neighbor_live {f : CNF Nat} {v w : Nat} (h : w ∈ neighbors f v) : w ∈ f.distinctVars := by
  obtain ⟨_,r,hr,_,support⟩ := neighbors_mem.mp h
  obtain ⟨⟨u,b⟩,hl,eq⟩ := support_mem.mp support
  change u = w at eq
  subst u
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

private theorem live_of_support {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {v : Nat}
    (hv : v ∈ support r) : v ∈ f.distinctVars := by
  obtain ⟨⟨u,b⟩,hl,eq⟩ := support_mem.mp hv
  change u = v at eq
  subst u
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

theorem pick_spec {f : CNF Nat} {r : Clause Nat} {v : Nat} (h : pick (pool f) r = some v) :
    (v ∈ f.distinctVars ∧ low f v = true) ∧ v ∈ support r := by
  have found := List.mem_of_find?_eq_some h
  have touches := List.find?_some (p := fun w => CommonPivot.touches w r) h
  exact ⟨List.mem_filter.mp found,support_mem.mpr ((CommonPivot.touches_iff ..).mp touches)⟩

private theorem pick_congr (ready : Names) {r q : Clause Nat} (eq : support r = support q) :
    pick ready r = pick ready q := by
  apply List.find?_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  rw [CommonPivot.touches_iff,CommonPivot.touches_iff,← support_mem,← support_mem,eq]

private theorem pick_exists {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    (h : ∃ v ∈ support r, low f v = true) : ∃ v, pick (pool f) r = some v := by
  obtain ⟨v,hv,good⟩ := h
  have available : v ∈ pool f := List.mem_filter.mpr ⟨live_of_support hr hv,good⟩
  cases got : pick (pool f) r with
  | none => exact ((List.find?_eq_none.mp got v available)
    ((CommonPivot.touches_iff ..).mpr (support_mem.mp hv))).elim
  | some w => exact ⟨w,rfl⟩

private theorem removed_spec {f : CNF Nat} {v : Nat} (hv : v ∈ removed f) :
    ∃ r ∈ f, 2 < r.length ∧ pick (pool f) r = some v := by
  obtain ⟨r,hr,chosen⟩ := List.mem_filterMap.mp hv
  obtain ⟨inF,wide⟩ := List.mem_filter.mp hr
  exact ⟨r,inF,of_decide_eq_true wide,chosen⟩

private theorem neighborhood_eq {f : CNF Nat} (good : Clean f) {v : Nat} {r : Clause Nat}
    (hr : r ∈ f) (wide : 2 < r.length) (hv : v ∈ support r) (small : low f v = true) :
    support r = insert v (neighbors f v).toFinset := by
  have sub : support r ⊆ insert v (neighbors f v).toFinset := by
    intro w hw
    by_cases same : w = v
    · exact Finset.mem_insert.mpr (.inl same)
    · exact Finset.mem_insert.mpr (.inr (List.mem_toFinset.mpr (neighbors_mem.mpr ⟨same,r,hr,hv,hw⟩)))
  have nonC : 2 < (support r).card := by
    simpa only [support,List.toFinset_card_of_nodup (good r hr),List.length_map] using wide
  have maxN := (Finset.card_insert_le v (neighbors f v).toFinset).trans
    (Nat.add_le_add_right ((List.toFinset_card_le _).trans (of_decide_eq_true small)) 1)
  exact Finset.eq_of_subset_of_card_le sub (by omega)

theorem removed_independent {f : CNF Nat} (clean : Clean f) {v w : Nat}
    (hv : v ∈ removed f) (hw : w ∈ removed f) (different : v ≠ w) {r : Clause Nat}
    (hr : r ∈ f) (left : v ∈ support r) (right : w ∈ support r) : False := by
  obtain ⟨q,hq,qWide,vPick⟩ := removed_spec hv
  obtain ⟨s,hs,sWide,wPick⟩ := removed_spec hw
  obtain ⟨⟨_,vLow⟩,vIn⟩ := pick_spec vPick
  obtain ⟨⟨_,wLow⟩,wIn⟩ := pick_spec wPick
  have wNeighbor := neighbors_mem.mpr ⟨different.symm,r,hr,left,right⟩
  have wq : w ∈ support q := by
    rw [neighborhood_eq clean hq qWide vIn vLow]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr wNeighbor)
  have same : support q = support s :=
    (neighborhood_eq clean hq qWide wq wLow).trans (neighborhood_eq clean hs sWide wIn wLow).symm
  exact different (Option.some.inj (vPick.symm.trans ((pick_congr (pool f) same).trans wPick)))

private theorem neighbors_two {f : CNF Nat} (clean : Clean f) {r : Clause Nat} (hr : r ∈ f)
    (wide : 2 < r.length) {v : Nat} (inRow : v ∈ support r) (small : low f v = true) :
    ∃ x y, neighbors f v = [x,y] := by
  have size : 2 < (support r).card := by
    simpa only [support,List.toFinset_card_of_nodup (clean r hr),List.length_map] using wide
  have bound := Finset.card_insert_le v (neighbors f v).toFinset
  rw [← neighborhood_eq clean hr wide inRow small] at bound
  have card := List.toFinset_card_le (neighbors f v)
  have upper : (neighbors f v).length ≤ 2 := of_decide_eq_true small
  exact List.length_eq_two.mp (by omega)

theorem inferred_covers {f : CNF Nat} (clean : Clean f) (condition : Criterion f) :
    Covered 1 (f,scope f) := by
  intro r hr wide
  obtain ⟨v,chosen⟩ := pick_exists hr (condition r hr wide)
  obtain ⟨⟨vLive,small⟩,vIn⟩ := pick_spec chosen
  obtain ⟨x,y,two⟩ := neighbors_two clean hr wide vIn small
  have vSelected : v ∈ removed f :=
    List.mem_filterMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true wide⟩,chosen⟩
  have nd : (neighbors f v).Nodup := (CNF.nodup_distinctVars _).filter _
  have apart : x ≠ y := by simpa [two] using nd
  have xN : x ∈ neighbors f v := by simp [two]
  have yN : y ∈ neighbors f v := by simp [two]
  have keep {w : Nat} (nat : w ∈ neighbors f v) : w ∈ scope f := by
    have off : w ∉ removed f := by
      intro h
      obtain ⟨ne,q,hq,h1,h2⟩ := neighbors_mem.mp nat
      exact removed_independent clean vSelected h ne.symm hq h1 h2
    exact List.mem_filter.mpr ⟨neighbor_live nat,by simpa using off⟩
  refine ⟨((x,y),[v]),neighbor_live xN,neighbor_live yN,?_ ,?_ ,?_⟩
  · exact inScope_iff.mpr ⟨keep xN,keep yN,fun w hw => by
      intro h
      have off : w ∉ removed f := by simpa using (List.mem_filter.mp h).2
      exact off ((List.mem_singleton.mp hw).symm ▸ vSelected)⟩
  · refine ⟨apart,fun eq => (neighbors_mem.mp xN).1 (List.mem_singleton.mp eq),
      fun eq => (neighbors_mem.mp yN).1 (List.mem_singleton.mp eq),by simp,?_,by simp,?_⟩
    · exact fun w hw => (List.mem_singleton.mp hw).symm ▸ vLive
    · intro q hq l hl
      obtain ⟨hqF,m,hm,hit⟩ := mem_local.mp hq
      by_cases eq : l.1 = v
      · exact .inl (List.mem_singleton.mpr eq)
      · have neigh : l.1 ∈ neighbors f v := neighbors_mem.mpr ⟨eq,q,hqF,
          support_mem.mpr ⟨m,hm,List.mem_singleton.mp hit⟩,support_mem.mpr ⟨l,hl,rfl⟩⟩
        exact .inr (by simpa [two] using neigh)
  · obtain ⟨l,hl,eq⟩ := support_mem.mp vIn
    exact ⟨l,hl,List.mem_singleton.mpr eq⟩

theorem criterion_of_covered {f : CNF Nat} {ports : Names} (covered : Covered 1 (f,ports)) :
    Criterion f := by
  intro r hr wide
  obtain ⟨q,_,_,_,ok,l,hl,hit⟩ := covered r hr wide
  let v := l.1
  have narrow : q.2.length ≤ 1 := ok.2.2.2.2.2.1
  have single : q.2 = [v] := by
    have positive := List.length_pos_of_mem hit
    obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp (show q.2.length = 1 by omega)
    have same : v = x := List.mem_singleton.mp (eq ▸ hit)
    simpa only [same] using eq
  have subset : neighbors f v ⊆ [q.1.1,q.1.2] := by
    intro w hw
    obtain ⟨diff,s,hs,vS,wS⟩ := neighbors_mem.mp hw
    obtain ⟨m,hm,eq⟩ := support_mem.mp vS
    obtain ⟨t,ht,name⟩ := support_mem.mp wS
    have near : s ∈ localRows f q.2 := mem_local.mpr ⟨hs,m,hm,by simp [single,eq]⟩
    have index := (ok.2.2.2.2.2.2 s near t ht).resolve_left (fun h =>
      diff (by simpa [single,name] using h))
    simpa [name] using index
  have nd : (neighbors f v).Nodup := (CNF.nodup_distinctVars _).filter _
  exact ⟨v,support_mem.mpr ⟨l,hl,rfl⟩,decide_eq_true (nd.length_le_of_subset subset)⟩

theorem scope_exists_iff {f : CNF Nat} (clean : Clean f) :
    (∃ ports : Names, Covered 1 (f,ports)) ↔ Criterion f :=
  ⟨fun ⟨_,ok⟩ => criterion_of_covered ok,fun h => ⟨scope f,inferred_covers clean h⟩⟩

end CanonicalResidual.SingletonScope
