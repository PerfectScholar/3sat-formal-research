import ResidualJointBoundaryUnateFourPrivateEntry

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits

open Cslib.Logic.PL

set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

def packetScope (p : Packet) : Finset Nat := ((join p).map Prod.fst).toFinset

theorem mem_board_scope {ps : Catalog} {s : Finset Nat} :
    s ∈ sets (normalized (board ps)) ↔ ∃ p ∈ ps, packetScope p = s := by
  rw [normalized_sets]
  constructor
  · rintro ⟨r,hr,same⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ⟨p,hp,same⟩
  · rintro ⟨p,hp,same⟩
    exact ⟨_,List.mem_map_of_mem hp,same⟩

private theorem scope_occurs {p : Packet} {v : Nat} :
    v ∈ packetScope p ↔ ∃ l ∈ join p,l.1 = v := by
  simp only [packetScope,List.mem_toFinset,List.mem_map]

private theorem mem_neighborhood {ns : List Nat} {ps : Catalog} {p : Packet} :
    p ∈ neighborhood ns ps ↔ p ∈ ps ∧ ∃ v ∈ packetScope p,v ∈ ns := by
  simp only [neighborhood,List.mem_filter,IncidenceAutarky.touch,List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨listed,l,here,on⟩
    exact ⟨listed,l.1,scope_occurs.mpr ⟨l,here,rfl⟩,on⟩
  · rintro ⟨listed,v,here,on⟩
    obtain ⟨l,used,rfl⟩ := scope_occurs.mp here
    exact ⟨listed,l,used,on⟩

private theorem scope_in_boundary {ps : Catalog} {p : Packet} {v : Nat} (seen : p ∈ ps)
    (used : v ∈ packetScope p) : v ∈ boundary ps := by
  obtain ⟨l,hl,rfl⟩ := scope_occurs.mp used
  exact CNF.mem_vars.mpr ⟨join p,List.mem_map_of_mem seen,l.2,hl⟩

theorem rectangle_paths {ps : Catalog} {l r : Board}
    (factorization : Factor (sets (normalized (board ps))) l r)
    {p q : Packet} (hp : p ∈ ps) (hq : q ∈ ps) :
    ∃ middle ∈ ps, ∃ x ∈ packetScope p, ∃ y ∈ packetScope q,
      x ∈ packetScope middle ∧ y ∈ packetScope middle := by
  have pSeen : packetScope p ∈ product l r :=
    factorization.2.2.2 ▸ mem_board_scope.mpr ⟨p,hp,rfl⟩
  have qSeen : packetScope q ∈ product l r :=
    factorization.2.2.2 ▸ mem_board_scope.mpr ⟨q,hq,rfl⟩
  obtain ⟨leftP,hasL,rightP,_,pEq⟩ := mem_product.mp pSeen
  obtain ⟨leftQ,_,rightQ,hasR,qEq⟩ := mem_product.mp qSeen
  have mixed : leftP ∪ rightQ ∈ sets (normalized (board ps)) :=
    factorization.2.2.2.symm ▸ mem_product.mpr ⟨leftP,hasL,rightQ,hasR,rfl⟩
  obtain ⟨middle,hm,midEq⟩ := mem_board_scope.mp mixed
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [factorization.1 leftP hasL]; decide)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [factorization.2.1 rightQ hasR]; decide)
  exact ⟨middle,hm,x,pEq ▸ Finset.mem_union_left rightP hx,y,qEq ▸ Finset.mem_union_right leftQ hy,
    midEq.symm ▸ Finset.mem_union_left rightQ hx,midEq.symm ▸ Finset.mem_union_right leftP hy⟩

theorem reaches_rectangle {ps group : Catalog}
    (sub : group ⊆ ps) (rectangle : HasFactor (sets (normalized (board group))))
    {p q : Packet} (hp : p ∈ group) (hq : q ∈ group) : q ∈ around ps p := by
  obtain ⟨l,r,fact⟩ := rectangle
  obtain ⟨middle,hm,x,hx,y,hy,near,far⟩ := rectangle_paths fact hp hq
  have first : middle ∈ neighborhood ((join p).map Prod.fst) ps :=
    mem_neighborhood.mpr ⟨sub hm,x,near,List.mem_toFinset.mp hx⟩
  exact mem_neighborhood.mpr ⟨sub hq,y,hy,scope_in_boundary first far⟩

theorem around_rectangle {ps : Catalog} (rectangle : HasFactor (sets (normalized (board ps))))
    {p : Packet} (hp : p ∈ ps) : around ps p = ps := by
  unfold around neighborhood
  apply List.filter_eq_self.mpr
  intro q hq
  exact (List.mem_filter.mp (reaches_rectangle (fun _ h => h) rectangle hp hq)).2

theorem identifies_separated_rectangle {ps group : Catalog}
    (sub : group ⊆ ps) (rectangle : HasFactor (sets (normalized (board group))))
    (separated : ∀ s ∈ group,∀ q ∈ ps,q ∉ group → Disjoint (packetScope s) (packetScope q))
    {p q : Packet} (hp : p ∈ group) : q ∈ around ps p ↔ q ∈ group := by
  refine ⟨?_,reaches_rectangle sub rectangle hp⟩
  intro accepted
  obtain ⟨qHere,v,vIn,vSeen⟩ := mem_neighborhood.mp accepted
  obtain ⟨row,rowHere,b,literal⟩ := CNF.mem_vars.mp vSeen
  obtain ⟨mid,midHere,rfl⟩ := List.mem_map.mp rowHere
  obtain ⟨midListed,x,midX,pX⟩ := mem_neighborhood.mp midHere
  have midGroup : mid ∈ group := by
    by_contra off
    exact Finset.disjoint_left.mp (separated p hp mid midListed off) (List.mem_toFinset.mpr pX) midX
  by_contra off
  exact Finset.disjoint_left.mp (separated mid midGroup q qHere off)
    (scope_occurs.mpr ⟨(v,b),literal,rfl⟩) vIn

theorem compile_at_accepts {f : CNF Nat} (x : Nat) (ready : gate f.flatten (normalized f) = true)
    (rectangle : HasFactor (sets (normalized f))) : (compileAt x f).isSome = true := by
  have live : normalized f ≠ [] := by
    rw [gate,Bool.and_eq_true,Bool.and_eq_true] at ready
    simpa using ready.1.2
  have accepted := discover_complete (CNF.nodup_distinctVars f) (normalized_canonical f) live rectangle
  change (if gate f.flatten (normalized f) then
    (discover (normalized f)).map (emitAt x f.flatten) else none).isSome = true
  rwa [ite_eq_left ready,Option.isSome_map]

theorem reduce_rectangular (f : CNF Nat)
    (count : 2 ≤ (isolated (catalog f)).length)
    (ready : gate (board (isolated (catalog f))).flatten (normalized (board (isolated (catalog f)))) = true)
    (rectangle : HasFactor (sets (normalized (board (isolated (catalog f)))))) :
    (reduce f).isSome = true := by
  let ps := isolated (catalog f)
  have nonempty : ps ≠ [] := by
    intro no
    change 2 ≤ ps.length at count
    rw [no] at count
    simp at count
  have listed : ps.headD default ∈ ps := by cases h : ps <;> simp_all
  have hit : (attempt (f,ps) (ps.headD default)).isSome = true := by
    change (spliceBoard f (around ps (ps.headD default))).isSome = true
    rw [around_rectangle rectangle listed,spliceBoard,ite_eq_left count,Option.isSome_map]
    exact compile_at_accepts _ ready rectangle
  cases result : reduce f with
  | none =>
    change ps.findSome? (attempt (f,ps)) = none at result
    rw [List.findSome?_eq_none_iff] at result
    rw [result _ listed] at hit
    contradiction
  | some g => rfl

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits
