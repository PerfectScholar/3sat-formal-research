import ResidualIncidenceNeighborhoodPadding

namespace CanonicalResidual.TwoTerminal.IncidencePadding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open NeighborhoodBatch (footprint leaving mem_leaving)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel)

set_option maxHeartbeats 1000000

theorem source_block {cap : Nat} {f : CNF Nat} {v : Nat} (active : v ∈ f.distinctVars) :
    (2*v,0) ∈ tags cap f ∧ place (2*v,0) 2 = source v := by
  constructor
  · apply ThreeBoundaryPadding.tags_mem.mpr
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem active),by change 0 < 3; decide⟩
  · simp [place,ThreeBoundaryPadding.place,ThreeBoundaryPadding.source,source]

theorem name_owner {cap : Nat} {f : CNF Nat} {x : Nat} (seen : x ∈ (pad cap f).vars) :
    ∃ t ∈ tags cap f, x ∈ scope t := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
  rcases List.mem_append.mp hr with body | extra
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp body
    obtain ⟨⟨v,bit⟩,used,eq⟩ := List.mem_map.mp hl
    have same : source v = x := congrArg Prod.fst eq
    have active : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,bit,used⟩)
    obtain ⟨tag,put⟩ := source_block (cap := cap) active
    exact ⟨(2*v,0),tag,Finset.mem_image.mpr ⟨2,by decide,put.trans same⟩⟩
  · obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp extra
    exact ⟨t,ht,row_scope used (support_mem.mpr ⟨(x,b),hl,rfl⟩)⟩

theorem scope_active {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) {x : Nat}
    (seen : x ∈ scope t) : x ∈ (pad cap f).distinctVars := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp seen
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (IncidenceCell.active (Finset.mem_range.mp hk))
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r.relabel (place t),own used (List.mem_map_of_mem hr),b,
    List.mem_map_of_mem (f := Prod.map (place t) id) hl⟩)

private theorem two_impossible {s : Finset Nat} (one : s.card ≤ 1) {x y : Nat}
    (a : x ∈ s) (b : y ∈ s) (different : x ≠ y) : False := by
  have many := Finset.one_lt_card.mpr ⟨x,a,y,b,different⟩
  omega

private theorem owns_pair {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {x y : Nat} (insideX : x ∈ scope t) (insideY : y ∈ scope t) (different : x ≠ y)
    {r : Row} (hr : r ∈ pad cap f) (atX : x ∈ support r) (atY : y ∈ support r) : r ∈ gadget t := by
  rcases List.mem_append.mp hr with body | extra
  · exact (two_impossible (body_overlap (tag_legal used) body)
      (Finset.mem_inter.mpr ⟨atX,insideX⟩) (Finset.mem_inter.mpr ⟨atY,insideY⟩) different).elim
  · obtain ⟨s,hs,inside⟩ := List.mem_flatMap.mp extra
    by_cases same : s = t
    · exact same ▸ inside
    exact (two_impossible (scope_overlap (tag_legal hs) (tag_legal used) same)
      (Finset.mem_inter.mpr ⟨row_scope inside atX,insideX⟩)
      (Finset.mem_inter.mpr ⟨row_scope inside atY,insideY⟩) different).elim

theorem owns_private {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {k : Nat} (small : k < 21) (priv : ¬ ThreeBoundaryPadding.exposed k) {r : Row}
    (hr : r ∈ pad cap f) (hit : place t k ∈ support r) : r ∈ gadget t := by
  rcases List.mem_append.mp hr with body | extra
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp body
    rw [support_relabel] at hit
    obtain ⟨v,_,same⟩ := Finset.mem_image.mp hit
    exact (private_not_source (tag_legal used) small priv v same.symm).elim
  · obtain ⟨s,hs,inside⟩ := List.mem_flatMap.mp extra
    have same := private_owner (tag_legal hs) (tag_legal used) small priv (row_scope inside hit)
    exact same ▸ inside

theorem preimage_literal {t : Tag} (legal : Legal t) {p : Clause Nat} {k : Nat} {b : Bool}
    (h : (place t k,b) ∈ p.relabel (place t)) : (k,b) ∈ p := by
  obtain ⟨⟨v,s⟩,used,eq⟩ := List.mem_map.mp h
  obtain ⟨a,c⟩ := Prod.mk.inj eq
  exact (place_inj legal a) ▸ c ▸ used

private theorem relabeled_literal {t : Tag} {p : Clause Nat} {k : Nat} {b : Bool}
    (h : (k,b) ∈ p) : (place t k,b) ∈ p.relabel (place t) :=
  List.mem_map_of_mem (f := Prod.map (place t) id) h

theorem escape_global {cap : Nat} {f : CNF Nat} {x y : Nat}
    (near : y ∈ footprint (pad cap f) x) (different : y ≠ x) :
    y ∈ leaving (pad cap f) (footprint (pad cap f) x) := by
  obtain ⟨r,hr,yb,yOn⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
  obtain ⟨hr,l,xOn,hx⟩ := mem_local.mp hr
  have lAt : l.1 = x := by simpa using hx
  have xAt : (x,l.2) ∈ r := by simpa [← lAt] using xOn
  apply mem_leaving.mpr
  rcases List.mem_append.mp hr with body | extra
  · obtain ⟨orig,origUsed,rfl⟩ := List.mem_map.mp body
    obtain ⟨⟨v,b⟩,before,eq⟩ := List.mem_map.mp yOn
    have isY : source v = y := congrArg Prod.fst eq
    have active : v ∈ f.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨orig,origUsed,b,before⟩)
    obtain ⟨ht,htY⟩ := source_block (cap := cap) active
    let t : Tag := (2*v,0)
    have yScope : y ∈ scope t := Finset.mem_image.mpr ⟨2,by decide,htY.trans isY⟩
    have xScope : x ∉ scope t := by
      intro witness
      exact two_impossible (body_overlap (tag_legal ht) (List.mem_map_of_mem origUsed))
        (Finset.mem_inter.mpr ⟨support_mem.mpr ⟨(x,l.2),xAt,rfl⟩,witness⟩)
        (Finset.mem_inter.mpr ⟨support_mem.mpr ⟨(y,yb),yOn,rfl⟩,yScope⟩) different.symm
    obtain ⟨row,rOn,⟨s,hy⟩,m,hm,priv⟩ := IncidenceCell.private_neighbor (v := 2) (by decide)
    have tY : place t 2 = y := htY.trans isY
    have zy : (y,s) ∈ row.relabel (place t) := by simpa only [tY] using relabeled_literal (t := t) hy
    refine ⟨row.relabel (place t),own ht (List.mem_map_of_mem rOn),⟨s,zy⟩,
      (place t m.1,m.2),List.mem_map_of_mem (f := Prod.map (place t) id) hm,?_⟩
    intro hit
    obtain ⟨q,hq,zb,atZ⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hit)
    obtain ⟨qOn,w,hw,wx⟩ := mem_local.mp hq
    have yCell := owns_private ht (IncidenceCell.range rOn hm) priv qOn
      (support_mem.mpr ⟨(place t m.1,zb),atZ,rfl⟩)
    have same : w.1 = x := by simpa using wx
    exact xScope (row_scope yCell (support_mem.mpr ⟨w,hw,same⟩))
  · obtain ⟨t,ht,old⟩ := List.mem_flatMap.mp extra
    obtain ⟨row,rowOn,rfl⟩ := List.mem_map.mp old
    obtain ⟨⟨u,ub⟩,hu,ux⟩ := List.mem_map.mp xAt
    obtain ⟨⟨v,vb⟩,hv,vy⟩ := List.mem_map.mp yOn
    have xEq : place t u = x := congrArg Prod.fst ux
    have yEq : place t v = y := congrArg Prod.fst vy
    have activeU := IncidenceCell.range rowOn hu
    have activeV := IncidenceCell.range rowOn hv
    have link := IncidenceCell.adjacent_exact.mpr ⟨row,rowOn,⟨ub,hu⟩,⟨vb,hv⟩⟩
    have apart : u ≠ v := fun eq => different (yEq.symm.trans (eq.symm ▸ xEq))
    obtain ⟨s,inTable,⟨bit,yLit⟩,m,hm,beyond⟩ := IncidenceCell.escapes activeU activeV link apart
    have zy : (y,bit) ∈ s.relabel (place t) := by simpa only [yEq] using relabeled_literal (t := t) yLit
    refine ⟨s.relabel (place t),own ht (List.mem_map_of_mem inTable),⟨bit,zy⟩,
      (place t m.1,m.2),List.mem_map_of_mem (f := Prod.map (place t) id) hm,?_⟩
    intro hit
    obtain ⟨q,hq,zb,atZ⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hit)
    obtain ⟨qOn,w,hw,wx⟩ := mem_local.mp hq
    have same : w.1 = x := by simpa using wx
    have insideX : x ∈ scope t := Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr activeU,xEq⟩
    have insideZ : place t m.1 ∈ scope t :=
      Finset.mem_image.mpr ⟨m.1,Finset.mem_range.mpr (IncidenceCell.range inTable hm),rfl⟩
    have different : x ≠ place t m.1 := by
      intro yes
      have eq := place_inj (tag_legal ht) (xEq.trans yes)
      have self := IncidenceCell.adjacent_exact.mpr ⟨row,rowOn,⟨ub,hu⟩,⟨ub,hu⟩⟩
      rw [← eq,self] at beyond
      contradiction
    have contained := owns_pair ht insideX insideZ different qOn
      (support_mem.mpr ⟨w,hw,same⟩) (support_mem.mpr ⟨(place t m.1,zb),atZ,rfl⟩)
    obtain ⟨q0,original,rfl⟩ := List.mem_map.mp contained
    have literalX : (place t u,w.2) ∈ q0.relabel (place t) := by
      have wEq : (place t u,w.2) = w := Prod.ext (xEq.trans same.symm) rfl
      rw [wEq]
      exact hw
    have link := IncidenceCell.adjacent_exact.mpr ⟨q0,original,⟨w.2,preimage_literal (tag_legal ht) literalX⟩,
      ⟨zb,preimage_literal (tag_legal ht) atZ⟩⟩
    rw [link] at beyond
    contradiction

theorem forced_singleton {cap : Nat} {f : CNF Nat} {x : Nat} (used : x ∈ (pad cap f).distinctVars) :
    ¬ OneTerminalBatch.Free (pad cap f) [x] := by
  obtain ⟨t,ht,here⟩ := name_owner (CNF.mem_distinctVars.mp used)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp here
  obtain ⟨p,hp,q,hq,r,s,pp,qq,apart,consistent⟩ := IncidenceCell.opposite_rows (Finset.mem_range.mp hk)
  have legal := tag_legal ht
  have layoutP : (p.relabel (place t)).Perm ((place t k,true) :: r.relabel (place t)) := pp.map _
  have layoutQ : (q.relabel (place t)).Perm ((place t k,false) :: s.relabel (place t)) := qq.map _
  apply NeighborhoodBatch.opposite_forcing_rows
    (own ht (List.mem_map_of_mem hp)) (own ht (List.mem_map_of_mem hq)) layoutP layoutQ
  · intro l hl
    change l ∈ r.map _ ++ s.map _ at hl
    rw [← List.map_append] at hl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    exact fun same => apart m hm (place_inj legal same)
  · intro l hl n hn same
    change l ∈ r.map _ ++ s.map _ at hl
    change n ∈ r.map _ ++ s.map _ at hn
    rw [← List.map_append] at hl hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact consistent m hm v hv (place_inj legal same)

theorem neighborhood_fixed (frame width cap : Nat) (f : CNF Nat) :
    NeighborhoodBatch.run width cap (pad frame f) = pad frame f :=
  NeighborhoodBatch.neighborhood_fixed_all_widths _ (fun _ _ _ hv ne => escape_global hv ne)
    (fun _ hx => forced_singleton hx) width cap

end CanonicalResidual.TwoTerminal.IncidencePadding
