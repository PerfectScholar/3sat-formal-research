import ResidualNAEQuadraticCliquePairBandOrientation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Recover

set_option maxHeartbeats 2100000

private theorem pad_clean (e : Energy) : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _

attribute [local irreducible] pad

def frameFor (f : Nat → Nat) (e : Energy) (r : Nat) : Frame :=
  let es := (relabel f (pad e)).2
  let k := scale es
  proposal k es (lockCandidates k es) (edge (f (anchor r)) (f (mate r)))

def payload (f : Nat → Nat) (e : Energy) : Energy :=
  relabel (fun u => f (anchor (u+16))) (Budget.normalize e)

theorem frame_scale (f : Nat → Nat) (e : Energy) (r : Nat) :
    (frameFor f e r).1 = magnitude (Budget.normalize e).2 := by
  change scale (relabel f (pad e)).2 = _
  have eq : scale (relabel f (pad e)).2 = scale (pad e).2 := by
    simp only [scale,relabel,List.map_map,Function.comp_def]
  exact eq.trans (scale_pad e)

theorem renamed_pair_injective {f : Nat → Nat} (inj : Function.Injective f) (b : Bool) :
    Function.Injective (fun u => renamedPair f u b) := by
  intro u v eq
  have first : f (point u b) = f (point v b) := congrArg Prod.fst eq
  exact (point_owner u b).symm.trans ((congrArg (fun x : Nat => x/2) (inj first)).trans (point_owner v b))

private theorem oriented_key (es : List Coupling) (pivot p : Key) :
    edge (align es pivot p).1 (align es pivot p).2 = edge p.1 p.2 := by
  unfold align
  split
  · exact edge_swap _ _
  · rfl

private theorem oriented_nodup {es : List Coupling} (clean : Fixed.Canonical es) (k : Int) (pivot : Key) :
    ((lockCandidates k es).map (align es pivot)).Nodup := by
  have sub : List.Sublist (lockCandidates k es) (es.map Prod.fst) := List.filter_sublist.map _
  have uniq := clean.1.sublist sub
  have sorted (p : Key) (used : p ∈ lockCandidates k es) : edge p.1 p.2 = p := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (sub.subset used)
    simp [edge,(clean.2 r hr).1.le]
  apply uniq.map_on
  intro p hp q hq eq
  have kEq := congrArg (fun z : Key => edge z.1 z.2) eq
  rw [oriented_key,oriented_key,sorted p hp,sorted q hq] at kEq
  exact kEq

theorem frame_pairs_perm {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) :
    (frameFor f e r).2.1.Perm ((owners (Budget.normalize e).2).map (fun u => renamedPair f u (edgeFlip f r))) := by
  have a : (frameFor f e r).2.1.Nodup :=
    oriented_nodup (relabel_canonical inj (pad_clean e)) _ _
  have b := (owners_nodup (Budget.normalize e).2).map (renamed_pair_injective inj (edgeFlip f r))
  apply (List.perm_ext_iff_of_nodup a b).mpr
  intro p
  have mem : p ∈ (frameFor f e r).2.1 ↔
      ∃ u ∈ owners (Budget.normalize e).2, p = renamedPair f u (edgeFlip f r) :=
    (proposal_from_outside inj e hr outside).2.1 p
  rw [mem,List.mem_map]
  exact exists_congr (fun _ => and_congr Iff.rfl eq_comm)

theorem frame_band_perm {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) :
    let f' := frameFor f e r
    (f'.2.1.filter f'.2.2.contains).Perm
      (((owners (Budget.normalize e).2).filter signBand).map (fun u => renamedPair f u (edgeFlip f r))) := by
  let f' := frameFor f e r
  let ns := owners (Budget.normalize e).2
  let code := fun u => renamedPair f u (edgeFlip f r)
  change (f'.2.1.filter f'.2.2.contains).Perm ((ns.filter signBand).map code)
  have full := frame_pairs_perm inj e hr outside
  have a := ((full.nodup_iff).mpr ((owners_nodup _).map (renamed_pair_injective inj _))).filter f'.2.2.contains
  have b : ((ns.filter signBand).map code).Nodup :=
    ((owners_nodup (Budget.normalize e).2).filter signBand).map (renamed_pair_injective inj (edgeFlip f r))
  have data := (proposal_from_outside inj e hr outside).2
  apply (List.perm_ext_iff_of_nodup a b).mpr
  intro p
  rw [List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨_,sign⟩
    obtain ⟨u,inNs,band,eq⟩ := (data.2 p).mp (List.contains_iff_mem.mp sign)
    exact ⟨u,List.mem_filter.mpr ⟨inNs,band⟩,eq.symm⟩
  · rintro ⟨u,seen,rfl⟩
    obtain ⟨inNs,band⟩ := List.mem_filter.mp seen
    exact ⟨(data.1 _).mpr ⟨u,inNs,rfl⟩,List.contains_iff_mem.mpr ((data.2 _).mpr ⟨u,inNs,band,rfl⟩)⟩

private theorem endpoints_injective_layout {f : Nat → Nat} (inj : Function.Injective f)
    {ns : List Nat} (nd : ns.Nodup) (b : Bool) :
    (endpoints (ns.map (fun u => renamedPair f u b))).Nodup := by
  have two (u : Nat) : f (point u b) ≠ f (point u (!b)) := by
    intro h
    cases b
    · exact anchor_ne_mate u u (inj h)
    · exact mate_ne_anchor u u (inj h)
  simp only [endpoints,List.flatMap_map,renamedPair]
  apply List.nodup_flatMap.mpr
  refine ⟨fun u _ => by simp [two u],?_⟩
  apply List.Pairwise.imp_of_mem _ nd
  intro u v _ _ off
  apply List.disjoint_left.mpr
  intro x left right
  have owner {w : Nat} (seen : x ∈ [f (point w b),f (point w (!b))]) :
      ∃ z, f z = x ∧ z/2 = w := by
    rcases (show x = f (point w b) ∨ x = f (point w (!b)) by simpa using seen) with h | h
    · exact ⟨_,h.symm,point_owner w b⟩
    · exact ⟨_,h.symm,point_owner w (!b)⟩
  obtain ⟨a,ha,ao⟩ := owner left
  obtain ⟨z,hz,zo⟩ := owner right
  exact off (ao.symm.trans ((congrArg (· / 2) (inj (ha.trans hz.symm))).trans zo))

theorem frame_check_relabel {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) :
    frameCheck (frameFor f e r) = true := by
  let f' := frameFor f e r
  let es := (Budget.normalize e).2
  let vs := endpoints f'.2.1
  have pos : 0 < f'.1 := (frame_scale f e r).symm ▸ magnitude_positive es
  have bandLen : ((owners es).filter signBand).length = 8 := by
    have no : ((liveNames es).map (· + 16)).filter signBand = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x used test
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp used
      simp [signBand] at test
    rw [owners,List.filter_append,no,List.append_nil]
    decide
  have small : (f'.2.1.filter f'.2.2.contains).length ≤ 8 := by
    rw [(frame_band_perm inj e hr outside).length_eq,List.length_map,bandLen]
  have same := (frame_pairs_perm inj e hr outside).flatMap_right (fun p => [p.1,p.2])
  have clean : vs.Nodup := same.nodup_iff.mpr (endpoints_injective_layout inj (owners_nodup es) (edgeFlip f r))
  have count : vs.length = vs.eraseDups.length := congrArg List.length (List.eraseDups_eq_self.mpr clean).symm
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true pos,beq_iff_eq.mpr count⟩,decide_eq_true small⟩

theorem payload_canonical {f : Nat → Nat} (inj : Function.Injective f) (e : Energy) :
    Fixed.Canonical (payload f e).2 := by
  apply relabel_canonical _ (Fixed.normalize_canonical e)
  intro u v eq
  have same := anchor_eq_anchor.mp (inj eq)
  omega

private theorem payload_no_mate {f : Nat → Nat} (inj : Function.Injective f) (e : Energy) (u : Nat) :
    f (mate u) ∉ liveNames (payload f e).2 := by
  intro live
  obtain ⟨r,hr,side⟩ := Iteration.live_hit.mp live
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  change f (mate u) = (edge _ _).1 ∨ f (mate u) = (edge _ _).2 at side
  unfold edge at side
  split at side <;> rcases side with h | h <;> exact mate_ne_anchor _ _ (inj h)

theorem payload_carried {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) :
    carriersCheck (frameFor f e r).2.1 (payload f e).2 = true := by
  let ps := (frameFor f e r).2.1
  let rows := (payload f e).2
  let b := edgeFlip f r
  have owns (u : Nat) (live : u ∈ liveNames (Budget.normalize e).2) :
      u+16 ∈ owners (Budget.normalize e).2 :=
    List.mem_append_right _ (List.mem_map_of_mem live)
  have kept (u : Nat) (live : u ∈ liveNames (Budget.normalize e).2)
      (after : f (anchor (u+16)) ∈ liveNames rows) :
      f (anchor (u+16)) ∈ ps.map (keeper rows) := by
    let p := renamedPair f (u+16) b
    have used : p ∈ ps := ((proposal_from_outside inj e hr outside).2.1 _).mpr ⟨u+16,owns u live,rfl⟩
    have pick (t : Bool) : keeper rows (renamedPair f (u+16) t) = f (anchor (u+16)) := by
      cases t
      · simp [keeper,renamedPair,point,show f (mate (u+16)) ∉ liveNames rows from payload_no_mate inj e _]
      · simp [keeper,renamedPair,point,after]
    exact List.mem_map.mpr ⟨p,used,pick b⟩
  apply List.all_eq_true.mpr
  intro w used
  have one : w.1.1 ∈ liveNames rows := Iteration.live_hit.mpr ⟨w,used,.inl rfl⟩
  have two : w.1.2 ∈ liveNames rows := Iteration.live_hit.mpr ⟨w,used,.inr rfl⟩
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  have su : s.1.1 ∈ liveNames (Budget.normalize e).2 := Iteration.live_hit.mpr ⟨s,hs,.inl rfl⟩
  have sv : s.1.2 ∈ liveNames (Budget.normalize e).2 := Iteration.live_hit.mpr ⟨s,hs,.inr rfl⟩
  change (ps.map (keeper rows)).contains (edge _ _).1 && (ps.map (keeper rows)).contains (edge _ _).2
  change (edge _ _).1 ∈ liveNames rows at one
  change (edge _ _).2 ∈ liveNames rows at two
  unfold edge at one two ⊢
  split at one
  · rename_i test
    simp only [test,ite_true] at two ⊢
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (kept _ su one),
      List.contains_iff_mem.mpr (kept _ sv two)⟩
  · rename_i test
    simp only [test,ite_false] at two ⊢
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (kept _ sv one),
      List.contains_iff_mem.mpr (kept _ su two)⟩

#print axioms frame_pairs_perm
#print axioms frame_band_perm
#print axioms frame_check_relabel
#print axioms payload_canonical
#print axioms payload_carried

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
