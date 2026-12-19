import ResidualScopeGuardStarTriangleFreeSharedPads

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

open Cslib.Logic.PL
open Padding (Gadget Shape freshName pad)
open LinearEncoding (Indexed original)
open DistinctSupports (support support_triple)

/-- Each colour class is a matching between source clauses and source names. -/
def Proper (f : CNF Nat) (paint : Site → Nat) : Prop :=
  ∀ s ∈ sites f, ∀ t ∈ sites f, s ≠ t → paint s = paint t →
    s.1 ≠ t.1 ∧ (reads s).1 ≠ (reads t).1

def frame (g : Gadget) (paint : Site → Nat) (f : CNF Nat) : CNF Nat :=
  f.zipIdx.map core ++ (sites f).map (sharedLink g paint)

private theorem copy_inj {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (eq : copy s = copy t) : s = t := by
  obtain ⟨sp,sk⟩ := site_mem.mp hs
  obtain ⟨tp,tk⟩ := site_mem.mp ht
  unfold copy key at eq
  exact Prod.ext (LinearEncoding.same_index sp tp (by omega)) (by omega)

private theorem copy_source_ne (s : Site) (v : Nat) : copy s ≠ original v := by
  unfold copy original
  omega

private theorem copy_port_ne (g : Gadget) (s : Site) (c : Nat) : copy s ≠ (sharedPort g c).1 := by
  change copy s ≠ freshName g c g.port.1
  unfold copy freshName
  omega

private theorem source_port_ne (g : Gadget) (v c : Nat) : original v ≠ (sharedPort g c).1 := by
  change original v ≠ freshName g c g.port.1
  unfold original freshName
  omega

private theorem core_read (p : Indexed) {v : Nat} (used : v ∈ support (core p)) :
    ∃ j < 3,v = copy (p,j) := by
  simp only [core,support_triple,Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩

theorem support_sharedLink (g : Gadget) (paint : Site → Nat) (s : Site) :
    support (sharedLink g paint s) = {copy s, original (reads s).1,(sharedPort g (paint s)).1} := by
  simp [sharedLink,baseLink,sharedPort,support_triple]

private theorem link_read {g : Gadget} {paint : Site → Nat} {s : Site} {v : Nat}
    (used : v ∈ support (sharedLink g paint s)) :
    v = copy s ∨ v = original (reads s).1 ∨ v = (sharedPort g (paint s)).1 := by
  simpa only [support_sharedLink,Finset.mem_insert,Finset.mem_singleton] using used

private theorem core_disjoint {f : CNF Nat} {p q : Indexed} (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx)
    (diff : core p ≠ core q) {v : Nat} (left : v ∈ support (core p)) (right : v ∈ support (core q)) :
    False := by
  obtain ⟨j,hj,one⟩ := core_read p left
  obtain ⟨k,hk,two⟩ := core_read q right
  have eq := copy_inj (site_mem.mpr ⟨hp,hj⟩) (site_mem.mpr ⟨hq,hk⟩) (one.symm.trans two)
  exact diff (congrArg (fun s : Site => core s.1) eq)

private theorem core_meet_link {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    {p : Indexed} {s : Site} (hp : p ∈ f.zipIdx) (hs : s ∈ sites f)
    {v : Nat} (left : v ∈ support (core p)) (right : v ∈ support (sharedLink g paint s)) :
    s.1 = p ∧ v = copy s := by
  obtain ⟨j,hj,eq⟩ := core_read p left
  rcases link_read right with h | h | h
  · exact ⟨(congrArg Prod.fst (copy_inj (site_mem.mpr ⟨hp,hj⟩) hs (eq.symm.trans h))).symm,h⟩
  · exact (copy_source_ne _ _ (eq.symm.trans h)).elim
  · exact (copy_port_ne _ _ _ (eq.symm.trans h)).elim

private theorem links_meet {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {s t : Site}
    (hs : s ∈ sites f) (ht : t ∈ sites f) (diff : sharedLink g paint s ≠ sharedLink g paint t)
    {v : Nat} (left : v ∈ support (sharedLink g paint s))
    (right : v ∈ support (sharedLink g paint t)) :
    (v = original (reads s).1 ∧ v = original (reads t).1) ∨
    (v = (sharedPort g (paint s)).1 ∧ v = (sharedPort g (paint t)).1) := by
  rcases link_read left with a | a | a <;> rcases link_read right with b | b | b
  · exact (diff (congrArg (sharedLink g paint) (copy_inj hs ht (a.symm.trans b)))).elim
  · exact (copy_source_ne _ _ (a.symm.trans b)).elim
  · exact (copy_port_ne _ _ _ (a.symm.trans b)).elim
  · exact (copy_source_ne _ _ (b.symm.trans a)).elim
  · exact .inl ⟨a,b⟩
  · exact (source_port_ne _ _ _ (a.symm.trans b)).elim
  · exact (copy_port_ne _ _ _ (b.symm.trans a)).elim
  · exact (source_port_ne _ _ _ (b.symm.trans a)).elim
  · exact .inr ⟨a,b⟩

private theorem port_eq_colour {g : Gadget} {c d : Nat}
    (eq : (sharedPort g c).1 = (sharedPort g d).1) : c = d :=
  (Padding.freshName_eq g.portBound g.portBound eq).1

private theorem source_eq {s t : Site} (eq : original (reads s).1 = original (reads t).1) :
    (reads s).1 = (reads t).1 := by
  unfold original at eq
  omega

private theorem frame_mem {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ frame g paint f) :
    (∃ p ∈ f.zipIdx,r = core p) ∨ (∃ s ∈ sites f,r = sharedLink g paint s) := by
  simpa only [frame,List.mem_append,List.mem_map,eq_comm] using used

private theorem frame_linear {g : Gadget} {paint : Site → Nat} {f : CNF Nat} (good : Proper f paint) :
    HornPair.LinearThree (frame g paint f) := by
  constructor
  · intro r hr
    rcases frame_mem hr with ⟨p,hp,rfl⟩ | ⟨s,hs,rfl⟩
    · exact (skeleton_linear g f).1 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
    · refine ⟨rfl,?_⟩
      simp [support_sharedLink,Finset.card_insert_of_notMem,copy_source_ne,copy_port_ne,source_port_ne]
  · intro r hr q hq apart
    rcases frame_mem hr with ⟨p,hp,rfl⟩ | ⟨s,hs,rfl⟩ <;>
      rcases frame_mem hq with ⟨p',hp',rfl⟩ | ⟨t,ht,rfl⟩
    · exact Padding.singleton_cap 0 fun _ hv =>
        (core_disjoint hp hp' apart (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).elim
    · exact Padding.singleton_cap (copy t) fun _ hv =>
        (core_meet_link hp ht (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).2
    · exact Padding.singleton_cap (copy s) fun _ hv =>
        (core_meet_link hp' hs (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).2
    · have diff : s ≠ t := fun e => apart (congrArg (sharedLink g paint) e)
      by_cases colours : paint s = paint t
      · apply Padding.singleton_cap (sharedPort g (paint s)).1
        intro v hv
        rcases links_meet hs ht apart (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2 with a | a
        · exact ((good s hs t ht diff colours).2 (source_eq (a.1.symm.trans a.2))).elim
        · exact a.1
      · apply Padding.singleton_cap (original (reads s).1)
        intro v hv
        rcases links_meet hs ht apart (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2 with a | a
        · exact a.1
        · exact (colours (port_eq_colour (a.1.symm.trans a.2))).elim

private theorem distinct_read_in_core {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f) (eq : s.1 = t.1)
    (same : (reads s).1 = (reads t).1) : s = t := by
  obtain ⟨⟨p,j⟩,⟨q,k⟩⟩ := s,t
  change p = q at eq
  subst q
  have data := shape p.1 (List.fst_mem_of_mem_zipIdx (site_mem.mp hs).1)
  have jb : j < p.1.length := data.1 ▸ (site_mem.mp hs).2
  have kb : k < p.1.length := data.1 ▸ (site_mem.mp ht).2
  have jb' : j < (p.1.map Prod.fst).length := by simpa using jb
  have kb' : k < (p.1.map Prod.fst).length := by simpa using kb
  have slots : j = k := (data.2.getElem_inj_iff (hi := jb') (hj := kb')).mp (by
    simpa only [List.getElem_map,← reads_get jb,← reads_get kb] using same)
  exact Prod.ext rfl slots

private theorem one_core_two_links {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (good : Proper f paint)
    {p : Indexed} {s t : Site} (hp : p ∈ f.zipIdx) (hs : s ∈ sites f) (ht : t ∈ sites f)
    (apart : sharedLink g paint s ≠ sharedLink g paint t) {x y z : Nat}
    (left : x ∈ support (core p) ∩ support (sharedLink g paint s))
    (mid : y ∈ support (sharedLink g paint s) ∩ support (sharedLink g paint t))
    (right : z ∈ support (sharedLink g paint t) ∩ support (core p)) : False := by
  have cores := (core_meet_link hp hs (Finset.mem_inter.mp left).1 (Finset.mem_inter.mp left).2).1.trans
    (core_meet_link hp ht (Finset.mem_inter.mp right).2 (Finset.mem_inter.mp right).1).1.symm
  have diff : s ≠ t := fun e => apart (congrArg (sharedLink g paint) e)
  rcases links_meet hs ht apart (Finset.mem_inter.mp mid).1 (Finset.mem_inter.mp mid).2 with h | h
  · exact diff (distinct_read_in_core shape hs ht cores (source_eq (h.1.symm.trans h.2)))
  · exact (good s hs t ht diff (port_eq_colour (h.1.symm.trans h.2))).1 cores

private theorem frame_noTriangle {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (good : Proper f paint) : NoTriangle (frame g paint f) := by
  intro r hr s hs t ht rs st tr x hx y hy z hz
  rcases frame_mem hr with ⟨p,hp,rfl⟩ | ⟨a,ha,rfl⟩ <;>
    rcases frame_mem hs with ⟨q,hq,rfl⟩ | ⟨b,hb,rfl⟩ <;>
    rcases frame_mem ht with ⟨d,hd,rfl⟩ | ⟨c,hc,rfl⟩
  · exact (core_disjoint hp hq rs (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2).elim
  · exact (core_disjoint hp hq rs (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2).elim
  · exact (core_disjoint hd hp tr (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2).elim
  · exact (one_core_two_links shape good hp hb hc st hx hy hz).elim
  · exact (core_disjoint hq hd st (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2).elim
  · exact (one_core_two_links shape good hq hc ha tr hy hz hx).elim
  · exact (one_core_two_links shape good hd ha hb rs hz hx hy).elim
  · rcases links_meet ha hb rs (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2 with ab | ab <;>
      rcases links_meet hb hc st (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2 with bc | bc <;>
      rcases links_meet hc ha tr (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2 with ca | ca <;>
      first
      | exact .inl (ab.2.trans bc.1.symm)
      | exact .inr (.inl (bc.2.trans ca.1.symm))
      | exact .inr (.inr (ca.2.trans ab.1.symm))

private theorem frame_pad_meet {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {c v : Nat}
    {r q : Clause Nat} (hr : r ∈ frame g paint f) (hq : q ∈ pad g c)
    (meet : v ∈ support r ∩ support q) : v = (sharedPort g c).1 := by
  obtain ⟨left,right⟩ := Finset.mem_inter.mp meet
  obtain ⟨t,cap,place⟩ := Padding.pad_names hq right
  rcases frame_mem hr with ⟨p,_,rfl⟩ | ⟨s,_,rfl⟩
  · obtain ⟨j,_,eq⟩ := core_read p left
    have impossible := eq.symm.trans place
    unfold copy freshName at impossible
    omega
  · rcases link_read left with h | h | h
    · have impossible := h.symm.trans place
      unfold copy freshName at impossible
      omega
    · have impossible := h.symm.trans place
      unfold original freshName at impossible
      omega
    · have same := Padding.freshName_eq g.portBound cap (h.symm.trans place)
      exact place.trans (congrArg (freshName g c) same.2.symm)

private theorem shape_assemble {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    (shape : Shape (frame g paint f)) {cs : List Nat} (nd : cs.Nodup) :
    Shape (assemble g paint f cs) := by
  change Shape (frame g paint f ++ cs.flatMap (pad g))
  induction cs with
  | nil => simpa using shape
  | cons c cs ih =>
    have parts := List.nodup_cons.mp nd
    have added := (ih parts.2).append (Padding.pad_shape g c) (sharedPort g c).1 (by
      intro r hr q hq v meet
      rcases List.mem_append.mp hr with inside | outside
      · exact frame_pad_meet inside hq meet
      · obtain ⟨d,hd,used⟩ := List.mem_flatMap.mp outside
        obtain ⟨a,ha,ea⟩ := Padding.pad_names used (Finset.mem_inter.mp meet).1
        obtain ⟨b,hb,eb⟩ := Padding.pad_names hq (Finset.mem_inter.mp meet).2
        have eq := (Padding.freshName_eq ha hb (ea.symm.trans eb)).1
        exact (parts.1 (eq ▸ hd)).elim)
    apply added.subset
    intro r hr
    simpa only [List.flatMap_cons,List.mem_append,or_assoc,or_left_comm,or_comm] using hr

theorem encode_shape {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (good : Proper f paint) : Shape (encode g paint f) :=
  shape_assemble ⟨frame_linear good,frame_noTriangle shape good⟩ (List.nodup_dedup _)


private theorem core_name_mem (p : Indexed) {j : Nat} (h : j < 3) : copy (p,j) ∈ support (core p) := by
  interval_cases j <;> simp [core,support_triple]

theorem proper_of_shape {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    (shape : Shape (encode g paint f)) : Proper f paint := by
  intro s hs t ht apart colour
  let r := sharedLink g paint s
  let q := sharedLink g paint t
  let p := core s.1
  let u := original (reads s).1
  let v := (sharedPort g (paint s)).1
  have portEq : (sharedPort g (paint t)).1 = v := by simp [v,colour]
  have rq : r ≠ q := by
    intro eq
    apply apart (copy_inj hs ht _)
    exact congrArg (fun c : Clause Nat => (c.headD (0,false)).1) eq
  have pr : p ≠ r := by
    intro eq
    have clash : true = false := congrArg (fun c : Clause Nat => (c.headD (0,false)).2) eq
    cases clash
  have qp : q ≠ p := by
    intro eq
    have clash : false = true := congrArg (fun c : Clause Nat => (c.headD (0,false)).2) eq
    cases clash
  have r_in : r ∈ encode g paint f :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs))
  have q_in : q ∈ encode g paint f :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht))
  have p_in : p ∈ encode g paint f :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (site_mem.mp hs).1))
  have port_in : v ∈ support r ∩ support q := by
    simp [r,q,support_sharedLink,v,colour]
  constructor
  · intro sameCore
    have x : copy s ∈ support p ∩ support r := by
      refine Finset.mem_inter.mpr ⟨?_,by simp [r,support_sharedLink]⟩
      exact core_name_mem s.1 (site_mem.mp hs).2
    have z : copy t ∈ support q ∩ support p := by
      refine Finset.mem_inter.mpr ⟨by simp [q,support_sharedLink],?_⟩
      change copy t ∈ support (core s.1)
      rw [sameCore]
      exact core_name_mem t.1 (site_mem.mp ht).2
    rcases shape.2 p p_in r r_in q q_in pr rq qp _ x _ port_in _ z with e | e | e
    · exact copy_port_ne g s (paint s) e
    · exact copy_port_ne g t (paint t) (e.symm.trans portEq.symm)
    · exact apart (copy_inj hs ht e.symm)
  · intro sameVar
    have source_in : u ∈ support r ∩ support q := by simp [r,q,u,support_sharedLink,sameVar]
    have both : ({u,v} : Finset Nat) ⊆ support r ∩ support q := by
      intro w hw
      rcases Finset.mem_insert.mp hw with h | h
      · exact h ▸ source_in
      · exact (Finset.mem_singleton.mp h) ▸ port_in
    have le := (Finset.card_le_card both).trans (shape.1.2 r r_in q q_in rq)
    rw [Finset.card_pair (source_port_ne g (reads s).1 (paint s))] at le
    omega

theorem shape_iff_proper {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) : Shape (encode g paint f) ↔ Proper f paint :=
  ⟨proper_of_shape,encode_shape shape⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

