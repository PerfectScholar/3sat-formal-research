import ResidualScopeGuardStarTriangleFreePadding

/-! A positive witness bit at each literal occurrence needs only a one-way link. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding

open Cslib.Logic.PL
open DistinctSupports (support support_mem support_triple)
open Padding (Gadget Shape freshName pad)
open LinearEncoding (Indexed original)

abbrev Site := Indexed × Nat

def slots (p : Indexed) : List Site := (List.range 3).map (p, ·)

def sites (f : CNF Nat) : List Site := f.zipIdx.flatMap slots

def key (s : Site) : Nat := 3*s.1.2+s.2

def copy (s : Site) : Nat := 4*key s+1

def reads (s : Site) : Literal Nat := LinearEncoding.read s.1 s.2

def guard (g : Gadget) (s : Site) : Literal Nat := (freshName g (key s) g.port.1,g.port.2)

def core (p : Indexed) : Clause Nat :=
  [(copy (p,0),true),(copy (p,1),true),(copy (p,2),true)]

def link (g : Gadget) (s : Site) : Clause Nat :=
  [(copy s,false),(original (reads s).1,(reads s).2),guard g s]

def skeleton (g : Gadget) (f : CNF Nat) : CNF Nat :=
  f.zipIdx.map core ++ (sites f).map (link g)

def encode (g : Gadget) (f : CNF Nat) : CNF Nat :=
  skeleton g f ++ (sites f).flatMap (fun s => pad g (key s))

theorem site_mem {f : CNF Nat} {s : Site} : s ∈ sites f ↔ s.1 ∈ f.zipIdx ∧ s.2 < 3 := by
  constructor
  · intro used
    obtain ⟨p,hp,more⟩ := List.mem_flatMap.mp used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp more
    exact ⟨hp,List.mem_range.mp hj⟩
  · rintro ⟨hp,hj⟩
    exact List.mem_flatMap.mpr ⟨s.1,hp,List.mem_map_of_mem (List.mem_range.mpr hj)⟩

private theorem site_key {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (eq : key s = key t) : s = t := by
  obtain ⟨sp,sk⟩ := site_mem.mp hs
  obtain ⟨tp,tk⟩ := site_mem.mp ht
  unfold key at eq
  exact Prod.ext (LinearEncoding.same_index sp tp (by omega)) (by omega)

private theorem sites_nodup (f : CNF Nat) : (sites f).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    exact List.nodup_range.map (fun _ _ eq => congrArg Prod.snd eq)
  · apply (List.pairwise_map.mp (List.nodup_zipIdx_map_snd f)).imp
    intro p q ne
    change List.Disjoint (slots p) (slots q)
    rw [List.disjoint_left]
    intro s hs ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨k,_,eq⟩ := List.mem_map.mp ht
    exact ne (congrArg (fun s : Site => s.1.2) eq.symm)

private theorem copy_ne_original (s : Site) (v : Nat) : copy s ≠ original v := by
  unfold copy original
  omega

private theorem copy_ne_guard (g : Gadget) (s t : Site) : copy s ≠ (guard g t).1 := by
  unfold copy guard freshName
  omega

private theorem original_ne_guard (g : Gadget) (s : Site) (v : Nat) : original v ≠ (guard g s).1 := by
  unfold original guard freshName
  omega

private theorem copy_key {s t : Site} (eq : copy s = copy t) : key s = key t := by
  unfold copy at eq
  omega

private theorem core_names (p : Indexed) {v : Nat} (seen : v ∈ support (core p)) :
    ∃ j < 3, v = copy (p,j) := by
  simp only [core,support_triple,Finset.mem_insert,Finset.mem_singleton] at seen
  rcases seen with h | h | h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

private theorem support_link (g : Gadget) (s : Site) :
    support (link g s) = {copy s,original (reads s).1,(guard g s).1} := by
  cases hp : guard g s with
  | mk w b => simp [link,hp,support_triple]

private theorem link_names {g : Gadget} {s : Site} {v : Nat} (seen : v ∈ support (link g s)) :
    v = copy s ∨ v = original (reads s).1 ∨ v = (guard g s).1 := by
  simpa only [support_link,Finset.mem_insert,Finset.mem_singleton] using seen

private theorem core_core {f : CNF Nat} {p q : Indexed} (hp : p ∈ f.zipIdx) (hq : q ∈ f.zipIdx)
    (diff : core p ≠ core q) {v : Nat} (left : v ∈ support (core p)) (right : v ∈ support (core q)) : False := by
  obtain ⟨j,hj,one⟩ := core_names p left
  obtain ⟨k,hk,two⟩ := core_names q right
  have same := site_key (site_mem.mpr ⟨hp,hj⟩) (site_mem.mpr ⟨hq,hk⟩) (copy_key (one.symm.trans two))
  exact diff (congrArg (fun s : Site => core s.1) same)

private theorem core_link {g : Gadget} {f : CNF Nat} {p : Indexed} {s : Site}
    (hp : p ∈ f.zipIdx) (hs : s ∈ sites f) {v : Nat} (left : v ∈ support (core p))
    (right : v ∈ support (link g s)) : s.1 = p ∧ v = copy s := by
  obtain ⟨j,hj,eq⟩ := core_names p left
  rcases link_names right with atCopy | atOrig | atGuard
  · exact ⟨(congrArg Prod.fst (site_key (site_mem.mpr ⟨hp,hj⟩) hs (copy_key (eq.symm.trans atCopy)))).symm,atCopy⟩
  · exact (copy_ne_original _ _ (eq.symm.trans atOrig)).elim
  · exact (copy_ne_guard g _ _ (eq.symm.trans atGuard)).elim

private theorem link_link {g : Gadget} {f : CNF Nat} {s t : Site}
    (hs : s ∈ sites f) (ht : t ∈ sites f) (apart : link g s ≠ link g t)
    {v : Nat} (left : v ∈ support (link g s)) (right : v ∈ support (link g t)) :
    v = original (reads s).1 ∧ v = original (reads t).1 := by
  have diffKey : key s ≠ key t := fun eq => apart (congrArg (link g) (site_key hs ht eq))
  rcases link_names left with a | a | a <;> rcases link_names right with b | b | b
  · exact (diffKey (copy_key (a.symm.trans b))).elim
  · exact (copy_ne_original _ _ (a.symm.trans b)).elim
  · exact (copy_ne_guard g _ _ (a.symm.trans b)).elim
  · exact (copy_ne_original _ _ (b.symm.trans a)).elim
  · exact ⟨a,b⟩
  · exact (original_ne_guard g _ _ (a.symm.trans b)).elim
  · exact (copy_ne_guard g _ _ (b.symm.trans a)).elim
  · exact (original_ne_guard g _ _ (b.symm.trans a)).elim
  · exact (diffKey ((Padding.freshName_eq g.portBound g.portBound (a.symm.trans b)).1)).elim

private theorem core_shape (p : Indexed) : (core p).length = 3 ∧ (support (core p)).card = 3 := by
  have neq (j k : Nat) (d : j ≠ k) : copy (p,j) ≠ copy (p,k) := by
    intro eq
    have same := copy_key eq
    change 3*p.2+j = 3*p.2+k at same
    exact d (by omega)
  simp [core,support_triple,Finset.card_insert_of_notMem,neq 0 1 (by decide),neq 0 2 (by decide),
    neq 1 2 (by decide)]

private theorem link_shape (g : Gadget) (s : Site) : (link g s).length = 3 ∧ (support (link g s)).card = 3 := by
  refine ⟨rfl,?_⟩
  have ne1 := copy_ne_original s (reads s).1
  have ne2 := copy_ne_guard g s s
  have ne3 := original_ne_guard g s (reads s).1
  simp [support_link,Finset.card_insert_of_notMem,ne1,ne2,ne3]

private theorem skeleton_mem {g : Gadget} {f : CNF Nat} {r : Clause Nat} (hr : r ∈ skeleton g f) :
    (∃ p ∈ f.zipIdx, r = core p) ∨ (∃ s ∈ sites f, r = link g s) := by
  rcases List.mem_append.mp hr with first | second
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp first
    exact .inl ⟨p,hp,rfl⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp second
    exact .inr ⟨s,hs,rfl⟩

theorem skeleton_linear (g : Gadget) (f : CNF Nat) : HornPair.LinearThree (skeleton g f) := by
  constructor
  · intro r hr
    rcases skeleton_mem hr with ⟨p,_,rfl⟩ | ⟨s,_,rfl⟩
    · exact core_shape p
    · exact link_shape g s
  · intro r hr q hq apart
    rcases skeleton_mem hr with ⟨p,hp,rfl⟩ | ⟨s,hs,rfl⟩ <;>
      rcases skeleton_mem hq with ⟨p',hp',rfl⟩ | ⟨s',hs',rfl⟩
    · apply Padding.singleton_cap 0
      intro v hv
      obtain ⟨left,right⟩ := Finset.mem_inter.mp hv
      exact (core_core hp hp' apart left right).elim
    · exact Padding.singleton_cap (copy s') fun _ hv =>
        (core_link hp hs' (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).2
    · exact Padding.singleton_cap (copy s) fun _ hv =>
        (core_link hp' hs (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1).2
    · exact Padding.singleton_cap (original (reads s).1) fun _ hv =>
        (link_link hs hs' apart (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).1

theorem reads_get {p : Indexed} {j : Nat} (below : j < p.1.length) :
    reads (p,j) = p.1[j] := by
  simp [reads,LinearEncoding.read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem below]

private theorem readings_distinct (p : Indexed) (shape : p.1.IsExactThreeDistinct)
    {j k : Nat} (hj : j < 3) (hk : k < 3) (eq : (reads (p,j)).1 = (reads (p,k)).1) : j = k := by
  have a : j < p.1.length := shape.1 ▸ hj
  have b : k < p.1.length := shape.1 ▸ hk
  have a' : j < (p.1.map Prod.fst).length := by simpa using a
  have b' : k < (p.1.map Prod.fst).length := by simpa using b
  apply (shape.2.getElem_inj_iff (hi := a') (hj := b')).mp
  simpa only [List.getElem_map,← reads_get a,← reads_get b] using eq

private theorem two_links_and_core {g : Gadget} {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {p : Indexed} {s t : Site} (hp : p ∈ f.zipIdx) (hs : s ∈ sites f) (ht : t ∈ sites f)
    (apart : link g s ≠ link g t) {x y z : Nat}
    (one : x ∈ support (core p) ∩ support (link g s))
    (two : y ∈ support (link g s) ∩ support (link g t))
    (three : z ∈ support (link g t) ∩ support (core p)) : False := by
  have sp := (core_link hp hs (Finset.mem_inter.mp one).1 (Finset.mem_inter.mp one).2).1
  have tp := (core_link hp ht (Finset.mem_inter.mp three).2 (Finset.mem_inter.mp three).1).1
  have originals := link_link hs ht apart (Finset.mem_inter.mp two).1 (Finset.mem_inter.mp two).2
  have sameName : (reads (p,s.2)).1 = (reads (p,t.2)).1 := by
    have same := originals.1.symm.trans originals.2
    unfold original at same
    have eq : (reads s).1 = (reads t).1 := by omega
    rw [show (p,s.2) = s from Prod.ext sp.symm rfl,show (p,t.2) = t from Prod.ext tp.symm rfl]
    exact eq
  have sameSlot := readings_distinct p (shape _ (List.fst_mem_of_mem_zipIdx hp))
    (site_mem.mp hs).2 (site_mem.mp ht).2 sameName
  exact apart (congrArg (link g) (Prod.ext (sp.trans tp.symm) sameSlot))

theorem skeleton_no_triangle {g : Gadget} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    NoTriangle (skeleton g f) := by
  intro r hr s hs t ht rs st tr x hx y hy z hz
  rcases skeleton_mem hr with ⟨p,hp,rfl⟩ | ⟨a,ha,rfl⟩ <;>
    rcases skeleton_mem hs with ⟨q,hq,rfl⟩ | ⟨b,hb,rfl⟩ <;>
    rcases skeleton_mem ht with ⟨d,hd,rfl⟩ | ⟨c,hc,rfl⟩
  · exact (core_core hp hq rs (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2).elim
  · exact (core_core hp hq rs (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2).elim
  · exact (core_core hd hp tr (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2).elim
  · exact (two_links_and_core shape hp hb hc st hx hy hz).elim
  · exact (core_core hq hd st (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2).elim
  · exact (two_links_and_core shape hq hc ha tr hy hz hx).elim
  · exact (two_links_and_core shape hd ha hb rs hz hx hy).elim
  · have f := link_link ha hb rs (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    have l := link_link hc ha tr (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    exact .inr (.inr (l.2.trans f.1.symm))

theorem skeleton_pad {g : Gadget} {f : CNF Nat} {s : Site} {r q : Clause Nat}
    (hr : r ∈ skeleton g f) (hq : q ∈ pad g (key s)) {v : Nat}
    (hit : v ∈ support r ∩ support q) : v = (guard g s).1 := by
  obtain ⟨left,right⟩ := Finset.mem_inter.mp hit
  obtain ⟨t,cap,place⟩ := Padding.pad_names hq right
  rcases skeleton_mem hr with ⟨p,_,rfl⟩ | ⟨a,_,rfl⟩
  · obtain ⟨j,_,eq⟩ := core_names p left
    have impossible := eq.symm.trans place
    unfold copy freshName at impossible
    omega
  · rcases link_names left with atCopy | atOrig | atPort
    · have impossible := atCopy.symm.trans place
      unfold copy freshName at impossible
      omega
    · have impossible := atOrig.symm.trans place
      unfold original freshName at impossible
      omega
    · have same := Padding.freshName_eq g.portBound cap (atPort.symm.trans place)
      exact place.trans (congrArg (freshName g (key s)) same.2.symm)

private theorem with_pads {g : Gadget} {f : CNF Nat} (shape : Shape (skeleton g f))
    (ss : List Site) (sub : ss ⊆ sites f) (distinct : ss.Nodup) :
    Shape (skeleton g f ++ ss.flatMap (fun s => pad g (key s))) := by
  induction ss with
  | nil => simpa using shape
  | cons s tail ih =>
    have older := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp distinct).2
    have append := older.append (Padding.pad_shape g (key s)) (guard g s).1 (by
      intro r hr q hq v hit
      rcases List.mem_append.mp hr with first | outside
      · exact skeleton_pad first hq hit
      · obtain ⟨t,ht,rListed⟩ := List.mem_flatMap.mp outside
        obtain ⟨a,ha,eqA⟩ := Padding.pad_names rListed (Finset.mem_inter.mp hit).1
        obtain ⟨b,hb,eqB⟩ := Padding.pad_names hq (Finset.mem_inter.mp hit).2
        have same := site_key (sub (List.mem_cons_of_mem _ ht)) (sub List.mem_cons_self)
          (Padding.freshName_eq ha hb (eqA.symm.trans eqB)).1
        exact ((List.nodup_cons.mp distinct).1 (same ▸ ht)).elim)
    apply append.subset
    intro r hr
    simpa only [List.flatMap_cons,List.mem_append,or_assoc,or_left_comm,or_comm] using hr

theorem encode_shape (g : Gadget) {f : CNF Nat} (shape : f.IsExactThreeDistinct) : Shape (encode g f) :=
  with_pads ⟨skeleton_linear g f,skeleton_no_triangle shape⟩ (sites f) (fun _ h => h) (sites_nodup f)

theorem encode_nonempty (g : Gadget) {f : CNF Nat} (live : f ≠ []) : encode g f ≠ [] := by
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil live
  simp [encode,skeleton,List.zipIdx_cons]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
