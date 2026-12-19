import ResidualColourPalettePathsRelabel

namespace CanonicalResidual.ColourApexFold.PalettePaths

open SetupImage (anchor_live stem_live link_index link_names)

set_option maxHeartbeats 260000

theorem anchors_image {g h : Graph} {f : Nat → Nat} (m : AdjacencyImage g h f) :
    Listed f (anchors g) (anchors h) := by
  intro y
  simp only [anchors,List.mem_filter,List.mem_dedup,beq_iff_eq]
  constructor
  · rintro ⟨hy,degree⟩
    obtain ⟨x,hx,rfl⟩ := (m.names y).mp hy
    exact ⟨x,⟨hx,(image_degree m hx).symm.trans degree⟩,rfl⟩
  · rintro ⟨x,⟨hx,degree⟩,rfl⟩
    exact ⟨m.names.lower hx,(image_degree m hx).trans degree⟩

private theorem trio_slots {xs : List Nat} {a : Trio} (h : trio xs = some a) : xs = slots a := by
  match xs with
  | [] => simp [trio] at h
  | [a0] => simp [trio] at h
  | [a0,a1] => simp [trio] at h
  | [a0,a1,a2] => exact congrArg slots (Option.some.inj h)
  | a0 :: a1 :: a2 :: a3 :: rest => simp [trio] at h

private theorem trio_exists {xs : List Nat} (h : xs.length = 3) : ∃ a,trio xs = some a := by
  match xs with
  | [] => simp at h
  | [a0] => simp at h
  | [a0,a1] => simp at h
  | [a0,a1,a2] => exact ⟨(a0,a1,a2),rfl⟩
  | a0 :: a1 :: a2 :: a3 :: rest => simp at h

private theorem from_assembly {g : Graph} {p : Setup} (h : assemble g = some p) :
    anchors p.1 = slots p.2.1 := by
  cases found : trio (anchors g) with
  | none => simp [assemble,found] at h
  | some a =>
    have eq : (g,a,(stemFor g (slots a) a.1,stemFor g (slots a) a.2.1,stemFor g (slots a) a.2.2)) = p :=
      Option.some.inj (by simpa only [assemble,found,Option.map_some] using h)
    subst p
    exact trio_slots found

private theorem found_stem {p : Setup} {g : Graph} {f : Nat → Nat} {a : Trio}
    (img : AdjacencyImage p.1 g f) (shell : Shell p)
    (as : Listed f (slots p.2.1) (slots a)) (i : Hue) :
    stemFor g (slots a) (f (slot p.2.1 i)) = f (slot p.2.2 i) := by
  let v := slot p.2.1 i
  let s := slot p.2.2 i
  have stemMem : s ∈ slots p.2.2 := slots_full.mpr ⟨i,rfl⟩
  have disjoint : s ∉ slots p.2.1 :=
    fun ha => (List.nodup_append.mp shell.unique).2.2 s ha s stemMem rfl
  have genuine : fitsStem g (slots a) (f v) (f s) = true := by
    simp only [fitsStem,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,beq_iff_eq]
    refine ⟨Bool.eq_false_iff.mpr (fun hit => disjoint ((as.at_image img.injective s).mp (List.contains_iff_mem.mp hit))),?_⟩
    intro b hb
    obtain ⟨old,ho,rfl⟩ := (as b).mp hb
    obtain ⟨j,rfl⟩ := slots_full.mp ho
    have expected := shell.paired _ (link_slot p i) _ (link_slot p j)
    change adjacent p.1 s (slot p.2.1 j) = (v != slot p.2.1 j) at expected
    rw [img.edges s (stem_live shell stemMem) _ (anchor_live shell ho),expected]
    exact Bool.eq_iff_iff.mpr (by
      simp only [bne_iff_ne]
      exact ⟨fun different eq => different (img.injective eq),fun different eq => different (congrArg f eq)⟩)
  have unique (y : Nat) (hy : y ∈ g.1) (hit : fitsStem g (slots a) (f v) y = true) : y = f s := by
    obtain ⟨old,ho,rfl⟩ := (img.names y).mp hy
    simp only [fitsStem,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,beq_iff_eq] at hit
    have outsideA : old ∉ slots p.2.1 := fun h =>
      Bool.false_ne_true (hit.1.symm.trans (List.contains_iff_mem.mpr (as.lower h)))
    by_cases inStems : old ∈ slots p.2.2
    · obtain ⟨j,rfl⟩ := slots_full.mp inStems
      have ha : slot p.2.1 j ∈ slots p.2.1 := slots_full.mpr ⟨j,rfl⟩
      have profile := hit.2 _ (as.lower ha)
      rw [img.edges _ ho _ (anchor_live shell ha)] at profile
      have none := shell.paired _ (link_slot p j) _ (link_slot p j)
      change adjacent p.1 (slot p.2.2 j) (slot p.2.1 j) = (slot p.2.1 j != slot p.2.1 j) at none
      rw [none,bne_self_eq_false] at profile
      have reflected : f v = f (slot p.2.1 j) := by simpa using profile.symm
      have same : i = j := slot_injective (List.nodup_append.mp shell.unique).1 (img.injective reflected)
      exact congrArg (f ∘ slot p.2.2) same.symm
    · have other : ∃ j : Hue,j ≠ i := by fin_cases i <;> decide
      obtain ⟨j,different⟩ := other
      have ha : slot p.2.1 j ∈ slots p.2.1 := slots_full.mpr ⟨j,rfl⟩
      have profile := hit.2 _ (as.lower ha)
      rw [img.edges _ ho _ (anchor_live shell ha),
        shell.outside _ (mem_others.mpr ⟨ho,outsideA,inStems⟩) _ ha] at profile
      have reflected : f v = f (slot p.2.1 j) := by simpa using profile.symm
      exact (different (slot_injective (List.nodup_append.mp shell.unique).1 (img.injective reflected)).symm).elim
  unfold stemFor
  cases read : g.1.find? (fitsStem g (slots a) (f v)) with
  | none => exact ((List.find?_eq_none.mp read _ (img.names.lower (stem_live shell stemMem))) genuine).elim
  | some y => exact unique y (List.mem_of_find?_eq_some read) (List.find?_some read)

private def readStems (g : Graph) (a : Trio) : Trio :=
  (stemFor g (slots a) a.1,stemFor g (slots a) a.2.1,stemFor g (slots a) a.2.2)

private theorem read_stem_slot (g : Graph) (a : Trio) (j : Hue) :
    slot (readStems g a) j = stemFor g (slots a) (slot a j) := by fin_cases j <;> rfl

theorem assemble_image {p : Setup} {h : Graph} {f : Nat → Nat} (img : AdjacencyImage p.1 h f)
    (shell : Shell p) (roots : anchors p.1 = slots p.2.1) :
    ∃ q,assemble h = some q ∧ SetupImage p q f := by
  have aNames : Listed f (slots p.2.1) (anchors h) := roots ▸ anchors_image img
  have three : (anchors h).length = 3 :=
    aNames.length img.injective (List.nodup_append.mp shell.unique).1 ((List.nodup_dedup _).filter _)
  obtain ⟨a,ha⟩ := trio_exists three
  let q : Setup := (h,a,readStems h a)
  have as : Listed f (slots p.2.1) (slots a) := (trio_slots ha) ▸ aNames
  have read (j : Hue) : ∃ i : Hue,slot a j = f (slot p.2.1 i) ∧ slot q.2.2 j = f (slot p.2.2 i) := by
    obtain ⟨x,hx,eq⟩ := (as _).mp (slots_full.mpr ⟨j,rfl⟩)
    obtain ⟨i,rfl⟩ := slots_full.mp hx
    refine ⟨i,eq,?_⟩
    change slot (readStems h a) j = _
    rw [read_stem_slot,eq,found_stem img shell as]
  have links : Listed (edgeImage f) (links p) (links q) := by
    intro e
    constructor
    · intro listed
      obtain ⟨j,rfl⟩ := link_index listed
      obtain ⟨i,a,s⟩ := read j
      exact ⟨_,link_slot p i,Prod.ext a s⟩
    · rintro ⟨old,ho,rfl⟩
      obtain ⟨i,rfl⟩ := link_index ho
      obtain ⟨j,eq⟩ := slots_full.mp (as.lower (slots_full.mpr ⟨i,rfl⟩))
      obtain ⟨k,eq',other⟩ := read j
      have ik : i = k := slot_injective (List.nodup_append.mp shell.unique).1 (img.injective (eq.trans eq'))
      subst k
      have pair : edgeImage f (slot p.2.1 i,slot p.2.2 i) = (slot q.2.1 j,slot q.2.2 j) :=
        Prod.ext eq other.symm
      rw [pair]
      exact link_slot q j
  have stems : Listed f (slots p.2.2) (slots q.2.2) := by
    intro s
    constructor
    · intro hs
      obtain ⟨j,rfl⟩ := slots_full.mp hs
      obtain ⟨i,_,eq⟩ := read j
      exact ⟨_,slots_full.mpr ⟨i,rfl⟩,eq⟩
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨i,rfl⟩ := slots_full.mp hs
      exact (link_names (links.lower (link_slot p i))).2
  refine ⟨q,?_,⟨img,as,stems,links⟩⟩
  rw [assemble,ha]
  rfl

theorem condense_image {g h out : Graph} {f : Nat → Nat} (img : AdjacencyImage g h f)
    (hit : tryCondense g = some out) :
    ∃ p q, p.1 = g ∧ SetupImage p q f ∧ ready p = true ∧ ready q = true ∧
      out = reduced p ∧ tryCondense h = some (reduced q) := by
  cases found : assemble g with
  | none => simp [tryCondense,found] at hit
  | some p =>
    by_cases good : ready p = true
    · have eq := assemble_graph found
      have pimg : AdjacencyImage p.1 h f := eq.symm ▸ img
      obtain ⟨q,done,aligned⟩ := assemble_image pimg (ready_exact.mp good).1 (from_assembly found)
      have goodQ := aligned.ready_image good
      exact ⟨p,q,eq,aligned,good,goodQ,by simpa [tryCondense,found,good] using hit.symm,
        by simp [tryCondense,done,goodQ]⟩
    · simp [tryCondense,found,good] at hit

end CanonicalResidual.ColourApexFold.PalettePaths
