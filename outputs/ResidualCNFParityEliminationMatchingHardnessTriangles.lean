import ResidualCNFParityEliminationMatchingHardnessGeometry

/-! The actual fundamental cycle rows of the emitted support are one row per triangle. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open Fundamental (chords key key_injective path)
open Fundamental.Blocks (Profile ClosedUnderClip Respects clip profile_iff_chords respects_iff_clip)

set_option maxHeartbeats 4600000
set_option maxRecDepth 12800

def tag (e : Edge) : Nat := group e.1

private theorem physical_tag (p : Slot) : tag (physical p) = p.1 := (physical_group p).1

theorem covered_triangle {f : CNF Nat} (shape : WidthThree f) {e : Edge}
    (used : e ∈ supportEdges (emit f)) :
    ∃ i < f.length, ∃ j : Fin 3,e = physical (i,j.val) := by
  obtain ⟨p,hi,hj,eq⟩ := (support_catalog shape).mp used
  exact ⟨p.1,hi,⟨p.2,hj⟩,eq⟩

private theorem clip_closed {f : CNF Nat} (shape : WidthThree f) :
    ClosedUnderClip (supportEdges (emit f)) tag := by
  rintro bits ⟨p,fit⟩ i
  let sub (v : Nat) := if group v = i then p v else false
  refine ⟨sub,?_⟩
  intro e used
  obtain ⟨j,_,c,rfl⟩ := covered_triangle shape used
  obtain ⟨left,right⟩ := physical_group (j,c.val)
  by_cases active : j = i
  · subst j
    simpa only [clip,tag,left,edgeBit,sub,right,ite_true] using fit (physical (i,c.val)) used
  · simp [clip,tag,left,edgeBit,sub,right,active]

theorem paths_local {f : CNF Nat} (shape : WidthThree f) :
    Respects (supportEdges (emit f)) (greedyTree (supportEdges (emit f))) tag :=
  (respects_iff_clip (greedyTree_spans (supportEdges_nodup _)) tag).mpr (clip_closed shape)

private theorem all_zero_sum {A : Type} (xs : List A) : (xs.map (fun _ => false)).sum = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [List.map_cons,List.sum_cons,ih]; rfl

private theorem only_third (w x y z : Fin 3)
    (one : w ≠ x) (two : w ≠ y) (three : x ≠ y) (four : z ≠ w) (five : z ≠ x) : y = z := by
  fin_cases w <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

private theorem two_labels_profile {f : CNF Nat} (shape : WidthThree f) (i : Nat) (z : Fin 3) :
    let bits := clip tag i (edgeBit (ground (vertexCut fun _ => z)))
    Profile (supportEdges (emit f)) bits ∧
      ∀ j : Fin 3,bits (physical (i,j.val)) = decide (j ≠ z) := by
  let a := vertexCut fun _ => z
  refine ⟨clip_closed shape (edgeBit (ground a)) ⟨ground a,fun _ _ => rfl⟩ i,?_⟩
  intro j
  simp only [clip,physical_tag,ite_true]
  exact (edgeOf_value (edgeOf_support (i,j.val)) a).trans (support_cut (fun _ => z) i j)

theorem path_contains_other {f : CNF Nat} (shape : WidthThree f)
    {e d : Edge} (chord : e ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f))))
    (used : d ∈ supportEdges (emit f)) (local_ : tag d = tag e) (neq : d ≠ e) :
    d ∈ path (greedyTree (supportEdges (emit f))) e := by
  let es := supportEdges (emit f)
  let tree := greedyTree es
  have basis : Spanning es tree := greedyTree_spans (supportEdges_nodup _)
  obtain ⟨i,_,c,ce⟩ := covered_triangle shape (List.mem_filter.mp chord).1
  obtain ⟨j,_,dSlot,dd⟩ := covered_triangle shape used
  have same : j = i := by simpa [dd,ce,physical_tag] using local_
  subst j
  have two : c ≠ dSlot := fun h => neq (by rw [ce,dd,h])
  have third : ∀ c d : Fin 3, ∃ z : Fin 3,z ≠ c ∧ z ≠ d := by decide +kernel
  obtain ⟨z,zc,zd⟩ := third c dSlot
  let bits := clip tag i (edgeBit (ground (vertexCut fun _ => z)))
  obtain ⟨real,reads⟩ := two_labels_profile shape i z
  have actual (j : Fin 3) : bits (physical (i,j.val)) = decide (j ≠ z) := reads j
  have edgeVal : bits e = true := by rw [ce,actual,decide_eq_true (Ne.symm zc)]
  by_contra omitted
  have zeros (u : Edge) (inside : u ∈ path tree e) : bits u = false := by
    have inTree : u ∈ tree := (List.mem_filter.mp inside).1
    have locality := paths_local shape e chord u inside
    obtain ⟨k,_,index,eq⟩ := covered_triangle shape (basis.subset.subset inTree)
    have block : k = i := by simpa [eq,ce,physical_tag] using locality
    subst k
    have apartA : index ≠ c := by
      intro same
      have eqEdge : u = e := by rw [eq,ce,same]
      have eOff : e ∉ tree := by simpa [chords] using (List.mem_filter.mp chord).2
      exact eOff (eqEdge ▸ inTree)
    have apartB : index ≠ dSlot := by
      intro same
      have eqEdge : u = d := by rw [eq,dd,same]
      exact omitted (eqEdge ▸ inside)
    have sameZ : index = z := only_third c dSlot index z two (Ne.symm apartA) (Ne.symm apartB) zc zd
    rw [eq,actual,sameZ]
    simp
  have eq := (profile_iff_chords basis bits).mp real e chord
  have flat : (path tree e).map bits = (path tree e).map (fun _ => false) := List.map_congr_left zeros
  rw [edgeVal,flat,all_zero_sum] at eq
  contradiction

theorem chord_tag_injective {f : CNF Nat} (shape : WidthThree f) {e d : Edge}
    (he : e ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f))))
    (hd : d ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f)))) (agree : tag e = tag d) :
    e = d := by
  by_contra apart
  have inPath := path_contains_other shape he (List.mem_filter.mp hd).1 agree.symm (Ne.symm apart)
  have tree := (List.mem_filter.mp inPath).1
  have off := (List.mem_filter.mp hd).2
  simp [tree] at off

theorem chord_of_triangle {f : CNF Nat} (shape : WidthThree f) {i : Nat} (hi : i < f.length) :
    ∃ e ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f))),tag e = i := by
  let es := supportEdges (emit f)
  let tree := greedyTree es
  let target (j : Fin 3) := physical (i,j.val)
  have basis := greedyTree_spans (supportEdges_nodup (emit f))
  by_contra missing
  have each (j : Fin 3) : target j ∈ tree := by
    have inFull : target j ∈ es := (support_catalog shape).mpr ⟨(i,j.val),hi,j.isLt,rfl⟩
    by_contra off
    exact missing ⟨target j,List.mem_filter.mpr ⟨inFull,by simpa using off⟩,physical_tag _⟩
  obtain ⟨a,labels⟩ := forest_realizes basis.forest (fun e => decide (e = target 0))
  have h0 : edgeBit a (target 0) = true := by simpa using labels _ (each 0)
  have h1 : edgeBit a (target 1) = false := by
    have apart : target 1 ≠ target 0 := by simp [target,physical]
    simpa [apart] using labels _ (each 1)
  have h2 : edgeBit a (target 2) = false := by
    have apart : target 2 ≠ target 0 := by simp [target,physical]
    simpa [apart] using labels _ (each 2)
  have cycle : (edgeBit a (target 0) ^^ edgeBit a (target 1)) = edgeBit a (target 2) := by
    change ((a (3*i+1) ^^ a (3*i+2)) ^^ (a (3*i+1) ^^ a (3*i+3))) = (a (3*i+2) ^^ a (3*i+3))
    cases a (3*i+1) <;> cases a (3*i+2) <;> cases a (3*i+3) <;> rfl
  simp [h0,h1,h2] at cycle

theorem row_vars {f : CNF Nat} (shape : WidthThree f) {e : Edge}
    (he : e ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f)))) {v : Nat} :
    v ∈ (Fundamental.row (greedyTree (supportEdges (emit f))) e).vars ↔
      ∃ c : Fin 3,v = key (physical (tag e,c.val)) := by
  let es := supportEdges (emit f)
  let tree := greedyTree es
  have basis := greedyTree_spans (supportEdges_nodup (emit f))
  obtain ⟨i,hi,c,ee⟩ := covered_triangle shape (List.mem_filter.mp he).1
  have atTag : tag e = i := by rw [ee,physical_tag]
  constructor
  · intro used
    rcases List.mem_cons.mp used with rfl | rest
    · exact ⟨c,by rw [atTag,←ee]⟩
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp rest
      have inFull : d ∈ es := basis.subset.subset ((List.mem_filter.mp hd).1)
      obtain ⟨k,_,j,eq⟩ := covered_triangle shape inFull
      have stays := paths_local shape e he d hd
      have here : k = tag e := by simpa [eq,physical_tag] using stays
      exact ⟨j,by rw [eq,here]⟩
  · rintro ⟨c,rfl⟩
    let d := physical (tag e,c.val)
    by_cases same : d = e
    · exact List.mem_cons.mpr (Or.inl (congrArg key same))
    · have inFull : d ∈ es := (support_catalog shape).mpr ⟨_,by rw [atTag]; exact hi,c.isLt,rfl⟩
      have here := path_contains_other shape he inFull (physical_tag _) same
      exact List.mem_cons.mpr (Or.inr (List.mem_map_of_mem here))

theorem row_nodup {f : CNF Nat} {e : Edge}
    (he : e ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f)))) :
    (Fundamental.row (greedyTree (supportEdges (emit f))) e).vars.Nodup := by
  let es := supportEdges (emit f)
  let tree := greedyTree es
  have basis := greedyTree_spans (supportEdges_nodup (emit f))
  have nd : (path tree e).Nodup := (forest_nodup basis.forest).filter _
  apply List.nodup_cons.mpr
  refine ⟨?_,nd.map key_injective⟩
  intro used
  obtain ⟨d,hd,keyEq⟩ := List.mem_map.mp used
  have same := key_injective keyEq
  subst d
  have treeUsed := (List.mem_filter.mp hd).1
  simpa [chords,treeUsed] using (List.mem_filter.mp he).2

theorem row_three {f : CNF Nat} (shape : WidthThree f) {e : Edge}
    (he : e ∈ chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f)))) :
    (Fundamental.row (greedyTree (supportEdges (emit f))) e).vars.length = 3 := by
  let names := (Fundamental.row (greedyTree (supportEdges (emit f))) e).vars
  let read (c : Fin 3) := key (physical (tag e,c.val))
  have inj : Function.Injective read := fun a b eq =>
    Fin.ext (congrArg Prod.snd (physical_injective (p := (tag e,a.val)) (q := (tag e,b.val))
      a.isLt b.isLt (key_injective eq)))
  have same : names.toFinset = Finset.univ.image read := by
    ext v
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    exact (row_vars shape he).trans (exists_congr fun _ => eq_comm)
  change names.length = 3
  rw [← List.toFinset_card_of_nodup (row_nodup he),same,Finset.card_image_of_injective _ inj,Finset.card_univ]
  simp

theorem board_disjoint {f : CNF Nat} (shape : WidthThree f) :
    ((Fundamental.prepare (emit f)).1.flatMap AffineEquation.vars).Nodup := by
  let es := supportEdges (emit f)
  let tree := greedyTree es
  change (((chords es tree).map (Fundamental.row tree)).flatMap AffineEquation.vars).Nodup
  rw [List.flatMap_map]
  apply List.nodup_flatMap.mpr
  refine ⟨fun e used => row_nodup used,?_⟩
  have distinct : (chords es tree).Nodup := (supportEdges_nodup _).filter _
  apply List.Pairwise.imp_of_mem _ distinct
  intro e d he hd neq v hv hv'
  obtain ⟨a,eq⟩ := (row_vars shape he).mp hv
  obtain ⟨b,last⟩ := (row_vars shape hd).mp hv'
  have same := physical_injective (p := (tag e,a.val)) (q := (tag d,b.val))
    a.isLt b.isLt (key_injective (eq.symm.trans last))
  exact neq (chord_tag_injective shape he hd (congrArg Prod.fst same))

theorem emitted_ready {f : CNF Nat} (shape : WidthThree f) :
    ready (Fundamental.prepare (emit f)) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true (board_disjoint shape), (positiveCheck_exact _).mpr (emitted_positive f)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness
