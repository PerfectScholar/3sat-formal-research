import ResidualConditionalPartitionPartialProjection
import ResidualConditionalPartitionTransversalIncidence

/-! Add isolated dummy nodes to the shorter side of the incidence graph.
A maximum matching still uses only real edges drawn from original names. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Complexity.BipartitePerfectMatching (maximumMatching graph edgeSet mem_edgeSet
  lt_of_mem_maximumMatching isMaxMatching_maximumMatching)
open Cslib.Algorithms.Lean.MaxFlow (IsMatching IsMaxMatching)

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

namespace Rectangular

def realTag (t : Tag) : Tag := (t.1,2*t.2)

def dummyTag : Tag := (false,1)

private theorem realTag_injective : Function.Injective realTag := by
  intro x y eq
  have first : (realTag x).1 = (realTag y).1 := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  change 2*x.2 = 2*y.2 at second
  exact Prod.ext first (by omega)

private theorem realTag_ne_dummy (t : Tag) : realTag t ≠ dummyTag := by
  intro eq
  have second := congrArg Prod.snd eq
  change 2*t.2 = 1 at second
  omega

def sideWidth (d : Data) : Nat := max d.2.1.length d.2.2.length

abbrev order (s : Switch) := sideWidth (incidence s)

def pad (n : Nat) (xs : List Tag) : List Tag :=
  xs.map realTag ++ List.replicate (n-xs.length) dummyTag

def padData (d : Data) : Data :=
  (d.1.map (fun e => (e.1,realTag e.2.1,realTag e.2.2)),
    pad (sideWidth d) d.2.1,pad (sideWidth d) d.2.2)

abbrev data (s : Switch) := padData (incidence s)

def shared (s : Switch) : Keys := (proposed (data s)).dedup

private theorem pad_length {n : Nat} {xs : List Tag} (h : xs.length ≤ n) :
    (pad n xs).length = n := by
  simp [pad]
  omega

private theorem pad_left_length (s : Switch) : (data s).2.1.length = order s :=
  pad_length (le_max_left _ _)

private theorem pad_right_length (s : Switch) : (data s).2.2.length = order s :=
  pad_length (le_max_right _ _)

private theorem pad_read_original {n : Nat} {xs : List Tag} {i : Nat} (h : i < xs.length) :
    (pad n xs).getD i (false,0) = realTag (xs.getD i (false,0)) := by
  unfold pad
  rw [List.getD_append _ _ _ _ (by simpa using h),
    List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,List.getD_eq_getElem _ _ h]

private theorem pad_read_dummy {n : Nat} {xs : List Tag} {i : Nat} (lo : xs.length ≤ i) (hi : i < n) :
    (pad n xs).getD i (false,0) = dummyTag := by
  unfold pad
  rw [List.getD_append_right _ _ _ _ (by simpa using lo),List.length_map]
  apply List.getD_replicate
  omega

abbrev word (s : Switch) := matrix (data s)
abbrev edges (s : Switch) := maximumMatching (word s) (order s)
abbrev matching (s : Switch) := edgeSet (order s) (edges s)

attribute [local irreducible] maximumMatching

private theorem proposed_from_edges (s : Switch) :
    proposed (data s) = (edges s).map (fun e => representative (data s,e)) := by
  unfold proposed
  rw [pad_left_length s]

theorem best (s : Switch) : IsMaxMatching (graph (word s) (order s)) (matching s) :=
  isMaxMatching_maximumMatching ..

private theorem word_read (s : Switch) (i j : Fin (order s)) :
    graph (word s) (order s) (i,j) =
      (edgeAt ((data s).1,(pad (order s) (axis s false)).getD i (false,0),
        (pad (order s) (axis s true)).getD j (false,0))).isSome := by
  let d := data s
  have same : d.2.2.length = d.2.1.length := (pad_right_length s).trans (pad_left_length s).symm
  have len : d.2.1.length = order s := pad_left_length s
  have h := square_data_read d same (i.cast len.symm) (j.cast len.symm)
  change graph (matrix d) (order s) (i,j) =
    (edgeAt (d.1,d.2.1.getD i (false,0),d.2.2.getD j (false,0))).isSome
  unfold graph at h ⊢
  simpa only [len,Fin.val_cast] using h

private theorem input_edge {s : Switch} {u : Nat} (used : u ∈ names s) :
    (u,realTag (tagAt s false u),realTag (tagAt s true u)) ∈ (data s).1 := by
  change _ ∈ ((incidence s).1.map _)
  exact List.mem_map_of_mem (List.mem_map_of_mem used)

private theorem rect_edge_read {s : Switch} {l r : Tag} {u : Nat}
    (hit : edgeAt ((data s).1,l,r) = some u) :
    u ∈ names s ∧ realTag (tagAt s false u) = l ∧ realTag (tagAt s true u) = r := by
  unfold edgeAt at hit
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hit
  have keys := beq_iff_eq.mp (List.find?_some (p := fun e : Edge => e.2 == (l,r)) he)
  obtain ⟨row,used,rfl⟩ := List.mem_map.mp (show e ∈ (incidence s).1.map _ from List.mem_of_find?_eq_some he)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
  exact ⟨hv,congrArg Prod.fst keys,congrArg Prod.snd keys⟩

private theorem rect_edge_exists {s : Switch} {u : Nat} (used : u ∈ names s) {l r : Tag}
    (hl : realTag (tagAt s false u) = l) (hr : realTag (tagAt s true u) = r) :
    (edgeAt ((data s).1,l,r)).isSome = true := by
  have there : (u,l,r) ∈ (data s).1 := by rw [← hl,← hr]; exact input_edge used
  unfold edgeAt
  cases h : (data s).1.find? (fun e : Edge => e.2 == (l,r))
  · exact ((List.find?_eq_none.mp h) _ there (by simp)).elim
  · rfl

private theorem selected_tags {s : Switch} {e : Nat × Nat} (used : e ∈ edges s) :
    let v := representative (data s,e)
    v ∈ names s ∧ e.1 < (axis s false).length ∧ e.2 < (axis s true).length ∧
      tagAt s false v = axisValue s false e.1 ∧ tagAt s true v = axisValue s true e.2 := by
  have bound := lt_of_mem_maximumMatching used
  let i : Fin (order s) := ⟨e.1,bound.1⟩
  let j : Fin (order s) := ⟨e.2,bound.2⟩
  have good := (best s).1.1 (i,j) (mem_edgeSet.mpr used)
  rw [word_read s i j] at good
  let l := (pad (order s) (axis s false)).getD e.1 (false,0)
  let r := (pad (order s) (axis s true)).getD e.2 (false,0)
  change (edgeAt ((data s).1,l,r)).isSome = true at good
  cases hit : edgeAt ((data s).1,l,r) with
  | none => simp [hit] at good
  | some v =>
    have defined : representative (data s,e) = v := by
      change (edgeAt ((data s).1,l,r)).getD 0 = v
      rw [hit]
      rfl
    obtain ⟨name,leftTag,rightTag⟩ := rect_edge_read hit
    have li : e.1 < (axis s false).length := by
      by_contra! outside
      exact realTag_ne_dummy _ (leftTag.trans (pad_read_dummy outside bound.1))
    have rj : e.2 < (axis s true).length := by
      by_contra! outside
      exact realTag_ne_dummy _ (rightTag.trans (pad_read_dummy outside bound.2))
    have left : tagAt s false v = axisValue s false e.1 :=
      realTag_injective (leftTag.trans (pad_read_original li))
    have right : tagAt s true v = axisValue s true e.2 :=
      realTag_injective (rightTag.trans (pad_read_original rj))
    dsimp only
    rw [defined]
    exact ⟨name,li,rj,left,right⟩

private theorem matched_unique {s : Switch} {e f : Nat × Nat}
    (he : e ∈ edges s) (hf : f ∈ edges s) (same : e.1 = f.1 ∨ e.2 = f.2) : e = f := by
  have me := lt_of_mem_maximumMatching he
  have mf := lt_of_mem_maximumMatching hf
  let i : Fin (order s) := ⟨e.1,me.1⟩
  let j : Fin (order s) := ⟨e.2,me.2⟩
  let k : Fin (order s) := ⟨f.1,mf.1⟩
  let l : Fin (order s) := ⟨f.2,mf.2⟩
  have inE : (i,j) ∈ matching s := mem_edgeSet.mpr he
  have inF : (k,l) ∈ matching s := mem_edgeSet.mpr hf
  rcases same with left | right
  · rw [← Fin.ext (show (i : Nat) = k from left)] at inF
    exact Prod.ext left (congrArg Fin.val ((best s).1.2.1 i j l inE inF))
  · rw [← Fin.ext (show (j : Nat) = l from right)] at inF
    exact Prod.ext (congrArg Fin.val ((best s).1.2.2 i k j inE inF)) right

theorem shared_partial (s : Switch) : Partial s (shared s) := by
  constructor
  · intro v used
    rw [shared,proposed_from_edges] at used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact (selected_tags he).1
  · intro b u v hu hv tie
    rw [shared,proposed_from_edges] at hu hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hv)
    obtain ⟨_,li,rj,atL,atR⟩ := selected_tags he
    obtain ⟨_,lk,rl,nextL,nextR⟩ := selected_tags hf
    have same : e.1 = f.1 ∨ e.2 = f.2 := by
      cases b
      · exact .inl (axisValue_injective (s := s) (b := false) li lk (atL.symm.trans (tie.trans nextL)))
      · exact .inr (axisValue_injective (s := s) (b := true) rj rl (atR.symm.trans (tie.trans nextR)))
    exact congrArg (fun e => representative (data s,e)) (matched_unique he hf same)

private theorem bounded_card {n : Nat} {es : List (Nat × Nat)}
    (bounds : ∀ e ∈ es,e.1 < n ∧ e.2 < n) : (edgeSet n es).card = es.toFinset.card := by
  let decode (e : Fin n × Fin n) : Nat × Nat := (e.1,e.2)
  have inj : Function.Injective decode := by
    intro e f eq
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  have image_eq : (edgeSet n es).image decode = es.toFinset := by
    ext e
    constructor
    · rintro present
      obtain ⟨ij,known,rfl⟩ := Finset.mem_image.mp present
      exact List.mem_toFinset.mpr (mem_edgeSet.mp known)
    · intro present
      have on := List.mem_toFinset.mp present
      obtain ⟨a,b⟩ := bounds e on
      exact Finset.mem_image.mpr ⟨(⟨e.1,a⟩,⟨e.2,b⟩),mem_edgeSet.mpr on,rfl⟩
  rw [← image_eq,Finset.card_image_of_injective _ inj]

theorem shared_size (s : Switch) : (shared s).length = (matching s).card := by
  let decode (e : Nat × Nat) := representative (data s,e)
  have lift : (shared s).toFinset = (edges s).toFinset.image decode := by
    ext v
    simp [shared,proposed_from_edges,List.mem_map,Finset.mem_image,decode]
  have injective : Set.InjOn decode (edges s).toFinset := by
    intro e he f hf eq
    have usedE := List.mem_toFinset.mp he
    have usedF := List.mem_toFinset.mp hf
    obtain ⟨_,eli,_,x,_⟩ := selected_tags usedE
    obtain ⟨_,fli,_,y,_⟩ := selected_tags usedF
    have coord : e.1 = f.1 :=
      axisValue_injective (s := s) (b := false) eli fli (x.symm.trans ((congrArg (tagAt s false) eq).trans y))
    exact matched_unique usedE usedF (.inl coord)
  have distinct : (shared s).Nodup := List.nodup_dedup _
  calc
    (shared s).length = (shared s).toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ = (edges s).toFinset.card := by rw [lift,Finset.card_image_of_injOn injective]
    _ = (matching s).card := (bounded_card (fun _ h => lt_of_mem_maximumMatching h)).symm

private def code (s : Switch) (u : Nat) : Nat × Nat :=
  ((axis s false).idxOf (tagAt s false u),(axis s true).idxOf (tagAt s true u))

private theorem code_read {s : Switch} {u : Nat} (used : u ∈ names s) :
    (code s u).1 < (axis s false).length ∧ (code s u).2 < (axis s true).length ∧
      axisValue s false (code s u).1 = tagAt s false u ∧
      axisValue s true (code s u).2 = tagAt s true u := by
  have known (b : Bool) : tagAt s b u ∈ axis s b := mem_axis.mpr ⟨u,used,rfl⟩
  exact ⟨List.idxOf_lt_length_iff.mpr (known false),List.idxOf_lt_length_iff.mpr (known true),
    List.getD_idxOf (known false) _, List.getD_idxOf (known true) _⟩

private theorem code_graph {s : Switch} {u : Nat} (used : u ∈ names s)
    {i j : Fin (order s)} (left : (i : Nat) = (code s u).1) (right : (j : Nat) = (code s u).2) :
    graph (word s) (order s) (i,j) = true := by
  obtain ⟨lo,hi,atL,atR⟩ := code_read used
  rw [word_read s i j,left,right,pad_read_original lo,pad_read_original hi]
  change (edgeAt ((data s).1,realTag (axisValue s false (code s u).1),
    realTag (axisValue s true (code s u).2))).isSome = true
  rw [atL,atR]
  exact rect_edge_exists used rfl rfl

private theorem code_separates {s : Switch} {ks : Keys} (ok : Partial s ks)
    {u v : Nat} (hu : u ∈ ks) (hv : v ∈ ks)
    (eq : (code s u).1 = (code s v).1 ∨ (code s u).2 = (code s v).2) : u = v := by
  obtain ⟨_,_,ul,ur⟩ := code_read (ok.1 hu)
  obtain ⟨_,_,vl,vr⟩ := code_read (ok.1 hv)
  rcases eq with l | r
  · exact ok.2 false u v hu hv (ul.symm.trans ((congrArg (axisValue s false) l).trans vl))
  · exact ok.2 true u v hu hv (ur.symm.trans ((congrArg (axisValue s true) r).trans vr))

theorem shared_maximal (s : Switch) {ks : Keys} (ok : Partial s ks) :
    ks.dedup.length ≤ (shared s).length := by
  let drawn := ks.dedup.map (code s)
  have pulled {e : Nat × Nat} (seen : e ∈ drawn) : ∃ u ∈ ks,code s u = e := by
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp seen
    exact ⟨u,List.mem_dedup.mp hu,eq⟩
  have valid : IsMatching (graph (word s) (order s)) (edgeSet (order s) drawn) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,j⟩ hit
      obtain ⟨u,hu,read⟩ := pulled (mem_edgeSet.mp hit)
      exact code_graph (ok.1 hu) (congrArg Prod.fst read.symm) (congrArg Prod.snd read.symm)
    · intro i j l one two
      obtain ⟨u,hu,e⟩ := pulled (mem_edgeSet.mp one)
      obtain ⟨v,hv,f⟩ := pulled (mem_edgeSet.mp two)
      have eq := code_separates ok hu hv (.inl ((congrArg Prod.fst e).trans (congrArg Prod.fst f).symm))
      subst v
      exact Fin.ext ((congrArg Prod.snd e).symm.trans (congrArg Prod.snd f))
    · intro i k j one two
      obtain ⟨u,hu,e⟩ := pulled (mem_edgeSet.mp one)
      obtain ⟨v,hv,f⟩ := pulled (mem_edgeSet.mp two)
      have eq := code_separates ok hu hv (.inr ((congrArg Prod.snd e).trans (congrArg Prod.snd f).symm))
      subst v
      exact Fin.ext ((congrArg Prod.fst e).symm.trans (congrArg Prod.fst f))
  have drawnUnique : drawn.Nodup :=
    List.Nodup.map_on (fun u hu v hv eq => code_separates ok (List.mem_dedup.mp hu)
      (List.mem_dedup.mp hv) (.inl (congrArg Prod.fst eq))) (List.nodup_dedup _)
  have edgesBound (e : Nat × Nat) (he : e ∈ drawn) : e.1 < order s ∧ e.2 < order s := by
    obtain ⟨u,hu,rfl⟩ := pulled he
    obtain ⟨left,right,_,_⟩ := code_read (ok.1 hu)
    exact ⟨left.trans_le (le_max_left _ _),right.trans_le (le_max_right _ _)⟩
  have tight : (edgeSet (order s) drawn).card = ks.dedup.length := by
    rw [bounded_card edgesBound,List.toFinset_card_of_nodup drawnUnique]
    exact List.length_map ..
  rw [← tight,shared_size]
  exact (best s).2 _ valid

theorem completed_overlap (s : Switch) (v : Nat) :
    v ∈ finishPhase s (shared s) false ∧ v ∈ finishPhase s (shared s) true ↔
      v ∈ shared s := by
  refine ⟨?_,fun used => ⟨finish_preserves s (shared s) false used,
    finish_preserves s (shared s) true used⟩⟩
  rintro ⟨left,right⟩
  by_contra absent
  have forPhase (b : Bool) : v :: shared s ⊆ finishPhase s (shared s) b := by
    intro u used
    rcases List.mem_cons.mp used with rfl | old
    · cases b
      · exact left
      · exact right
    · exact finish_preserves s (shared s) b old
  have expanded : Partial s (v :: shared s) := by
    exact ⟨fun _ used => (finish_valid (shared_partial s) false).1 (forPhase false used),
      fun b u w hu hw same => (finish_valid (shared_partial s) b).2.2 u w
        (forPhase b hu) (forPhase b hw) same⟩
  have tooLarge := shared_maximal s expanded
  have allDistinct : (v :: shared s).Nodup := List.nodup_cons.mpr ⟨absent,List.nodup_dedup _⟩
  rw [List.dedup_eq_self.mpr allDistinct,List.length_cons] at tooLarge
  omega

end Rectangular
end CanonicalResidual.ConditionalPartitionParity.Transversal
