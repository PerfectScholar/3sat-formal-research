import ResidualCNFParityEliminationMatchingDeficitNative

/-! Identify indexed prepared menus with the original guarded triangle rows. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.ConflictTransversal (blocks)
open Fundamental (key key_injective chords)
open ChoicePair (Choice)

set_option maxHeartbeats 2400000
set_option maxRecDepth 12300

def triangleChords (f : CNF Nat) : List Edge :=
  chords (supportEdges (emit f)) (greedyTree (supportEdges (emit f)))

private def keepMenu (f : CNF Nat) (e : Edge) : Clause Nat :=
  (demand (Fundamental.row (greedyTree (supportEdges (emit f))) e)).filter
    (ChoiceLeaf.feasible (labelFrame (guarded f)))

theorem guarded_menus_eq {f : CNF Nat} (width : WidthThree f) :
    liveMenus (guarded f) = (triangleChords f).map (keepMenu f) := by
  unfold liveMenus choices ChoiceLeaf.trim demands
  rw [guarded_board width]
  have same : ((Fundamental.prepare (emit f)).1.filter needsZero) =
      (Fundamental.prepare (emit f)).1 := by
    apply List.filter_eq_self.mpr
    intro e used
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
    have three := row_three width hc
    change (!(oneParity (Fundamental.row (greedyTree (supportEdges (emit f))) c).vars == false)) = true
    rw [oneParity,three]
    decide
  rw [same]
  change (((triangleChords f).map (Fundamental.row (greedyTree (supportEdges (emit f))))).map demand).map
    (List.filter (ChoiceLeaf.feasible (labelFrame (guarded f)))) = _
  simp only [List.map_map]
  rfl

abbrev MenuIndex (f : CNF Nat) := Fin (liveMenus (guarded f)).length

theorem menu_count_chords {f : CNF Nat} (width : WidthThree f) :
    (liveMenus (guarded f)).length = (triangleChords f).length := by
  rw [guarded_menus_eq width,List.length_map]

def menuChord {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) : Edge :=
  (triangleChords f)[i.val]'((menu_count_chords width) ▸ i.isLt)

theorem menuChord_mem {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) :
    menuChord width i ∈ triangleChords f := List.getElem_mem _

def sourceRow {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) : Fin f.length :=
  ⟨tag (menuChord width i),by
    obtain ⟨p,hp,j,read⟩ := covered_triangle width (List.mem_filter.mp (menuChord_mem width i)).1
    have atTag : tag (menuChord width i) = p := by rw [read]; exact (physical_group (p,j.val)).1
    rwa [atTag]⟩

theorem sourceRow_bijective {f : CNF Nat} (width : WidthThree f) :
    Function.Bijective (sourceRow width) := by
  refine ⟨?_,?_⟩
  · intro i j same
    have chordEq := chord_tag_injective width (menuChord_mem width i) (menuChord_mem width j) (congrArg Fin.val same)
    have clean : (triangleChords f).Nodup := (supportEdges_nodup _).filter _
    exact Fin.ext (clean.getElem_inj_iff.mp chordEq)
  · intro i
    obtain ⟨e,used,here⟩ := chord_of_triangle width i.isLt
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp used
    let idx : MenuIndex f := ⟨j,(menu_count_chords width).symm ▸ hj⟩
    exact ⟨idx,Fin.ext ((congrArg tag eq).trans here)⟩

noncomputable def rowEquiv {f : CNF Nat} (width : WidthThree f) : MenuIndex f ≃ Fin f.length :=
  Equiv.ofBijective (sourceRow width) (sourceRow_bijective width)

theorem guarded_menus_count {f : CNF Nat} (width : WidthThree f) :
    (liveMenus (guarded f)).length = f.length := by
  simpa using Fintype.card_congr (rowEquiv width)

theorem real_port_feasible {f : CNF Nat} (width : WidthThree f) {p : Slot}
    (hi : p.1 < f.length) (active : p.2 < f[p.1].length) :
    ChoiceLeaf.feasible (labelFrame (guarded f)) (key (physical p),false) = true := by
  have small := (Nat.lt_of_lt_of_le active (width _ (List.getElem_mem hi)))
  unfold ChoiceLeaf.feasible
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨r,rowPresent,hit⟩ := List.any_eq_true.mp blocked
  have keyEq {l : Literal Nat} (used : l ∈ r) : l.1 = key (physical p) :=
    congrArg Prod.fst (List.mem_singleton.mp (List.contains_iff_mem.mp (List.all_eq_true.mp hit l used)))
  rcases guarded_frame.mp rowPresent with ⟨q,hq,rowEq⟩ | old
  · obtain ⟨_,qSmall,missing⟩ := absent_mem.mp hq
    have used : (key (physical q),true) ∈ r := by rw [rowEq]; simp
    have same := physical_injective qSmall small (key_injective (keyEq used))
    subst q
    omega
  · obtain ⟨q,t,origin,rfl⟩ := frame_origin.mp old
    have range := origin_bounds width origin
    have left := keyEq (l := (key (physical q),true)) (by simp [binaryRow])
    have right := keyEq (l := (key (physical t),true)) (by simp [binaryRow])
    exact range.2.2.2.2 (physical_injective range.2.1 range.2.2.2.1 (key_injective (left.trans right.symm)))

theorem menu_option_iff {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) (l : Literal Nat) :
    l ∈ (liveMenus (guarded f))[i.val] ↔
      ∃ j : Fin (f[(sourceRow width i).val]).length,
        l = (key (physical ((sourceRow width i).val,j.val)),false) := by
  have readOption : (liveMenus (guarded f))[i.val]? = some (keepMenu f (menuChord width i)) := by
    have index : i.val < (triangleChords f).length := menu_count_chords width ▸ i.isLt
    have step := congrArg (fun rows : CNF Nat => rows[i.val]?) (guarded_menus_eq width)
    change (liveMenus (guarded f))[i.val]? = ((triangleChords f).map (keepMenu f))[i.val]? at step
    rw [List.getElem?_map,List.getElem?_eq_getElem index] at step
    exact step
  have atRow := Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans readOption)
  rw [atRow]
  change l ∈ keepMenu f (menuChord width i) ↔ _
  constructor
  · intro present
    obtain ⟨used,reachable⟩ := List.mem_filter.mp present
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    obtain ⟨c,read⟩ := (row_vars width (menuChord_mem width i)).mp hv
    have name : v = key (physical ((sourceRow width i).val,c.val)) := read
    have live : LiveOption (guarded f) v :=
      List.mem_flatten.mpr ⟨(liveMenus (guarded f))[i.val],List.getElem_mem i.isLt,atRow.symm ▸ present⟩
    obtain ⟨o,ho,indexed⟩ := live_origin width live
    obtain ⟨inF,existsSlot,_⟩ := occurrences_mem.mp ho
    have small := (Nat.lt_of_lt_of_le existsSlot (width _ (List.getElem_mem inF)))
    have equal := physical_injective small c.isLt (key_injective (indexed.trans name))
    have available : c.val < f[(sourceRow width i).val].length := by
      rcases o with ⟨⟨a,b⟩,lit⟩
      change (a,b) = ((sourceRow width i).val,c.val) at equal
      cases equal
      exact existsSlot
    exact ⟨⟨c.val,available⟩,by rw [name]⟩
  · rintro ⟨j,rfl⟩
    let s := sourceRow width i
    have small := (Nat.lt_of_lt_of_le j.isLt (width _ (List.getElem_mem s.isLt)))
    apply List.mem_filter.mpr
    refine ⟨List.mem_map_of_mem ?_,real_port_feasible width s.isLt j.isLt⟩
    exact (row_vars width (menuChord_mem width i)).mpr ⟨⟨j.val,small⟩,rfl⟩

theorem pool_menu_iff {f : ParityCNF} {a : Choice} :
    a ∈ pool f ↔ ∃ i : Fin (liveMenus f).length, a.1 = i.val ∧ a.2 ∈ (liveMenus f)[i.val] := by
  constructor
  · intro present
    obtain ⟨d,seen,got⟩ := List.mem_flatMap.mp present
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp got
    obtain ⟨hi,read⟩ := ChoiceMatching.read_zip seen
    exact ⟨⟨d.2,hi⟩,rfl,read.symm ▸ hl⟩
  · rintro ⟨i,indexed,available⟩
    have good := ChoicePair.offer_mem (ChoiceMatching.at_zip (liveMenus f) i) available
    have equal : ChoicePair.offer ((liveMenus f)[i.val],i.val) a.2 = a := Prod.ext indexed.symm rfl
    exact equal ▸ good

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
