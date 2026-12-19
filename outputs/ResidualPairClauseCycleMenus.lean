import ResidualPairClauseCycleGadgets

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2200000

def slots (bs : List ClauseBlock) : List Slot := bs.zipIdx.flatMap fun p => localSlots p.1 p.2

def labels (ss : List Slot) : List L := ss.filterMap Prod.fst

def menuVars (ss : List Slot) : List Nat := (labels ss |>.map Prod.fst).dedup

def labelKey (l : L) : Nat := 2*l.1+l.2.toNat

def loose (l : L) : SignedEdge := (atEdge (3*labelKey l+2) 0 0,false)

def impossible (i : Nat) : SignedEdge := (atEdge (3*i+1) 0 0,true)

def alternative (ss : List Slot) (l : L) : SignedEdge :=
  ((ss.find? fun s => s.1 == some l).map Prod.snd).getD (loose l)

def variableMenu (ss : List Slot) (v : Nat) : Menu := (alternative ss (v,true),alternative ss (v,false))

def fixedMenus (ss : List Slot) : Menus :=
  (ss.zipIdx.filter fun w => w.1.1.isNone).map fun (s,i) => (s.2,impossible i)

def menus (bs : List ClauseBlock) : Menus :=
  let ss := slots bs
  (menuVars ss).map (variableMenu ss) ++ fixedMenus ss

def Hit (p : Potential) (s : SignedEdge) : Prop := edgeBit p s.1 = s.2

def MenuModel (ms : Menus) (p : Potential) : Prop := ∀ m ∈ ms, Hit p m.1 ∨ Hit p m.2

theorem menuModel_exact (ms : Menus) (p : Potential) :
    MenuModel ms p ↔ ∃ bs, Fits (select ms bs) p := by
  rw [← choice_exact ms p]
  simp [MenuModel,Hit,write,writeTest,edgeBit,parityEval,evalSupport,List.all_eq_true,Bool.add_eq_xor,Bool.or_eq_true]

private theorem loose_hit (l : L) (p : Potential) : Hit p (loose l) := by
  simp [loose,Hit,atEdge,edgeBit]

private theorem impossible_miss (i : Nat) (p : Potential) : ¬ Hit p (impossible i) := by
  simp [impossible,Hit,atEdge,edgeBit]

theorem mem_labels {ss : List Slot} {l : L} : l ∈ labels ss ↔ ∃ s ∈ ss, s.1 = some l := by
  simp only [labels,List.mem_filterMap]

private theorem variable_live {ss : List Slot} {s : Slot} (hs : s ∈ ss) {l : L} (same : s.1 = some l) :
    l.1 ∈ menuVars ss :=
  List.mem_dedup.mpr (List.mem_map_of_mem (mem_labels.mpr ⟨s,hs,same⟩))

private theorem find_unique {ss : List Slot} (distinct : (labels ss).Nodup) {s : Slot} (hs : s ∈ ss)
    {l : L} (hl : s.1 = some l) : (ss.find? fun z => z.1 == some l) = some s := by
  induction ss with
  | nil => simp at hs
  | cons w tail ih =>
    by_cases same : w.1 = some l
    · have fresh : l ∉ labels tail := by
        have h : (l :: labels tail).Nodup := by
          simpa only [labels,List.filterMap_cons,same] using distinct
        exact (List.nodup_cons.mp h).1
      have eq : s = w := by
        rcases List.mem_cons.mp hs with eq | there
        · exact eq
        · exact (fresh (mem_labels.mpr ⟨s,there,hl⟩)).elim
      subst s
      simp [same]
    · have hs' := (List.mem_cons.mp hs).resolve_left (fun eq => same (eq ▸ hl))
      have tailDistinct : (labels tail).Nodup := by
        unfold labels at *
        simp only [List.filterMap_cons] at distinct
        split at distinct
        · exact distinct
        · exact (List.nodup_cons.mp distinct).2
      have noh : (w.1 == some l) = false := beq_eq_false_iff_ne.mpr same
      simp [noh,ih tailDistinct hs']

theorem alternative_eq {ss : List Slot} (nd : (labels ss).Nodup) {s : Slot} (hs : s ∈ ss)
    {l : L} (hl : s.1 = some l) : alternative ss l = s.2 := by
  simp [alternative,find_unique nd hs hl]

private theorem choose_alt {ss : List Slot} {a : Assignment} {p : Potential} (h : Kept a p ss)
    (l : L) (disabled : l.eval a = false) : Hit p (alternative ss l) := by
  unfold alternative
  cases found : ss.find? (fun s => s.1 == some l) with
  | none => exact loose_hit l p
  | some s =>
    have label : s.1 = some l := beq_iff_eq.mp (List.find?_some (p := fun (z : Slot) => z.1 == some l) found)
    exact h s (List.mem_of_find?_eq_some found) (by simp [on,label,disabled])

theorem slots_exact {bs : List ClauseBlock} (valid : ∀ b ∈ bs, PairForm b) (a : Assignment) :
    (∃ p, Kept a p (slots bs)) ↔ Holds a bs := by
  constructor
  · rintro ⟨p,h⟩ b hb
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hb
    have there : (b,i) ∈ bs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
      ((List.getElem?_eq_getElem hi).trans (congrArg some eq))
    exact (local_exact (valid b hb) i a).mp ⟨p,fun s hs => h s (List.mem_flatMap.mpr ⟨(b,i),there,hs⟩)⟩
  · intro h
    classical
    have all (i : Nat) : ∃ p, ∀ b, (b,i) ∈ bs.zipIdx → Kept a p (localSlots b i) := by
      by_cases here : ∃ b, (b,i) ∈ bs.zipIdx
      · obtain ⟨b,hb⟩ := here
        have used := List.fst_mem_of_mem_zipIdx hb
        obtain ⟨p,hp⟩ := (local_exact (valid b used) i a).mpr (h b used)
        refine ⟨p,fun c hc => ?_⟩
        have same : b = c := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hb).symm.trans
          (List.mk_mem_zipIdx_iff_getElem?.mp hc))
        simpa [← same] using hp
      · exact ⟨fun _ => false,fun b hb => (here ⟨b,hb⟩).elim⟩
    let pieces (i : Nat) := Classical.choose (all i)
    let p (v : Nat) := pieces (v/8/3) v
    refine ⟨p,fun s hs off => ?_⟩
    obtain ⟨⟨b,i⟩,hb,used⟩ := List.mem_flatMap.mp hs
    obtain ⟨l,r⟩ := local_region used
    have hpiece := Classical.choose_spec (all i) b hb s used off
    simpa only [p,edgeBit,l,r,blockRegion,show 3*i/3 = i by omega] using hpiece

theorem kept_builds_menuModel {bs : List ClauseBlock} {a : Assignment} {p : Potential}
    (h : Kept a p (slots bs)) : MenuModel (menus bs) p := by
  intro m hm
  rcases List.mem_append.mp hm with choice | fixed
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp choice
    cases bit : a v
    · exact Or.inl (choose_alt h (v,true) (by simp [Literal.eval,bit]))
    · exact Or.inr (choose_alt h (v,false) (by simp [Literal.eval,bit]))
  · obtain ⟨⟨s,i⟩,here,rfl⟩ := List.mem_map.mp fixed
    obtain ⟨hidx,hnone⟩ := List.mem_filter.mp here
    have missing : s.1 = none := Option.isNone_iff_eq_none.mp hnone
    exact Or.inl (h s (List.fst_mem_of_mem_zipIdx hidx) (by simp [on,missing]))

private def readModel (ss : List Slot) (p : Potential) : Assignment :=
  fun v => !(edgeBit p (alternative ss (v,true)).1 == (alternative ss (v,true)).2)

theorem menuModel_yields_kept {bs : List ClauseBlock} (nd : (labels (slots bs)).Nodup)
    {p : Potential} (h : MenuModel (menus bs) p) : Kept (readModel (slots bs) p) p (slots bs) := by
  intro s hs pin
  cases label : s.1 with
  | none =>
    obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp hs
    have atIdx : (s,i) ∈ (slots bs).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
      ((List.getElem?_eq_getElem hi).trans (congrArg some same))
    have fixed : (s.2,impossible i) ∈ fixedMenus (slots bs) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨atIdx,by simp [label]⟩)
    exact (h (s.2,impossible i) (List.mem_append_right _ fixed)).resolve_right (impossible_miss i p)
  | some l =>
    obtain ⟨v,polarity⟩ := l
    have included : variableMenu (slots bs) v ∈ menus bs :=
      List.mem_append_left _ (List.mem_map_of_mem (variable_live hs label))
    have has := h _ included
    have same := alternative_eq nd hs label
    rw [label] at pin
    change Literal.eval (readModel (slots bs) p) (v,polarity) = false at pin
    change Hit p s.2
    cases polarity
    · have miss : ¬ Hit p (alternative (slots bs) (v,true)) := by
        intro checked
        simp [Literal.eval,readModel] at pin
        exact pin checked
      exact same ▸ has.resolve_left miss
    · have yes : Hit p (alternative (slots bs) (v,true)) := by
        simpa [Literal.eval,readModel,Hit] using pin
      exact same ▸ yes

theorem menus_exact {bs : List ClauseBlock} (valid : ∀ b ∈ bs, PairForm b)
    (nd : (labels (slots bs)).Nodup) :
    (∃ bits p, Fits (select (menus bs) bits) p) ↔ (flatten bs).Satisfiable := by
  constructor
  · rintro ⟨bits,p,fit⟩
    have kept := menuModel_yields_kept nd ((menuModel_exact _ _).mpr ⟨bits,fit⟩)
    exact ⟨_,(holds_exact _ _).mpr ((slots_exact valid _).mp ⟨p,kept⟩)⟩
  · rintro ⟨a,ha⟩
    obtain ⟨p,hp⟩ := (slots_exact valid a).mpr ((holds_exact _ _).mp ha)
    obtain ⟨bits,fit⟩ := (menuModel_exact _ _).mp (kept_builds_menuModel hp)
    exact ⟨bits,p,fit⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
