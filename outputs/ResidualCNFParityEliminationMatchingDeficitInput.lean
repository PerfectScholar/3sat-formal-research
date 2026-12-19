import ResidualCNFParityEliminationMatchingComponentExceptions
import ResidualChoiceReservationPrefixesNative

/-! Read each live option position into the indexed conflict-transversal representation. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ConflictTransversal
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color HasColor Exception)
open ChoicePair (Choice)

set_option maxHeartbeats 2700000
set_option maxRecDepth 11900

abbrev Board := CanonicalResidual.AffineAbsorption.State

def siteChoice (s : Site) : Choice := (s.1.1,s.2)

def siteChoices (rows : CNF Nat) : List Choice := (sites rows).map siteChoice

def siteEdges (table : CNF Nat) (ss : List Site) : List (Vertex × Vertex) :=
  ss.flatMap fun a =>
    (ss.filter fun b => ChoiceMatching.conflict table (siteChoice a) (siteChoice b)).map (a.1,·.1)

def entries (ss : List Site) (ts : List ChoiceMatching.Tag) : ClassRelaxation.Labels :=
  (ss.zip ts).map fun p => (p.1.1,Sum.inl p.2.2.2.1)

def labeledBoard (table : CNF Nat) (rows : CNF Nat) : ClassRelaxation.Input :=
  let ss := sites rows
  let marked := ChoiceMatching.tags table (siteChoices rows)
  ((blocks rows,siteEdges table ss),entries ss marked)

theorem siteChoices_exact (rows : CNF Nat) :
    siteChoices rows = ChoicePair.options rows.zipIdx := by
  unfold siteChoices sites ChoicePair.options
  rw [List.map_flatMap]
  have per (d : Clause Nat × Nat) : (rowSites d).map siteChoice = d.1.map (ChoicePair.offer d) := by
    unfold rowSites
    rw [List.map_map]
    calc
      _ = (d.1.zipIdx.map Prod.fst).map (ChoicePair.offer d) := by simp only [List.map_map]; rfl
      _ = _ := by rw [List.zipIdx_map_fst]
  simp only [per]

theorem choicePool_nodup {rows : CNF Nat} (clean : ∀ r ∈ rows, r.Nodup) :
    (siteChoices rows).Nodup := by
  rw [siteChoices_exact]
  apply List.nodup_flatMap.mpr
  constructor
  · intro d listed
    have source := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp listed)
    exact (clean _ source).map (fun _ _ h => congrArg Prod.snd h)
  · have ids : (rows.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    apply (List.pairwise_map.mp ids).imp
    intro d e apart
    apply List.disjoint_left.mpr
    intro x left right
    obtain ⟨_,_,eqD⟩ := List.mem_map.mp left
    obtain ⟨_,_,eqE⟩ := List.mem_map.mp right
    exact apart (congrArg Prod.fst (eqD.trans eqE.symm))

theorem site_at {rows : CNF Nat} {s : Site} (present : s ∈ sites rows) :
    ∃ hi : s.1.1 < rows.length, ∃ hj : s.1.2 < rows[s.1.1].length,
      rows[s.1.1][s.1.2] = s.2 := by
  have loc := site_iff.mp present
  cases raw : rows[s.1.1]? with
  | none => simp [actual,raw] at loc
  | some row =>
    obtain ⟨hi,read⟩ := List.getElem?_eq_some_iff.mp raw
    have lit : row[s.1.2]? = some s.2 := by simpa [actual,raw] using loc
    obtain ⟨hj,found⟩ := List.getElem?_eq_some_iff.mp lit
    subst row
    exact ⟨hi,hj,found⟩

theorem vertex_site {rows : CNF Nat} {v : Vertex} (present : v ∈ (blocks rows).flatten) :
    ∃ s ∈ sites rows, s.1 = v := by
  obtain ⟨row,used,inRow⟩ := List.mem_flatten.mp present
  obtain ⟨⟨r,i⟩,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨index,slot⟩ := block_iff.mp inRow
  have here : actual rows v = some r[v.2] := by
    simp [actual,index,List.mem_zipIdx_iff_getElem?.mp hr,List.getElem?_eq_getElem slot]
  exact ⟨(v,r[v.2]),site_iff.mpr here,rfl⟩

theorem site_vertex_unique {rows : CNF Nat} {s t : Site} (hs : s ∈ sites rows) (ht : t ∈ sites rows)
    (same : s.1 = t.1) : s = t := by
  have eqS := site_iff.mp hs
  have eqT := site_iff.mp ht
  rw [same] at eqS
  exact Prod.ext same (Option.some.inj (eqS.symm.trans eqT))

theorem siteChoice_injective {rows : CNF Nat} (clean : ∀ r ∈ rows, r.Nodup)
    {s t : Site} (hs : s ∈ sites rows) (ht : t ∈ sites rows) (same : siteChoice s = siteChoice t) : s = t := by
  have rowEq : s.1.1 = t.1.1 := congrArg (fun a : Choice => a.1) same
  have litEq : s.2 = t.2 := congrArg (fun a : Choice => a.2) same
  rcases s with ⟨⟨i,j⟩,l⟩
  rcases t with ⟨⟨k,m⟩,v⟩
  change i = k at rowEq
  change l = v at litEq
  subst k
  subst v
  obtain ⟨hi,atJ,readJ⟩ := site_at hs
  obtain ⟨_,atM,readM⟩ := site_at ht
  have nd := clean _ (List.getElem_mem hi)
  have pos := nd.getElem_inj_iff.mp (readJ.trans readM.symm)
  cases pos
  rfl

theorem site_on_row {rows : CNF Nat} {v : Vertex} {i : Fin rows.length}
    (used : v ∈ (blocks rows)[i.val]'(by simp [blocks])) :
    v.1 = i.val ∧ v.2 < rows[i.val].length := by
  apply (block_iff (p := (rows[i.val],i.val))).mp
  simpa [blocks,List.getElem_zipIdx] using used

theorem on_row_site {rows : CNF Nat} (i : Fin rows.length) {l : Literal Nat}
    (used : l ∈ rows[i.val]) :
    ∃ s ∈ sites rows, s.1 ∈ (blocks rows)[i.val]'(by simp [blocks]) ∧
      s.2 = l := by
  obtain ⟨j,hj,read⟩ := List.mem_iff_getElem.mp used
  let s : Site := ((i.val,j),l)
  have site : s ∈ sites rows := site_iff.mpr (by
    simp [actual,List.getElem?_eq_getElem hj,read])
  refine ⟨s,site,?_,rfl⟩
  simpa [blocks,List.getElem_zipIdx] using
    (block_iff (p := (rows[i.val],i.val)) (v := s.1)).mpr ⟨rfl,hj⟩

theorem siteEdges_iff {table : CNF Nat} {rows : CNF Nat} {s t : Site}
    (hs : s ∈ sites rows) (ht : t ∈ sites rows) :
    Adjacent (siteEdges table (sites rows)) s.1 t.1 ↔
      ChoiceMatching.conflict table (siteChoice s) (siteChoice t) = true := by
  have membership {a b : Site} (ha : a ∈ sites rows) (hb : b ∈ sites rows) :
      (a.1,b.1) ∈ siteEdges table (sites rows) ↔
        ChoiceMatching.conflict table (siteChoice a) (siteChoice b) = true := by
    constructor
    · intro edge
      obtain ⟨x,hx,used⟩ := List.mem_flatMap.mp edge
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp used
      have eqA := site_vertex_unique hx ha (congrArg (fun z : Vertex × Vertex => z.1) eq)
      have eqB := site_vertex_unique (List.mem_filter.mp hy).1 hb (congrArg (fun z : Vertex × Vertex => z.2) eq)
      simpa only [eqA,eqB] using (List.mem_filter.mp hy).2
    · intro edge
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,edge⟩)⟩
  exact ⟨fun h => h.elim (membership hs ht).mp
    (fun he => (conflict_symm _ _ _).symm.trans ((membership ht hs).mp he)),
    fun he => Or.inl ((membership hs ht).mpr he)⟩

theorem siteEdges_endpoints {table : CNF Nat} {rows : CNF Nat} {e : Vertex × Vertex}
    (edge : e ∈ siteEdges table (sites rows)) : e.1 ∈ (blocks rows).flatten ∧ e.2 ∈ (blocks rows).flatten := by
  obtain ⟨s,hs,rest⟩ := List.mem_flatMap.mp edge
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp rest
  exact ⟨site_in_blocks hs,site_in_blocks (List.mem_filter.mp ht).1⟩

theorem entries_expand (table : CNF Nat) (rows : CNF Nat) :
    (labeledBoard table rows).2 = (sites rows).map (fun s =>
      (s.1,Sum.inl (ChoiceMatching.label table (siteChoices rows) (siteChoice s)).2.1)) := by
  unfold labeledBoard entries ChoiceMatching.tags siteChoices
  dsimp only
  rw [List.map_map,List.zip_map_right,List.zip_eq_zipWith,List.zipWith_self,List.map_map,List.map_map]
  rfl

abbrev siteLabel (table : CNF Nat) (rows : CNF Nat) (s : Site) : Choice :=
  ChoiceMatching.label table (siteChoices rows) (siteChoice s)

theorem label_of_site {table : CNF Nat} {rows : CNF Nat} {s : Site} (hs : s ∈ sites rows) :
    HasColor (labeledBoard table rows) s.1 (Sum.inl (siteLabel table rows s).2.1) := by
  unfold HasColor
  rw [entries_expand]
  exact List.mem_map_of_mem hs

theorem label_site {table : CNF Nat} {rows : CNF Nat} {v : Vertex} {c : Color}
    (read : HasColor (labeledBoard table rows) v c) :
    ∃ s ∈ sites rows, s.1 = v ∧ Sum.inl (siteLabel table rows s).2.1 = c := by
  rw [HasColor,entries_expand] at read
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp read
  exact ⟨s,hs,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
