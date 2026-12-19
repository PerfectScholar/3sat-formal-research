import ResidualCNFParityEliminationMatchingDeficitInput

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ConflictTransversal
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color HasColor Exception)
open ChoicePair (Choice)

set_option maxHeartbeats 3400000
set_option maxRecDepth 12500

private theorem degree_bound {table : CNF Nat} {rows : CNF Nat}
    (clean : ∀ r ∈ rows, r.Nodup)
    (safe : respectsConflicts table (ChoiceMatching.tags table (siteChoices rows)) = true)
    (cap : ThreePerLabel table (siteChoices rows)) :
    TwoNeighbors (labeledBoard table rows).1 := by
  classical
  intro v
  by_cases visible : v ∈ (blocks rows).flatten
  · obtain ⟨s,hs,rfl⟩ := vertex_site visible
    let others := (sites rows).toFinset.filter
      (fun t => ChoiceMatching.conflict table (siteChoice s) (siteChoice t) = true)
    let names := others.image Prod.fst
    let res := labelFibre table (siteChoices rows) (siteLabel table rows s)
    have own : siteChoice s ∈ res :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hs),rfl⟩
    have closer : others.image siteChoice ⊆ res.erase (siteChoice s) := by
      intro a there
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp there
      obtain ⟨tLive,edge⟩ := Finset.mem_filter.mp ht
      have nd : siteChoice t ≠ siteChoice s := by
        intro same
        rw [same] at edge
        simp [ChoiceMatching.conflict] at edge
      have tSeen := List.mem_toFinset.mp tLive
      have same := (respectsConflicts_exact _ _).mp safe _ (List.mem_map_of_mem hs) _
        (List.mem_map_of_mem tSeen) edge
      exact Finset.mem_erase.mpr ⟨nd,Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map_of_mem tSeen),same.symm⟩⟩
    have mapInj : Set.InjOn siteChoice others := by
      intro a ha b hb eq
      exact siteChoice_injective clean (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) eq
    have count : names.card ≤ 2 := by
      have taken : names.card ≤ others.card := Finset.card_image_le
      have sizes := Finset.card_le_card closer
      rw [Finset.card_image_of_injOn mapInj,Finset.card_erase_of_mem own] at sizes
      have rss := cap (siteLabel table rows s)
      change res.card ≤ 3 at rss
      omega
    refine ⟨names.toList,by simpa using count,?_⟩
    intro w linked
    have found : w ∈ (blocks rows).flatten := by
      rcases linked with forward | back
      · exact (siteEdges_endpoints forward).2
      · exact (siteEdges_endpoints back).1
    obtain ⟨t,ht,rfl⟩ := vertex_site found
    have conflict := (siteEdges_iff hs ht).mp linked
    exact Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ht,conflict⟩))
  · refine ⟨[],by decide,?_⟩
    intro w linked
    exfalso
    rcases linked with forward | back
    · exact visible (siteEdges_endpoints forward).1
    · exact visible (siteEdges_endpoints back).2

theorem labeledBoard_shape {table : CNF Nat} {rows : CNF Nat}
    (width : ∀ r ∈ rows, r.length ≤ 3) (clean : ∀ r ∈ rows, r.Nodup)
    (injectivePorts : ∀ {a b}, a ∈ siteChoices rows → b ∈ siteChoices rows → a.2.1 = b.2.1 → a = b)
    (safe : respectsConflicts table (ChoiceMatching.tags table (siteChoices rows)) = true)
    (cap : ThreePerLabel table (siteChoices rows)) :
    ClassRelaxation.Shape (labeledBoard table rows) := by
  have finBound : Bounded (labeledBoard table rows).1 := by
    refine ⟨?_,blocks_partition rows,fun _ => siteEdges_endpoints,degree_bound clean safe cap⟩
    intro B used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
    have source := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hd)
    simpa [block] using width _ source
  refine ⟨finBound,?_,?_,?_,?_⟩
  · intro v
    constructor
    · intro present
      obtain ⟨s,hs,rfl⟩ := vertex_site present
      exact ⟨_,label_of_site hs⟩
    · rintro ⟨c,col⟩
      obtain ⟨s,hs,rflavor,_⟩ := label_site col
      exact rflavor ▸ site_in_blocks hs
  · intro v c d first second
    obtain ⟨s,hs,sv,sc⟩ := label_site first
    obtain ⟨t,ht,tv,td⟩ := label_site second
    obtain rfl := site_vertex_unique hs ht (sv.trans tv.symm)
    exact sc.symm.trans td
  · intro v w c d first second edge
    obtain ⟨s,hs,rfl,sc⟩ := label_site first
    obtain ⟨t,ht,rfl,td⟩ := label_site second
    have equal := (respectsConflicts_exact _ _).mp safe _ (List.mem_map_of_mem hs)
      _ (List.mem_map_of_mem ht) ((siteEdges_iff hs ht).mp edge)
    exact sc.symm.trans ((congrArg (fun a : Choice => Sum.inl a.2.1) equal).trans td)
  · intro c v w x y a b
    obtain ⟨s,hs,rfl,sc⟩ := label_site a.2.1
    obtain ⟨t,ht,rfl,tc⟩ := label_site a.2.2.1
    obtain ⟨u,hu,rfl,uc⟩ := label_site b.2.1
    obtain ⟨z,hz,rfl,zc⟩ := label_site b.2.2.1
    have fibre {p : Site} (hp : p ∈ sites rows)
        (pc : Sum.inl (siteLabel table rows p).2.1 = c) :
        siteChoice p ∈ labelFibre table (siteChoices rows) (siteLabel table rows s) := by
      have src := List.mem_map_of_mem (f := siteChoice) hs
      have dst := List.mem_map_of_mem (f := siteChoice) hp
      have eq := injectivePorts (representative_live (table := table) dst).1
        (representative_live (table := table) src).1 (Sum.inl.inj (pc.trans sc.symm))
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr dst,eq⟩
    have differentST : siteChoice s ≠ siteChoice t :=
      fun eq => a.1 (congrArg Prod.fst (siteChoice_injective clean hs ht eq))
    have differentUZ : siteChoice u ≠ siteChoice z :=
      fun eq => b.1 (congrArg Prod.fst (siteChoice_injective clean hu hz eq))
    have first := fun edge => a.2.2.2 ((siteEdges_iff hs ht).mpr edge)
    have second := fun edge => b.2.2.2 ((siteEdges_iff hu hz).mpr edge)
    rcases one_compatible_pair safe cap (fibre hs sc) (fibre ht tc) (fibre hu uc) (fibre hz zc)
      differentST differentUZ first second with forward | reverse
    · exact Or.inl ⟨congrArg Prod.fst (siteChoice_injective clean hs hu forward.1),
        congrArg Prod.fst (siteChoice_injective clean ht hz forward.2)⟩
    · exact Or.inr ⟨congrArg Prod.fst (siteChoice_injective clean hs hz reverse.1),
        congrArg Prod.fst (siteChoice_injective clean ht hu reverse.2)⟩

theorem labeledBoard_exact (table : CNF Nat) (rows : CNF Nat) :
    HasTransversal (labeledBoard table rows).1 ↔
      ChoicePair.Model (rows.zipIdx,ChoicePair.initialRelation table (ChoicePair.options rows.zipIdx)) := by
  classical
  constructor
  · rintro ⟨hit,meets,independent⟩
    have repr (i : Fin rows.length) :
        ∃ s ∈ sites rows, s.1.1 = i.val ∧ s.2 ∈ rows[i.val] ∧ hit s.1 = true := by
      have bound : i.val < (blocks rows).length := by simp [blocks]
      obtain ⟨v,hv,live⟩ := meets (blocks rows)[i.val] (List.getElem_mem bound)
      obtain ⟨atRow,slot⟩ := site_on_row hv
      have fetched : actual rows v = some rows[i.val][v.2] := by
        simp [actual,atRow,List.getElem?_eq_getElem slot]
      exact ⟨(v,rows[i.val][v.2]),site_iff.mpr fetched,atRow,List.getElem_mem slot,live⟩
    let pick (i : Fin rows.length) := (repr i).choose
    let w (j : Nat) : Literal Nat := if h : j < rows.length then (pick ⟨j,h⟩).2 else (0,false)
    have chosen (i : Fin rows.length) : w i.val = (pick i).2 := by
      simp [w,i.isLt]
    have forRow (d : ChoicePair.Domain) (hd : d ∈ rows.zipIdx) :
        ∃ s ∈ sites rows, siteChoice s = ChoicePair.offer d (w d.2) ∧ w d.2 ∈ d.1 ∧ hit s.1 = true := by
      obtain ⟨hi,read⟩ := ChoiceMatching.read_zip hd
      let i : Fin rows.length := ⟨d.2,hi⟩
      obtain ⟨seen,atRow,literal,enabled⟩ := (repr i).choose_spec
      refine ⟨pick i,seen,Prod.ext atRow (chosen i).symm,?_,enabled⟩
      rw [chosen i]
      exact read ▸ literal
    refine ⟨w,fun d hd => (forRow d hd).choose_spec.2.2.1,?_⟩
    intro d hd e he diff
    obtain ⟨s,hs,sd,sdLit,liveS⟩ := forRow d hd
    obtain ⟨t,ht,te,teLit,liveT⟩ := forRow e he
    apply (ChoicePair.allowed_initialized ..).mpr
    refine ⟨ChoicePair.offer_mem hd sdLit,ChoicePair.offer_mem he teLit,?_⟩
    cases compat : ChoicePath.compatible table (w d.2) (w e.2)
    · exfalso
      have bad : ChoiceMatching.conflict table (siteChoice s) (siteChoice t) = true := by
        simp [ChoiceMatching.conflict,sd,te,ChoicePair.offer,diff,compat]
      rcases (siteEdges_iff hs ht).mpr bad with left | right
      · exact Bool.false_ne_true ((independent _ left liveS).symm.trans liveT)
      · exact Bool.false_ne_true ((independent _ right liveT).symm.trans liveS)
    · exact compat
  · rintro ⟨w,offered,compatible⟩
    let hit (v : Vertex) : Bool := actual rows v == some (w v.1)
    refine ⟨hit,?_,?_⟩
    · intro row used
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp used
      let i : Fin rows.length := ⟨j,by simpa [labeledBoard,blocks] using hj⟩
      have option := offered (rows[i.val],i.val) (ChoiceMatching.at_zip rows i)
      obtain ⟨s,hs,inRow,value⟩ := on_row_site i option
      have position := (site_on_row inRow).1
      exact ⟨s.1,inRow,by simp [hit,site_iff.mp hs,position,value]⟩
    · rintro ⟨v,u⟩ edge picksV
      apply Bool.eq_false_iff.mpr
      intro picksU
      have locV : actual rows v = some (w v.1) := beq_iff_eq.mp picksV
      have locU : actual rows u = some (w u.1) := beq_iff_eq.mp picksU
      let s : Site := (v,w v.1)
      let t : Site := (u,w u.1)
      have hs : s ∈ sites rows := site_iff.mpr locV
      have ht : t ∈ sites rows := site_iff.mpr locU
      have blocked := (siteEdges_iff hs ht).mp (Or.inl edge)
      have info := Bool.and_eq_true_iff.mp blocked
      have different : v.1 ≠ u.1 := bne_iff_ne.mp info.1
      obtain ⟨hi,_,_⟩ := site_at hs
      obtain ⟨hj,_,_⟩ := site_at ht
      have avail := compatible (rows[v.1],v.1) (ChoiceMatching.at_zip rows ⟨v.1,hi⟩)
        (rows[u.1],u.1) (ChoiceMatching.at_zip rows ⟨u.1,hj⟩) different
      have yes := (ChoicePair.allowed_initialized ..).mp avail |>.2.2
      have bad := info.2
      change (!ChoicePath.compatible table (w v.1) (w u.1)) = true at bad
      change ChoicePath.compatible table (w v.1) (w u.1) = true at yes
      rw [Bool.not_eq_true',yes] at bad
      contradiction

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
