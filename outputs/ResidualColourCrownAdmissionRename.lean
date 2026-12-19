import ResidualColourCrownAdmissionCoverage

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open CrownRecovery (rename renameEdge rename_adjacent)

set_option maxHeartbeats 680000

theorem admissions_rename (enc : Nat ↪ Nat) (g : Graph) (ready : Ready (Plan.make g)) :
    Ready (Plan.make (CrownRecovery.rename enc g)) := by
  let p := Plan.make g
  let q := Plan.make (CrownRecovery.rename enc g)
  have core : q.core = p.core.map enc := congrArg Prod.fst (CrownRecovery.rename_layout enc g)
  have stems : q.stems = p.stems.map enc := congrArg Prod.snd (CrownRecovery.rename_layout enc g)
  have coreAt (x : Nat) : enc x ∈ q.core ↔ x ∈ p.core := by simp [core,enc.injective.eq_iff]
  have stemAt (x : Nat) : enc x ∈ q.stems ↔ x ∈ p.stems := by simp [stems,enc.injective.eq_iff]
  have moveTag {x : Nat} (live : x ∈ p.core) : q.tag (enc x) = enc (p.tag x) := by
    change (Plan.make (CrownRecovery.rename enc g)).tag (enc x) = enc ((Plan.make g).tag x)
    rw [Plan.make_tag _ ((coreAt x).mpr live),Plan.make_tag _ live,CrownRecovery.rename_layout]
    exact CrownRecovery.rename_representative enc g (CrownRecovery.layout g) x
  have moveGroup (r : Nat) : q.group (enc r) = (p.group r).map enc := by
    unfold Plan.group
    rw [core,List.filter_map]
    congr 1
    apply List.filter_congr
    intro x hx
    change (q.tag (enc x) == enc r) = (p.tag x == r)
    rw [moveTag hx]
    apply Bool.eq_iff_iff.mpr
    simp [enc.injective.eq_iff]
  have moveQuartet (r : Nat) : q.quartet (enc r) = (p.quartet r).map enc := by
    simp only [Plan.quartet,moveGroup,List.map_take]
  have outVertex {r : Nat} : r ∈ q.output.1 ↔ r ∈ p.output.1.map enc :=
    CrownRecovery.rename_compressed_vertices enc g r
  have outEdge {uv : Edge} : uv ∈ q.output.2 ↔ uv ∈ p.output.2.map (renameEdge enc) :=
    CrownRecovery.rename_compressed_edges enc g uv
  have moveCrossing {left right : List Nat} (works : crossingOK g left right = true) :
      crossingOK (CrownRecovery.rename enc g) (left.map enc) (right.map enc) = true := by
    apply crossing_ok_exact.mpr
    intro x hx y hy apart
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    have moved : misses (CrownRecovery.rename enc g) (enc a) (enc b) (right.map enc) = (misses g a b right).map enc := by
      simp [misses,List.filter_map,Function.comp_def,rename_adjacent]
    rw [moved,List.length_map]
    exact (crossing_ok_exact.mp works) a ha b hb (fun eq => apart (congrArg enc eq))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v vh
    rw [core] at vh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp vh
    obtain ⟨inCore,stable⟩ := ready.tagged x hx
    rw [moveTag hx,moveTag inCore,stable]
    exact ⟨(coreAt _).mpr inCore,rfl⟩
  · intro edge used
    have image : edge ∈ g.2.map (renameEdge enc) := used
    obtain ⟨uv,hu,rfl⟩ := List.mem_map.mp image
    apply Plan.edge_ok_exact.mpr
    rcases Plan.edge_ok_exact.mp (ready.edges uv hu) with ⟨left,right,apart⟩ | ⟨left,right⟩ | ⟨right,left⟩
    · refine Or.inl ⟨(coreAt _).mpr left,(coreAt _).mpr right,?_⟩
      change q.tag (enc uv.1) ≠ q.tag (enc uv.2)
      rw [moveTag left,moveTag right]
      exact fun same => apart (enc.injective same)
    · exact .inr (.inl ⟨(stemAt _).mpr left,fun used => right ((stemAt _).mp used)⟩)
    · exact .inr (.inr ⟨(stemAt _).mpr right,fun used => left ((stemAt _).mp used)⟩)
  · intro s hs a ha b hb
    rw [stems] at hs
    obtain ⟨origin,live,rfl⟩ := List.mem_map.mp hs
    have source {r : Nat} (used : r ∈ q.attachments (enc origin)) :
        ∃ v ∈ p.attachments origin,r = enc v := by
      obtain ⟨x,hx,edge,same⟩ := Plan.attachment_mem.mp used
      rw [core] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [moveTag hy] at same
      exact ⟨p.tag y,Plan.attachment_mem.mpr ⟨y,hy,(rename_adjacent enc g origin y).symm.trans edge,rfl⟩,same.symm⟩
    obtain ⟨ra,raIn,rfl⟩ := source ha
    obtain ⟨rb,rbIn,rfl⟩ := source hb
    exact congrArg enc (ready.attachments origin live ra raIn rb rbIn)
  · intro r hr
    obtain ⟨old,live,rfl⟩ := List.mem_map.mp (outVertex.mp hr)
    rw [moveQuartet,List.length_map]
    exact ready.four old live
  · intro uv hu
    obtain ⟨edge,old,rfl⟩ := List.mem_map.mp (outEdge.mp hu)
    have license := ready.crosses edge old
    obtain ⟨left,right⟩ := ready_scoped ready edge old
    have moveLeft := outVertex.mpr (List.mem_map_of_mem left)
    have moveRight := outVertex.mpr (List.mem_map_of_mem right)
    change crossingOK (CrownRecovery.rename enc g) (pick (q.book q.output.1) (enc edge.1))
      (pick (q.book q.output.1) (enc edge.2)) = true
    rw [pick_from_book moveLeft,pick_from_book moveRight,moveQuartet,moveQuartet]
    rw [pick_from_book left,pick_from_book right] at license
    exact moveCrossing license

theorem renamed_check_exact (enc : Nat ↪ Nat) (g : Graph)
    (h : check (Plan.make g).prepare = true) : check (Plan.make (CrownRecovery.rename enc g)).prepare = true :=
  (check_exact _).mpr (admissions_rename enc g ((check_exact _).mp h))

theorem compressed_renamed_size (enc : Nat ↪ Nat) (g : Graph) :
    (CrownRecovery.compress (CrownRecovery.rename enc g)).1.length = (CrownRecovery.compress g).1.length := by
  let lhs := (CrownRecovery.compress (CrownRecovery.rename enc g)).1
  let rhs := (CrownRecovery.compress g).1.map enc
  have leftUnique : lhs.Nodup := List.nodup_dedup _
  have rightUnique : rhs.Nodup := (List.nodup_dedup _).map enc.injective
  have same : lhs.length = rhs.length := Nat.le_antisymm
    (leftUnique.length_le_of_subset (fun x => (CrownRecovery.rename_compressed_vertices enc g x).mp))
    (rightUnique.length_le_of_subset (fun x => (CrownRecovery.rename_compressed_vertices enc g x).mpr))
  exact same.trans (List.length_map _)

end CanonicalResidual.ColourApexFold.CrownAdmission

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open ColourApexFold.CrownAdmission

set_option maxHeartbeats 500000

attribute [local irreducible] hardGraph

theorem renamed_hard_shrinks (enc : Nat ↪ Nat) (k : Nat) (f : CNF Nat) :
    let g := ColourApexFold.CrownRecovery.rename enc (hardGraph k f)
    tryShrink g = some (ColourApexFold.CrownRecovery.compress g) := by
  let h := hardGraph k f
  let g := ColourApexFold.CrownRecovery.rename enc h
  have frame : Frame h := hard_graph_frame k f
  have scope : ColourApexFold.PairQuotient.ScopedEdges g := by
    intro e he
    have image : e ∈ h.2.map (ColourApexFold.CrownRecovery.renameEdge enc) := he
    obtain ⟨uv,used,rfl⟩ := List.mem_map.mp image
    obtain ⟨left,right⟩ := frame.edges_scoped uv used
    change enc uv.1 ∈ h.1.map enc ∧ enc uv.2 ∈ h.1.map enc
    exact ⟨List.mem_map_of_mem left,List.mem_map_of_mem right⟩
  have normal := prepare_identity (g := g) (frame.vertices_unique.map enc.injective) scope
  have checked : ColourApexFold.CrownAdmission.check (Plan.make g).prepare = true :=
    (ColourApexFold.CrownAdmission.check_exact _).mpr
      (admissions_rename enc h (hard_graph_admitted k f))
  have smaller : (ColourApexFold.CrownRecovery.compress g).1.length < g.1.length := by
    change (ColourApexFold.CrownRecovery.compress (ColourApexFold.CrownRecovery.rename enc h)).1.length < (h.1.map enc).length
    rw [compressed_renamed_size,List.length_map]
    exact try_shrink_progress (hard_graph_shrinks k f)
  change tryShrink g = some (ColourApexFold.CrownRecovery.compress g)
  unfold tryShrink
  rw [normal]
  change (if (ColourApexFold.CrownAdmission.check (Plan.make g).prepare &&
    Decidable.decide ((ColourApexFold.CrownRecovery.compress g).1.length < g.1.length)) then
      some (ColourApexFold.CrownRecovery.compress g) else none) = _
  simp [checked,smaller]

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
