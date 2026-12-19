import ResidualScopeGuardStarTriangleFreeRawSharedPads

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

open Cslib.Logic.PL
open Padding (Gadget freshName pad)
open LinearEncoding (original)

private theorem copy_untagged (s : Site) (b : Bool) : tagged (copy s,b) = false := by
  apply Bool.eq_false_iff.mpr
  unfold tagged copy
  simp

private theorem original_untagged (v : Nat) (b : Bool) : tagged (original v,b) = false := by
  apply Bool.eq_false_iff.mpr
  intro falseTag
  have bad : (2*v)%4 = 3 := beq_iff_eq.mp falseTag
  omega

private theorem port_tagged (g : Gadget) (c : Nat) : tagged (sharedPort g c) = true := by
  simp [tagged,sharedPort,Padding.newName_tag]

private theorem port_allowed (g : Gadget) (c : Nat) : allowed g (sharedPort g c) = true := by
  simp [allowed,isPort,sharedPort,(Padding.freshName_decode g c g.portBound).2]

private theorem port_colour (g : Gadget) (c : Nat) : colourOf g (sharedPort g c) = c :=
  (Padding.freshName_decode g c g.portBound).1

private theorem frame_ordinary {g : Gadget} {paint : Site → Nat} {f : CNF Nat}
    {r : Clause Nat} (hr : r ∈ frame g paint f) : attachment r = false := by
  rcases List.mem_append.mp hr with coreRow | linkRow
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp coreRow
    simp [attachment,core,copy_untagged]
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp linkRow
    simp [attachment,sharedLink,baseLink,copy_untagged]

private theorem pad_tagged {g : Gadget} {r : Clause Nat} {c : Nat} (hr : r ∈ pad g c) :
    attachment r = true := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨⟨v,b⟩,_,rfl⟩ := List.mem_map.mp hl
  simp [tagged,Padding.newName_tag]

private theorem partition_encode (g : Gadget) (paint : Site → Nat) (f : CNF Nat) :
    body (SharedPads.encode g paint f) = frame g paint f ∧
      attachments (SharedPads.encode g paint f) = (palette paint f).flatMap (pad g) := by
  let main := frame g paint f
  let annex := (palette paint f).flatMap (pad g)
  have noTag (r : Clause Nat) (hr : r ∈ main) : attachment r = false := frame_ordinary hr
  have allTags (r : Clause Nat) (hr : r ∈ annex) : attachment r = true := by
    obtain ⟨c,_,used⟩ := List.mem_flatMap.mp hr
    exact pad_tagged used
  change (main ++ annex).filter (fun r => !attachment r) = main ∧
    (main ++ annex).filter attachment = annex
  have bodyKeeps : main.filter (fun r => !attachment r) = main :=
    List.filter_eq_self.mpr (fun r hr => by simp [noTag r hr])
  have bodyDrops : annex.filter (fun r => !attachment r) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [allTags r hr])
  have annexDrops : main.filter attachment = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [noTag r hr])
  have annexKeeps : annex.filter attachment = annex := List.filter_eq_self.mpr allTags
  simp only [List.filter_append,bodyKeeps,bodyDrops,annexKeeps,annexDrops,List.append_nil,List.nil_append,and_self]

private theorem frame_allowed {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {r : Clause Nat}
    (hr : r ∈ frame g paint f) : ∀ l ∈ r,allowed g l = true := by
  rcases List.mem_append.mp hr with coreRow | linkRow
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp coreRow
    intro l used
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [allowed,copy_untagged]
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp linkRow
    intro l used
    simp only [sharedLink,baseLink,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false] at used
    rcases used with rfl | rfl | rfl
    · simp [allowed,copy_untagged]
    · simp [allowed,original_untagged]
    · exact port_allowed g (paint s)

private theorem colour_iff_palette {g : Gadget} {paint : Site → Nat} {f : CNF Nat} {c : Nat} :
    c ∈ colours g (frame g paint f) ↔ c ∈ palette paint f := by
  constructor
  · intro used
    obtain ⟨l,take,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨row,inFrame,inside⟩ := List.mem_flatten.mp (List.mem_filter.mp take).1
    have tag := (List.mem_filter.mp take).2
    rcases List.mem_append.mp inFrame with coreRow | linkRow
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp coreRow
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl <;> simp [copy_untagged] at tag
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp linkRow
      simp only [sharedLink,baseLink,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
        or_false] at inside
      rcases inside with rfl | rfl | rfl
      · simp [copy_untagged] at tag
      · simp [original_untagged] at tag
      · rw [port_colour]
        exact List.mem_dedup.mpr (List.mem_map_of_mem hs)
  · intro used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    apply List.mem_dedup.mpr
    refine List.mem_map.mpr ⟨sharedPort g (paint s),?_,port_colour g (paint s)⟩
    refine List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨sharedLink g paint s,?_,?_⟩,port_tagged g _⟩
    · exact List.mem_append_right _ (List.mem_map_of_mem hs)
    · simp [sharedLink]

private theorem strip_frame (g : Gadget) (paint : Site → Nat) (f : CNF Nat) :
    strip g (frame g paint f) = bare f := by
  have onCore : ∀ p ∈ f.zipIdx, rewriteRow g (core p) = some (core p) := by
    intro p _
    simp [rewriteRow,core,copy_untagged]
  have onLink : ∀ s ∈ sites f,rewriteRow g (sharedLink g paint s) = some (baseLink s) := by
    intro s _
    have same : ((sharedPort g (paint s)).2 != g.port.2) = false := by simp [sharedPort]
    simp [sharedLink,rewriteRow,baseLink,copy_untagged,original_untagged,port_tagged,same]
  unfold strip frame bare
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have left : List.filterMap (rewriteRow g ∘ core) f.zipIdx = List.map core f.zipIdx :=
    List.filterMap_eq_map_iff_forall_eq_some.mpr onCore
  have right : List.filterMap (rewriteRow g ∘ sharedLink g paint) (sites f) = List.map baseLink (sites f) :=
    List.filterMap_eq_map_iff_forall_eq_some.mpr onLink
  rw [left,right]

theorem extract_encode (g : Gadget) (paint : Site → Nat) (f : CNF Nat) :
    extract g (SharedPads.encode g paint f) = some (bare f) := by
  obtain ⟨main,annex⟩ := partition_encode g paint f
  have checked : check g (SharedPads.encode g paint f) = true := by
    apply check_exact.mpr
    rw [main,annex]
    refine ⟨fun _ hr => frame_allowed hr, ?_,?_⟩
    · intro r hr
      obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp hr
      exact List.mem_flatMap.mpr ⟨c,colour_iff_palette.mp hc,used⟩
    · intro r hr
      obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp hr
      exact List.mem_flatMap.mpr ⟨c,colour_iff_palette.mpr hc,used⟩
  simp [extract,checked,main,strip_frame]

theorem extract_compactThreeSAT (g : Gadget) (f : CNF Nat) :
    extract g (compactThreeSAT g f) = some (bare (boundedSource f)) :=
  extract_encode g _ _

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

