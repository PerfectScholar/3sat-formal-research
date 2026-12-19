import ModThreeMixedDemandFixedImage

/-! A single Boolean sign per source name represents all conflicts between
its positive and negative occurrences. Keep the selected occurrences as
the visible interface. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSharedSign

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (Vertex Site sites blocks)
open DemandFixedImage (label within forbids)
open PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

def selectedName (i : Nat) : Nat := 2*i
def signName (i : Nat) : Nat := 2*i+1

def link (s : Site) : Clause Nat := [(selectedName (label s.1),false),(signName s.2.1,s.2.2)]

def blockFrame (f : CNF Nat) : CNF Nat := ((blocks f).flatMap within).map forbids

def frame (f : CNF Nat) : CNF Nat :=
  (sites f).map link ++ (blockFrame f).relabel selectedName

def demands (f : CNF Nat) : ExclusiveChoice.Demands :=
  (DemandFixedImage.demands f).map (List.map selectedName)

def job (f : CNF Nat) : DemandFixedImage.Job := (frame f,demands f)

private theorem links_eval (f : CNF Nat) (b : Nat → Bool) :
    CNF.eval b ((sites f).map link) = true ↔
      ∀ s ∈ sites f,b (selectedName (label s.1)) = true → b (signName s.2.1) = s.2.2 := by
  rw [CNF.eval_map_eq_true_iff]
  apply forall₂_congr
  intro s _
  cases on : b (selectedName (label s.1)) <;>
    simp [link,Clause.eval_cons,Literal.eval,on]

private theorem edges_eval (es : List (Vertex × Vertex)) (a : Nat → Bool) :
    CNF.eval a (es.map forbids) = true ↔
      ∀ e ∈ es,a (label e.1) = true → a (label e.2) = false := by
  rw [CNF.eval_map_eq_true_iff]
  apply forall₂_congr
  intro e _
  cases on : a (label e.1) <;> simp [forbids,Clause.eval_cons,Literal.eval,on]

theorem explicit_frame (f : CNF Nat) (a : Nat → Bool) :
    (DemandFixedImage.frame f).eval a = true ↔
      ConflictTransversal.Independent (a ∘ label) (ConflictTransversal.encode f).2 ∧
        (blockFrame f).eval a = true := by
  rw [DemandFixedImage.frame,DemandFixedImage.edges,List.map_append,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_left'
  exact edges_eval _ a

theorem explicit_frame_edges (f : CNF Nat) (a : Nat → Bool) :
    (DemandFixedImage.frame f).eval a = true ↔
      ∀ e ∈ DemandFixedImage.edges f,a (label e.1) = true → a (label e.2) = false :=
  edges_eval _ a

private def signWord (f : CNF Nat) (a : Nat → Bool) (x : Nat) : Bool :=
  (sites f).any (fun s => (s.2.1 == x) && s.2.2 && a (label s.1))

private def extend (f : CNF Nat) (a : Nat → Bool) (i : Nat) : Bool :=
  if i%2 = 0 then a (i/2) else signWord f a (i/2)

private theorem extend_selected (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    extend f a (selectedName i) = a i := by
  unfold extend selectedName
  rw [ite_eq_left (show 2*i%2 = 0 by omega),show 2*i/2 = i by omega]

private theorem extend_sign (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    extend f a (signName i) = signWord f a i := by
  unfold extend signName
  rw [ite_eq_right (show (2*i+1)%2 ≠ 0 by omega),show (2*i+1)/2 = i by omega]

theorem frame_projection (f : CNF Nat) (a : Nat → Bool) :
    (DemandFixedImage.frame f).eval a = true ↔
      ∃ b : Nat → Bool,(frame f).eval b = true ∧ ∀ i,b (selectedName i) = a i := by
  rw [explicit_frame]
  constructor
  · rintro ⟨independent,localModel⟩
    refine ⟨extend f a,?_,extend_selected f a⟩
    rw [frame,CNF.eval_append,Bool.and_eq_true,links_eval,CNF.eval_relabel]
    have back : extend f a ∘ selectedName = a := funext (extend_selected f a)
    refine ⟨?_,by rwa [back]⟩
    intro s seen active
    rw [extend_selected] at active
    rw [extend_sign]
    cases sign : s.2.2
    · apply Bool.eq_false_iff.mpr
      intro existsOn
      obtain ⟨t,used,found⟩ := List.any_eq_true.mp existsOn
      obtain ⟨⟨same,pos⟩,on⟩ := (by
        simpa only [Bool.and_eq_true,beq_iff_eq] using found :
        (t.2.1 = s.2.1 ∧ t.2.2 = true) ∧ a (label t.1) = true)
      have edge := ConflictTransversal.edge_iff.mpr
        ⟨t.2,s.2,ConflictTransversal.site_iff.mp used,ConflictTransversal.site_iff.mp seen,pos,sign,same⟩
      exact Bool.false_ne_true ((independent (t.1,s.1) edge on).symm.trans active)
    · exact List.any_eq_true.mpr ⟨s,seen,by simp [sign,active]⟩
  · rintro ⟨b,model,agrees⟩
    rw [frame,CNF.eval_append,Bool.and_eq_true,links_eval,CNF.eval_relabel] at model
    have back : b ∘ selectedName = a := funext agrees
    refine ⟨?_,by simpa only [back] using model.2⟩
    rintro ⟨u,v⟩ edge on
    apply Bool.eq_false_iff.mpr
    intro off
    obtain ⟨l,m,left,right,pos,neg,same⟩ := ConflictTransversal.edge_iff.mp edge
    have yes := model.1 (u,l) (ConflictTransversal.site_iff.mpr left) ((agrees _).trans on)
    have no := model.1 (v,m) (ConflictTransversal.site_iff.mpr right) ((agrees _).trans off)
    change b (signName l.1) = l.2 at yes
    change b (signName m.1) = m.2 at no
    rw [same,pos] at yes
    rw [neg] at no
    exact Bool.false_ne_true (no.symm.trans yes)

theorem models_projection (f : CNF Nat) (a : Nat → Bool) :
    DemandFixedImage.Models (DemandFixedImage.encode f) a ↔
      ∃ b : Nat → Bool,DemandFixedImage.Models (job f) b ∧ ∀ i,b (selectedName i) = a i := by
  have hits {b : Nat → Bool} (agree : ∀ i,b (selectedName i) = a i) :
      (∀ xs ∈ demands f,ExclusiveChoice.Hits xs b) ↔
        ∀ xs ∈ DemandFixedImage.demands f,ExclusiveChoice.Hits xs a := by
    constructor
    · intro all xs used
      obtain ⟨_,selected,on⟩ := all _ (List.mem_map_of_mem used)
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp selected
      exact ⟨i,hi,(agree i).symm.trans on⟩
    · intro all ys used
      obtain ⟨xs,here,rfl⟩ := List.mem_map.mp used
      obtain ⟨i,hi,on⟩ := all xs here
      exact ⟨selectedName i,List.mem_map_of_mem hi,(agree i).trans on⟩
  constructor
  · rintro ⟨model,old⟩
    obtain ⟨b,good,agree⟩ := (frame_projection f a).mp model
    exact ⟨b,⟨good,(hits agree).mpr old⟩,agree⟩
  · rintro ⟨b,⟨model,new⟩,agree⟩
    exact ⟨(frame_projection f a).mpr ⟨b,model,agree⟩,(hits agree).mp new⟩

theorem job_exact (f : CNF Nat) :
    DemandFixedImage.Satisfiable (job f) ↔ DemandFixedImage.Satisfiable (DemandFixedImage.encode f) := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ selectedName,(models_projection f _).mpr ⟨b,model,fun _ => rfl⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,good,_⟩ := (models_projection f a).mp model
    exact ⟨b,good⟩

theorem pair_query_exact (f : CNF Nat) (u v : Nat) :
    (∃ b : Nat → Bool,(frame f).eval b = true ∧ b (selectedName u) = true ∧ b (selectedName v) = true) ↔
      ∃ a : Nat → Bool,(DemandFixedImage.frame f).eval a = true ∧ a u = true ∧ a v = true := by
  constructor
  · rintro ⟨b,model,left,right⟩
    exact ⟨b ∘ selectedName,(frame_projection f _).mpr ⟨b,model,fun _ => rfl⟩,left,right⟩
  · rintro ⟨a,model,left,right⟩
    obtain ⟨b,good,agree⟩ := (frame_projection f _).mp model
    exact ⟨b,good,(agree u).trans left,(agree v).trans right⟩

theorem sites_count (f : CNF Nat) : (sites f).length = f.flatten.length := by
  rw [← ConflictTransversal.sites_values,List.length_map]

theorem frame_count (f : CNF Nat) :
    (frame f).length = f.flatten.length + ((blocks f).flatMap within).length := by
  simp [frame,blockFrame,CNF.relabel,sites_count]

theorem frame_width (f : CNF Nat) : ∀ c ∈ frame f,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with linked | blocked
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp linked
    exact le_rfl
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp blocked
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
    exact le_rfl

theorem compatible_eq (f : CNF Nat) (u v : Nat) :
    DemandSupport.compatible (build (frame f)) (selectedName u) (selectedName v) =
      DemandSupport.compatible (build (DemandFixedImage.frame f)) u v := by
  apply Bool.eq_iff_iff.mpr
  rw [DemandSupport.compatible_exact (frame_width f),DemandSupport.compatible_exact (DemandFixedImage.frame_width f)]
  exact pair_query_exact f u v

theorem support_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    DemandSupport.step (build (frame f)) (demands f) = demands f := by
  have rewrite : DemandSupport.step (build (frame f)) (demands f) =
      (DemandSupport.step (build (DemandFixedImage.frame f)) (DemandFixedImage.demands f)).map
        (List.map selectedName) := by
    unfold DemandSupport.step demands
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro xs _
    simp only [Function.comp_def,List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    simp only [DemandSupport.supported,List.all_map,List.any_map,Function.comp_def,compatible_eq]
  rw [rewrite,DemandFixedImage.support_fixed shape]
  rfl

theorem plan_exists_eq (f : CNF Nat) (xs ys : ExclusiveChoice.Scope) :
    (DemandFunction.plan (build (frame f)) (xs.map selectedName) (ys.map selectedName)).isSome =
      (DemandFunction.plan (build (DemandFixedImage.frame f)) xs ys).isSome := by
  have neighbors (i : Nat) : DemandFunction.neighbors (build (frame f)) (ys.map selectedName) (selectedName i) =
      (DemandFunction.neighbors (build (DemandFixedImage.frame f)) ys i).map selectedName := by
    simp only [DemandFunction.neighbors,List.filter_map,Function.comp_def,compatible_eq]
    exact List.dedup_map_of_injective (by intro x y eq; unfold selectedName at eq; omega) _
  apply Bool.eq_iff_iff.mpr
  rw [DemandFunction.plan_width_iff,DemandFunction.plan_width_iff,List.forall_mem_map]
  simp only [neighbors,List.length_map]

theorem function_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    DemandFunction.step (DemandFunction.setup (frame f) (demands f)) ([],demands f) = ([],demands f) := by
  have noSelect : DemandFunction.select (DemandFunction.setup (frame f) (demands f)) ([],demands f) = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    rintro ⟨ys,cs⟩ booked
    obtain ⟨hy,xs,hx,ne,plan⟩ := DemandFunction.select_spec booked
    obtain ⟨x,oldX,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,oldY,rfl⟩ := List.mem_map.mp hy
    have distinct : x ≠ y := fun eq => ne (congrArg (List.map selectedName) eq)
    change DemandFunction.plan (build (frame f ++ [])) (x.map selectedName) (y.map selectedName) = some cs at plan
    rw [List.append_nil] at plan
    have eq := plan_exists_eq f x y
    rw [plan,DemandFixedImage.no_plan shape oldX oldY distinct] at eq
    contradiction
  simp only [DemandFunction.step,noSelect,Option.elim_none]

private theorem flatMap_count_le {A B : Type} (xs : List A) (emit : A → List B) (cap : Nat)
    (bounded : ∀ x ∈ xs,(emit x).length ≤ cap) : (xs.flatMap emit).length ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bounded x List.mem_cons_self
    have rest := ih (fun y seen => bounded y (List.mem_cons_of_mem _ seen))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem frame_count_le {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) :
    (frame f).length ≤ 12*f.length := by
  have links : f.flatten.length ≤ f.length*3 := by
    simpa only [List.flatMap_id] using flatMap_count_le f id 3 small
  have localCount : ((blocks f).flatMap within).length ≤ (blocks f).length*9 := by
    apply flatMap_count_le
    intro b used
    obtain ⟨r,i,source,rfl⟩ := DemandFixedImage.from_block used
    have size : (ConflictTransversal.block (r,i)).length ≤ 3 := by
      simpa [ConflictTransversal.block] using small r (List.mem_of_getElem? source)
    have bound : (within (ConflictTransversal.block (r,i))).length ≤ (ConflictTransversal.block (r,i)).length*3 := by
      apply flatMap_count_le
      intro u _
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans size
    omega
  rw [frame_count]
  rw [show (blocks f).length = f.length by simp [blocks]] at localCount
  omega

def reduce (f : CNF Nat) : DemandFixedImage.Job := job (SupportBlindReduction.reduceThreeSAT f)

theorem reduce_exact (f : CNF Nat) : DemandFixedImage.Satisfiable (reduce f) ↔ f ∈ ThreeSAT :=
  (job_exact _).trans (DemandFixedImage.reduce_exact f)

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSharedSign
