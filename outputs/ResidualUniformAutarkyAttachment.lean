import ResidualUniformAutarkyNative
import ResidualSemanticSupportParityCatalogPermutation

/-! Uniform autarky contraction of a source with any number of certified added rows. -/
namespace CanonicalResidual.UniformAutarky.Attachment

open Cslib.Logic.PL Finset AutarkyWidth
open SemanticSupport.ParityCatalog (RowsInto)

def Paid (core : CNF Nat) (b : Bool) (row : Clause Nat) : Prop :=
  ∃ l ∈ row, l.1 ∉ core.vars ∧ l.2 = b

private theorem occurs {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {l : Literal Nat}
    (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem renamed_mem {name : Nat → Nat} {r : Clause Nat} {l : Literal Nat} (hl : l ∈ r) :
    (name l.1,l.2) ∈ r.relabel name :=
  List.mem_map_of_mem (f := Prod.map name id) hl

private theorem vars_lift {f h : CNF Nat} {name : Nat → Nat} (out : RowsInto (f.relabel name) h)
    {v : Nat} (used : v ∈ f.vars) : name v ∈ h.vars := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨q,hq,perm⟩ := out _ (List.mem_map_of_mem hr)
  exact CNF.mem_vars.mpr ⟨q,hq,s,perm.mem_iff.mp (renamed_mem hl)⟩

private def extend (f h : CNF Nat) (name : Nat → Nat) (a : Finset Nat) : Finset Nat :=
  a.image name ∪ (h.vars.toFinset \ (f.relabel name).vars.toFinset)

private theorem extend_iff {f h : CNF Nat} {name : Nat → Nat} (inj : Function.Injective name)
    {a : Finset Nat} {v : Nat} (used : v ∈ f.vars) :
    name v ∈ extend f h name a ↔ v ∈ a := by
  have core : name v ∈ (f.relabel name).vars := by
    rw [CNF.vars_relabel]
    exact List.mem_map_of_mem used
  simp [extend,core,Finset.mem_image,inj.eq_iff]

private theorem extend_safe {f h : CNF Nat} {name : Nat → Nat} {a : Finset Nat} {b : Bool}
    (inj : Function.Injective name) (safe : Autarky f a (fun _ => b))
    (rows : ∀ r ∈ h, (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r) :
    Autarky h (extend f h name a) (fun _ => b) := by
  intro r hr touched
  rcases rows r hr with ⟨q,hq,perm⟩ | ⟨l,hl,off,sign⟩
  · obtain ⟨l,hl,marked⟩ := touched
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
    obtain ⟨p,hp,yes,bit⟩ := safe q hq ⟨m,hm,(extend_iff inj (occurs hq hm)).mp marked⟩
    exact ⟨(name p.1,p.2),perm.mem_iff.mpr (renamed_mem hp),(extend_iff inj (occurs hq hp)).mpr yes,bit⟩
  · exact ⟨l,hl,Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (occurs hr hl),by simpa using off⟩),sign.symm⟩

private theorem extend_greatest {f h : CNF Nat} {name : Nat → Nat} {b : Bool}
    (inj : Function.Injective name) (out : RowsInto (f.relabel name) h)
    (rows : ∀ r ∈ h, (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r) :
    extend f h name (greatest f b).toFinset ⊆ (greatest h b).toFinset := by
  apply greatest_contains (extend_safe inj (greatest_sound f b) rows)
  intro w hw
  rcases Finset.mem_union.mp hw with hm | hs
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    exact List.mem_toFinset.mpr (vars_lift out (List.mem_toFinset.mp (greatest_within f b hv)))
  · exact (Finset.mem_sdiff.mp hs).1

private theorem root_iff {f h : CNF Nat} {name : Nat → Nat} {b : Bool}
    (inj : Function.Injective name) (out : RowsInto (f.relabel name) h)
    (rows : ∀ r ∈ h, (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r)
    {v : Nat} (used : v ∈ f.vars) :
    name v ∈ (greatest h b).toFinset ↔ v ∈ (greatest f b).toFinset := by
  constructor
  · intro chosen
    let a := f.vars.toFinset.filter fun w => name w ∈ (greatest h b).toFinset
    have safe : Autarky f a (fun _ => b) := by
      intro r hr hit
      obtain ⟨l,hl,marked⟩ := hit
      obtain ⟨q,hq,perm⟩ := out _ (List.mem_map_of_mem hr)
      obtain ⟨m,hm,on,bit⟩ := greatest_sound h b q hq
        ⟨(name l.1,l.2),perm.mem_iff.mp (renamed_mem hl),(Finset.mem_filter.mp marked).2⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hm)
      exact ⟨p,hp,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (occurs hr hp),on⟩,bit⟩
    exact greatest_contains safe (Finset.filter_subset _ _)
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr used,chosen⟩)
  · intro chosen
    exact extend_greatest inj out rows ((extend_iff inj used).mpr chosen)

private theorem retained_core {f h : CNF Nat} {name : Nat → Nat} {b : Bool}
    (inj : Function.Injective name) (out : RowsInto (f.relabel name) h)
    (rows : ∀ r ∈ h, (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r)
    {q : Clause Nat} (hq : q ∈ f) {r : Clause Nat} (hr : r ∈ h) (perm : r.Perm (q.relabel name)) :
    r ∈ step h b ↔ q ∈ step f b := by
  rw [step,step,mem_erase,mem_erase,and_iff_right hr,and_iff_right hq]
  constructor
  · intro keep l hl chosen
    exact keep (name l.1,l.2) (perm.mem_iff.mpr (renamed_mem hl))
      ((root_iff inj out rows (occurs hq hl)).mpr chosen)
  · intro keep l hl chosen
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
    exact keep p hp ((root_iff inj out rows (occurs hq hp)).mp chosen)

private theorem paid_removed {f h : CNF Nat} {name : Nat → Nat} {b : Bool}
    (inj : Function.Injective name) (out : RowsInto (f.relabel name) h)
    (rows : ∀ r ∈ h, (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r)
    {r : Clause Nat} (hr : r ∈ h) (paid : Paid (f.relabel name) b r) : r ∉ step h b := by
  obtain ⟨l,hl,off,_⟩ := paid
  have marked := extend_greatest inj out rows (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr (occurs hr hl),by simpa using off⟩) :
      l.1 ∈ extend f h name (greatest f b).toFinset)
  exact fun keep => (mem_erase.mp keep).2 l hl marked

theorem step_rows {f h : CNF Nat} {name : Nat → Nat} {b : Bool}
    (inj : Function.Injective name) (out : RowsInto (f.relabel name) h)
    (rows : ∀ r ∈ h, (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r) :
    RowsInto (step h b) ((step f b).relabel name) ∧
      RowsInto ((step f b).relabel name) (step h b) := by
  constructor
  · intro r keep
    have hr := (step_sublist h b).subset keep
    rcases rows r hr with ⟨q,hq,perm⟩ | paid
    · exact ⟨_,List.mem_map_of_mem ((retained_core inj out rows hq hr perm).mp keep),perm⟩
    · exact (paid_removed inj out rows hr paid keep).elim
  · intro r keep
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp keep
    have inSource := (step_sublist f b).subset hq
    obtain ⟨s,hs,perm⟩ := out _ (List.mem_map_of_mem inSource)
    exact ⟨s,(retained_core inj out rows inSource hs perm.symm).mpr hq,perm⟩

theorem step_append {f added : CNF Nat} {name : Nat → Nat} {b : Bool}
    (inj : Function.Injective name) (pays : ∀ r ∈ added, Paid (f.relabel name) b r) :
    step (f.relabel name ++ added) b = (step f b).relabel name := by
  let h := f.relabel name ++ added
  have out : RowsInto (f.relabel name) h :=
    fun r hr => ⟨r,List.mem_append_left _ hr,List.Perm.refl _⟩
  have rows (r : Clause Nat) (hr : r ∈ h) :
      (∃ q ∈ f, r.Perm (q.relabel name)) ∨ Paid (f.relabel name) b r := by
    rcases List.mem_append.mp hr with core | extra
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp core
      exact .inl ⟨q,hq,List.Perm.refl _⟩
    · exact .inr (pays r extra)
  let keep := fun r => !touches (greatest h b) r
  have gone : added.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr stays
    have used := List.mem_append_right (f.relabel name) hr
    exact paid_removed inj out rows used (pays r hr) (List.mem_filter.mpr ⟨used,stays⟩)
  change h.filter keep = (step f b).relabel name
  rw [show h = f.relabel name ++ added from rfl,List.filter_append,gone,List.append_nil]
  change ((f.map (Clause.relabel name)).filter keep) = (step f b).map (Clause.relabel name)
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  have used : r.relabel name ∈ h := List.mem_append_left added (List.mem_map_of_mem hr)
  have preserves := retained_core inj out rows hr used (List.Perm.refl _)
  simpa only [step,erase,List.mem_filter,used,hr,true_and,keep,Function.comp_apply] using preserves

end CanonicalResidual.UniformAutarky.Attachment
