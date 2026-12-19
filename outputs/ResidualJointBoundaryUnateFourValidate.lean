import ResidualJointBoundaryUnateFour

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour

open Cslib.Logic.PL

set_option maxHeartbeats 1000000
set_option maxRecDepth 13500

abbrev Word := List Nat
abbrev Table := List Word
abbrev Split := Table × Table

def sets (t : Table) : Board := t.toFinset.image List.toFinset

theorem mem_sets {t : Table} {s : Row} : s ∈ sets t ↔ ∃ r ∈ t,r.toFinset = s := by
  simp [sets]

def canon (v r : Word) : Word := v.filter r.contains

def Canonical (v r : Word) : Prop := canon v r = r

def CanonicalTable (v : Word) (t : Table) : Prop := t.Nodup ∧ ∀ r ∈ t,Canonical v r

theorem mem_canon {v r : Word} {x : Nat} : x ∈ canon v r ↔ x ∈ v ∧ x ∈ r := by
  simp [canon]

theorem canon_stable (v r : Word) : Canonical v (canon v r) := by
  unfold Canonical
  apply List.filter_congr
  intro x used
  simp [mem_canon,used]

theorem canon_eq_of_set_eq {v a b : Word} (ca : Canonical v a) (cb : Canonical v b)
    (same : a.toFinset = b.toFinset) : a = b := by
  rw [← ca,← cb]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,← List.mem_toFinset, same]

theorem canonical_nodup {v r : Word} (known : Canonical v r) (unique : v.Nodup) : r.Nodup := by
  rw [← known]
  exact List.Nodup.filter _ unique

theorem canonical_filter {v r : Word} (known : Canonical v r) (test : Nat → Bool) :
    Canonical v (r.filter test) := by
  change v.filter (r.filter test).contains = r.filter test
  conv_rhs => rw [← known]
  simp only [canon,List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter,and_comm]

theorem card_sets {v : Word} {t : Table} (well : CanonicalTable v t) :
    (sets t).card = t.length := by
  rw [sets,Finset.card_image_of_injOn,List.toFinset_card_of_nodup well.1]
  intro a ka b kb same
  exact canon_eq_of_set_eq (well.2 a (List.mem_toFinset.mp ka))
    (well.2 b (List.mem_toFinset.mp kb)) same

private theorem cross_count {l r : Board} (disjoint : ∀ s ∈ l,∀ t ∈ r,Disjoint s t) :
    (product l r).card = l.card * r.card := by
  rw [product,Finset.card_image_of_injOn,Finset.card_product]
  rintro ⟨a,b⟩ hAB ⟨c,d⟩ hCD same
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hAB
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hCD
  change a ∪ b = c ∪ d at same
  have left : a = c := by
    ext v
    constructor
    · intro hv
      have seen := same ▸ Finset.mem_union_left b hv
      exact (Finset.mem_union.mp seen).resolve_right (Finset.disjoint_left.mp (disjoint a ha d hd) hv)
    · intro hv
      have seen := same.symm ▸ Finset.mem_union_left d hv
      exact (Finset.mem_union.mp seen).resolve_right (Finset.disjoint_left.mp (disjoint c hc b hb) hv)
  have right : b = d := by
    ext v
    constructor
    · intro hv
      have seen := same ▸ Finset.mem_union_right a hv
      exact (Finset.mem_union.mp seen).resolve_left (fun h => Finset.disjoint_left.mp (disjoint c hc b hb) h hv)
    · intro hv
      have seen := same.symm ▸ Finset.mem_union_right c hv
      exact (Finset.mem_union.mp seen).resolve_left (fun h => Finset.disjoint_left.mp (disjoint a ha d hd) h hv)
  exact Prod.ext left right

def inLeft (support r : Word) : Word := r.filter support.contains

def outLeft (support r : Word) : Word := r.filter (fun x => !support.contains x)

private theorem mem_inLeft {support r : Word} {x : Nat} :
    x ∈ inLeft support r ↔ x ∈ r ∧ x ∈ support := by simp [inLeft]

private theorem mem_outLeft {support r : Word} {x : Nat} :
    x ∈ outLeft support r ↔ x ∈ r ∧ x ∉ support := by simp [outLeft]

private theorem row_split (support r : Word) :
    (inLeft support r).toFinset ∪ (outLeft support r).toFinset = r.toFinset := by
  ext x
  simp only [Finset.mem_union,List.mem_toFinset,mem_inLeft,mem_outLeft]
  tauto

abbrev Validation := Table × (Split × Word)

def checks (d : Validation) : Bool :=
  let l := d.2.1.1
  let r := d.2.1.2
  let support := d.2.2
  l.all (fun a => a.length == 2) &&
  r.all (fun a => a.length == 2) &&
  r.flatten.all (fun x => !support.contains x) &&
  d.1.all (fun row => l.contains (inLeft support row) && r.contains (outLeft support row)) &&
  (d.1.length == l.length*r.length)

def validate (f : Table) (p : Split) : Bool := checks (f,p,p.1.flatten)

private theorem represents_support {t : Table} {x : Nat} :
    x ∈ t.flatten ↔ ∃ s ∈ sets t,x ∈ s := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨row,used,on⟩
    exact ⟨row.toFinset,mem_sets.mpr ⟨row,used,rfl⟩,List.mem_toFinset.mpr on⟩
  · rintro ⟨s,used,on⟩
    obtain ⟨row,hr,rfl⟩ := mem_sets.mp used
    exact ⟨row,hr,List.mem_toFinset.mp on⟩

theorem validate_exact {v : Word} (nv : v.Nodup) {f : Table} {p : Split}
    (wf : CanonicalTable v f) (wl : CanonicalTable v p.1) (wr : CanonicalTable v p.2) :
    validate f p = true ↔ Factor (sets f) (sets p.1) (sets p.2) := by
  let support := p.1.flatten
  have away (l : Word) (r : Table) : r.flatten.all (fun x => !l.contains x) = true ↔
      ∀ x ∈ r.flatten,x ∉ l := by
    simp [List.all_eq_true]
    exact ⟨fun h x row hr hx => h row hr x hx,fun h row hr x hx => h x row hr hx⟩
  have spec : validate f p = true ↔
      (∀ l ∈ p.1,l.length = 2) ∧ (∀ r ∈ p.2,r.length = 2) ∧
      (∀ x ∈ p.2.flatten,x ∉ support) ∧
      (∀ row ∈ f,inLeft support row ∈ p.1 ∧ outLeft support row ∈ p.2) ∧
      f.length = p.1.length*p.2.length := by
    simp only [validate,checks,Bool.and_eq_true,away,List.all_eq_true,beq_iff_eq,List.contains_iff_mem,and_assoc,support]
  rw [spec]
  constructor
  · rintro ⟨left,right,apart,cover,size⟩
    have ds (s : Row) (hs : s ∈ sets p.1) (t : Row) (ht : t ∈ sets p.2) : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro x inS inT
      exact apart x (represents_support.mpr ⟨t,ht,inT⟩) (represents_support.mpr ⟨s,hs,inS⟩)
    have incl : sets f ⊆ product (sets p.1) (sets p.2) := by
      intro row used
      obtain ⟨w,hw,rfl⟩ := mem_sets.mp used
      obtain ⟨wl,wr⟩ := cover w hw
      exact mem_product.mpr ⟨_,mem_sets.mpr ⟨_,wl,rfl⟩,_,mem_sets.mpr ⟨_,wr,rfl⟩,row_split support w⟩
    refine ⟨?_,?_,ds,Finset.eq_of_subset_of_card_le incl ?_⟩
    · intro s hs
      obtain ⟨w,hw,rfl⟩ := mem_sets.mp hs
      rw [List.toFinset_card_of_nodup (canonical_nodup (wl.2 w hw) nv),left w hw]
    · intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_sets.mp ht
      rw [List.toFinset_card_of_nodup (canonical_nodup (wr.2 w hw) nv),right w hw]
    · rw [cross_count ds,card_sets wl,card_sets wr,card_sets wf,size]
  · rintro ⟨left,right,ds,eq⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro w hw
      have n := canonical_nodup (wl.2 w hw) nv
      exact (List.toFinset_card_of_nodup n).symm.trans (left _ (mem_sets.mpr ⟨w,hw,rfl⟩))
    · intro w hw
      have n := canonical_nodup (wr.2 w hw) nv
      exact (List.toFinset_card_of_nodup n).symm.trans (right _ (mem_sets.mpr ⟨w,hw,rfl⟩))
    · intro x inR inL
      obtain ⟨s,hs,xs⟩ := represents_support.mp inL
      obtain ⟨t,ht,xt⟩ := represents_support.mp inR
      exact Finset.disjoint_left.mp (ds s hs t ht) xs xt
    · intro row used
      have live : row.toFinset ∈ product (sets p.1) (sets p.2) := eq ▸ mem_sets.mpr ⟨row,used,rfl⟩
      obtain ⟨s,hs,t,ht,both⟩ := mem_product.mp live
      obtain ⟨a,ha,rfl⟩ := mem_sets.mp hs
      obtain ⟨b,hb,rfl⟩ := mem_sets.mp ht
      have here (x : Nat) (vis : x ∈ b) : x ∉ support := by
        intro available
        obtain ⟨l,hl,on⟩ := represents_support.mp available
        exact Finset.disjoint_left.mp (ds l hl _ (mem_sets.mpr ⟨b,hb,rfl⟩)) on (List.mem_toFinset.mpr vis)
      have leftHere (x : Nat) (vis : x ∈ a) : x ∈ support := List.mem_flatten.mpr ⟨a,ha,vis⟩
      have belongs (x : Nat) : x ∈ row ↔ x ∈ a ∨ x ∈ b := by
        rw [← List.mem_toFinset,← both,Finset.mem_union,List.mem_toFinset,List.mem_toFinset]
      have leftEq : (inLeft support row).toFinset = a.toFinset := by
        ext x
        simp only [List.mem_toFinset,mem_inLeft,belongs]
        exact ⟨fun ⟨h,on⟩ => h.resolve_right (fun hb => here x hb on),fun h => ⟨Or.inl h,leftHere x h⟩⟩
      have rightEq : (outLeft support row).toFinset = b.toFinset := by
        ext x
        simp only [List.mem_toFinset,mem_outLeft,belongs]
        exact ⟨fun ⟨h,off⟩ => h.resolve_left (fun ha => off (leftHere x ha)),fun h => ⟨Or.inr h,here x h⟩⟩
      have keep := wf.2 row used
      have orderL : inLeft support row = a := canon_eq_of_set_eq (canonical_filter keep _) (wl.2 a ha) leftEq
      have orderR : outLeft support row = b := canon_eq_of_set_eq (canonical_filter keep _) (wr.2 b hb) rightEq
      exact ⟨orderL.symm ▸ ha,orderR.symm ▸ hb⟩
    · rw [← card_sets wf,← card_sets wl,← card_sets wr,eq,cross_count ds]

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour
