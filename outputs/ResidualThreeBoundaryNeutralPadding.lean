import ResidualThreeBoundaryNeutralTable
import ResidualTwoBoundaryNeutralPadding

/-! Three shared hubs and triangular connectors with one independently extendible block per edge. -/
namespace CanonicalResidual.TwoTerminal.ThreeBoundaryPadding

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralCollapse
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel relabel_linear)

abbrev Tag := Nat × Nat
abbrev Row := Clause Nat

def next (j : Nat) : Nat := if j = 2 then 0 else j+1
def label (s i : Nat) : Nat := if i < 3 then i else 64*s+i
def source (v : Nat) : Nat := label (2*v) 3
def spare (v : Nat) : Nat := 2*v+1
def Legal (t : Tag) : Prop := t.2 < 3
def exposed (k : Nat) : Prop := k = 0 ∨ k = 2 ∨ k = 8

instance (k : Nat) : Decidable (exposed k) := inferInstanceAs (Decidable (k = 0 ∨ k = 2 ∨ k = 8))

def slots (j : Nat) : Finset Nat := {j,j+3,next j+3}
def ports (t : Tag) : Finset Nat := (slots t.2).image (label t.1)

def place (t : Tag) (k : Nat) : Nat :=
  if k = 0 then label t.1 t.2 else if k = 2 then label t.1 (t.2+3) else
    if k = 8 then label t.1 (next t.2+3) else
      if k < 9 then 64*t.1+10*t.2+k+8 else 64*k+63

def connectors (cap : Nat) (f : CNF Nat) : List Nat :=
  f.distinctVars.map (2*·) ++ (List.range (cap+3)).map spare

def tags (cap : Nat) (f : CNF Nat) : List Tag :=
  (connectors cap f).flatMap (fun s => (List.range 3).map (s,·))

def gadget (t : Tag) : CNF Nat := ThreeBoundaryNeutral.table.relabel (place t)
def pad (cap : Nat) (f : CNF Nat) : CNF Nat := f.relabel source ++ (tags cap f).flatMap gadget
def scope (t : Tag) : Finset Nat := (Finset.range 9).image (place t)

theorem label_hub {s i : Nat} (h : i < 3) : label s i = i := by simp [label,h]
theorem label_local {s i : Nat} (h : 3 ≤ i) : label s i = 64*s+i := by simp [label,Nat.not_lt.mpr h]
theorem label_inj (s : Nat) : Function.Injective (label s) := by
  intro a b same
  by_cases ha : a < 3 <;> by_cases hb : b < 3 <;> simp [label,ha,hb] at same <;> omega

theorem source_inj : Function.Injective source := by
  intro a b h
  simp [source,label] at h
  omega

theorem source_residue (v : Nat) : source v % 64 = 3 := by simp [source,label]

theorem next_small {j : Nat} (h : j < 3) : next j < 3 := by
  unfold next
  split <;> omega

theorem local_slot (j : Nat) : j ≠ next j := by
  unfold next
  split <;> omega

theorem port_cases {t : Tag} {x : Nat} (hx : x ∈ ports t) :
    x = label t.1 t.2 ∨ x = label t.1 (t.2+3) ∨ x = label t.1 (next t.2+3) := by
  simpa [ports,slots] using hx

theorem ports_residue {t : Tag} (legal : Legal t) {x : Nat} (hx : x ∈ ports t) : x % 64 < 6 := by
  have j : t.2 < 3 := legal
  have n := next_small j
  rcases port_cases hx with rfl | rfl | rfl
  · rw [label_hub j]; omega
  · rw [label_local (by omega)]; omega
  · rw [label_local (by omega)]; omega

theorem private_residue {t : Tag} (legal : Legal t) {k : Nat} (privateName : ¬ exposed k) :
    8 ≤ place t k % 64 := by
  have j : t.2 < 3 := legal
  have h0 : k ≠ 0 := fun h => privateName (.inl h)
  have h2 : k ≠ 2 := fun h => privateName (.inr (.inl h))
  have h8 : k ≠ 8 := fun h => privateName (.inr (.inr h))
  by_cases small : k < 9
  · have residue : (64*t.1+10*t.2+k+8) % 64 = 10*t.2+k+8 := by omega
    simp only [place,h0,h2,h8,small,ite_false,ite_true,residue]
    omega
  · simp [place,h0,h2,h8,small]

theorem exposed_port {t : Tag} {k : Nat} (h : exposed k) : place t k ∈ ports t := by
  rcases h with rfl | rfl | rfl <;> simp [place,ports,slots]

theorem private_place {t : Tag} {k : Nat} (small : k < 9) (h : ¬ exposed k) :
    place t k = 64*t.1+10*t.2+k+8 := by
  have : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 8 := by simpa [exposed] using h
  simp [place,small,this.1,this.2.1,this.2.2]

theorem place_inj {t : Tag} (legal : Legal t) : Function.Injective (place t) := by
  intro x y eq
  have j : t.2 < 3 := legal
  have n := next_small j
  by_cases hx : exposed x <;> by_cases hy : exposed y
  · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [place] at eq ⊢ <;> have same := label_inj t.1 eq <;>
        have diff := local_slot t.2 <;> omega
  · have a := ports_residue legal (exposed_port (t := t) hx)
    have b := private_residue legal hy
    rw [eq] at a
    omega
  · have a := private_residue legal hx
    have b := ports_residue legal (exposed_port (t := t) hy)
    rw [eq] at a
    omega
  · have xs : x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 8 := by simpa [exposed] using hx
    have ys : y ≠ 0 ∧ y ≠ 2 ∧ y ≠ 8 := by simpa [exposed] using hy
    by_cases xSmall : x < 9 <;> by_cases ySmall : y < 9
    · simp [place,xs.1,xs.2.1,xs.2.2,ys.1,ys.2.1,ys.2.2,xSmall,ySmall] at eq
      omega
    · have a : place t x % 64 = 10*t.2+x+8 := by rw [private_place xSmall hx]; omega
      have b : place t y % 64 = 63 := by simp [place,ys.1,ys.2.1,ys.2.2,ySmall]
      rw [eq,b] at a
      omega
    · have a : place t y % 64 = 10*t.2+y+8 := by rw [private_place ySmall hy]; omega
      have b : place t x % 64 = 63 := by simp [place,xs.1,xs.2.1,xs.2.2,xSmall]
      rw [← eq,b] at a
      omega
    · simp [place,xs.1,xs.2.1,xs.2.2,ys.1,ys.2.1,ys.2.2,xSmall,ySmall] at eq
      omega

theorem tags_mem {cap : Nat} {f : CNF Nat} {t : Tag} :
    t ∈ tags cap f ↔ t.1 ∈ connectors cap f ∧ Legal t := by
  constructor
  · intro used
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨hs,List.mem_range.mp hj⟩
  · rintro ⟨used,legal⟩
    exact List.mem_flatMap.mpr ⟨_,used,List.mem_map.mpr ⟨_,List.mem_range.mpr legal,Prod.eta _⟩⟩

theorem tag_legal {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) : Legal t :=
  (tags_mem.mp used).2

theorem tags_nodup (cap : Nat) (f : CNF Nat) : (tags cap f).Nodup := by
  have unique : (connectors cap f).Nodup := by
    unfold connectors
    apply List.Nodup.append
    · exact (CNF.nodup_distinctVars f).map (by intro a b h; change 2*a = 2*b at h; omega)
    · exact List.nodup_range.map (by intro a b h; unfold spare at h; omega)
    · apply List.disjoint_left.mpr
      intro s h k
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨w,_,eq⟩ := List.mem_map.mp k
      unfold spare at eq
      omega
  apply List.nodup_flatMap.mpr
  refine ⟨fun s _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2),?_⟩
  exact unique.pairwise_of_forall_ne (by
    intro x _ y _ ne
    apply List.disjoint_left.mpr
    intro t h g
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,_,eq⟩ := List.mem_map.mp g
    exact ne (Prod.mk.inj eq).1.symm)

theorem own {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) : gadget t ⊆ pad cap f :=
  fun _ hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,used,hr⟩)

theorem ports_subset (t : Tag) : ports t ⊆ scope t := by
  intro x hx
  rcases port_cases hx with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨0,by decide,by simp [place]⟩
  · exact Finset.mem_image.mpr ⟨2,by decide,by simp [place]⟩
  · exact Finset.mem_image.mpr ⟨8,by decide,by simp [place]⟩

theorem row_scope {t : Tag} {r : Row} (used : r ∈ gadget t) : support r ⊆ scope t := by
  intro v seen
  obtain ⟨old,body,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at seen
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp seen
  obtain ⟨l,hl,rfl⟩ := support_mem.mp hk
  exact Finset.mem_image.mpr ⟨l.1,Finset.mem_range.mpr (ThreeBoundaryNeutral.range body hl),rfl⟩

theorem private_owner {s t : Tag} (ls : Legal s) (lt : Legal t) {k : Nat} (small : k < 9)
    (privateName : ¬ exposed k) (used : place t k ∈ scope s) : s = t := by
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp used
  have smallJ := Finset.mem_range.mp hj
  by_cases hp : exposed j
  · have a := ports_residue ls (exposed_port (t := s) hp)
    have b := private_residue lt privateName
    rw [eq] at a
    omega
  · rw [private_place smallJ hp,private_place small privateName] at eq
    have hj : s.2 < 3 := ls
    have hk : t.2 < 3 := lt
    have leftDiv : (64*s.1+10*s.2+j+8) / 64 = s.1 := by omega
    have rightDiv : (64*t.1+10*t.2+k+8) / 64 = t.1 := by omega
    have same : s.1 = t.1 := by rw [← leftDiv,eq,rightDiv]
    exact Prod.ext same (by omega)

private theorem intersect_same (s : Nat) (a b : Fin 3) (ne : a ≠ b) :
    ((ports (s,a.val)) ∩ (ports (s,b.val))).card ≤ 1 := by
  have small : ∀ x y : Fin 3, x ≠ y → (slots x.val ∩ slots y.val).card ≤ 1 := by decide +kernel
  unfold ports
  rw [← Finset.image_inter _ _ (label_inj s),Finset.card_image_of_injective _ (label_inj s)]
  exact small a b ne

private theorem shared_of_other {s t : Tag} (ls : Legal s) (lt : Legal t) (different : s.1 ≠ t.1)
    {x : Nat} (a : x ∈ ports s) (b : x ∈ ports t) : x = s.2 := by
  have j : s.2 < 3 := ls
  have k : t.2 < 3 := lt
  have hj := next_small j
  have hk := next_small k
  rcases port_cases a with a | a | a
  · exact a.trans (label_hub j)
  · rw [label_local (by omega)] at a
    rcases port_cases b with b | b | b
    · rw [label_hub k] at b; omega
    · rw [label_local (by omega)] at b; omega
    · rw [label_local (by omega)] at b; omega
  · rw [label_local (by omega)] at a
    rcases port_cases b with b | b | b
    · rw [label_hub k] at b; omega
    · rw [label_local (by omega)] at b; omega
    · rw [label_local (by omega)] at b; omega

theorem scope_overlap {s t : Tag} (ls : Legal s) (lt : Legal t) (different : s ≠ t) :
    (scope s ∩ scope t).card ≤ 1 := by
  have portOf {s t : Tag} (ls : Legal s) (lt : Legal t) (diff : t ≠ s)
      {x : Nat} (a : x ∈ scope s) (b : x ∈ scope t) : x ∈ ports s := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp a
    by_cases hp : exposed k
    · exact exposed_port hp
    · exact (diff (private_owner lt ls (Finset.mem_range.mp hk) hp b)).elim
  have only : scope s ∩ scope t ⊆ ports s ∩ ports t := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨portOf ls lt (Ne.symm different) a b,portOf lt ls different b a⟩
  apply (Finset.card_le_card only).trans
  by_cases same : s.1 = t.1
  · obtain ⟨v,a⟩ := s
    obtain ⟨w,b⟩ := t
    change v = w at same
    subst w
    exact intersect_same v ⟨a,ls⟩ ⟨b,lt⟩ (fun h => different (congrArg (fun j : Fin 3 => (v,j.val)) h))
  · have sub : ports s ∩ ports t ⊆ {s.2} := by
      intro x hx
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_singleton.mpr (shared_of_other ls lt same a b)
    simpa using Finset.card_le_card sub

theorem source_in_scope {v : Nat} {t : Tag} (legal : Legal t) (used : source v ∈ scope t) :
    source v = label t.1 3 := by
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp used
  have j : t.2 < 3 := legal
  have jn := next_small j
  have r := source_residue v
  by_cases hp : exposed k
  · have membership := exposed_port (t := t) hp
    rw [eq] at membership
    rcases port_cases membership with a | a | a
    · rw [label_hub j] at a
      omega
    · rw [label_local (by omega)] at a
      rw [label_local (by omega)]
      omega
    · rw [label_local (by omega)] at a
      rw [label_local (by omega)]
      omega
  · have b := private_residue legal hp
    rw [eq] at b
    omega

theorem gadget_linear {t : Tag} (legal : Legal t) : HornPair.LinearThree (gadget t) :=
  relabel_linear ThreeBoundaryNeutral.table_linear (place_inj legal)

theorem body_overlap {r : Row} {t : Tag} {f : CNF Nat} (legal : Legal t) (hr : r ∈ f.relabel source) :
    (support r ∩ scope t).card ≤ 1 := by
  have sub : support r ∩ scope t ⊆ {label t.1 3} := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    obtain ⟨r0,_,rfl⟩ := List.mem_map.mp hr
    rw [support_relabel] at a
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp a
    exact Finset.mem_singleton.mpr (source_in_scope legal b)
  simpa using Finset.card_le_card sub

theorem pad_linear (cap : Nat) {f : CNF Nat} (shape : HornPair.LinearThree f) :
    HornPair.LinearThree (pad cap f) := by
  have base := relabel_linear shape source_inj
  have across {r s : Row} {t : Tag} (ht : t ∈ tags cap f) (hr : r ∈ f.relabel source) (hs : s ∈ gadget t) :
      (support r ∩ support s).card ≤ 1 :=
    (Finset.card_le_card (Finset.inter_subset_inter_left (row_scope hs))).trans (body_overlap (tag_legal ht) hr)
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with left | right
    · exact base.1 r left
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp right
      exact (gadget_linear (tag_legal ht)).1 r row
  · intro r hr s hs different
    rcases List.mem_append.mp hr with a | a <;> rcases List.mem_append.mp hs with b | b
    · exact base.2 r a s b different
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp b
      exact across ht a row
    · obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp a
      rw [Finset.inter_comm]
      exact across ht b row
    · obtain ⟨t,ht,left⟩ := List.mem_flatMap.mp a
      obtain ⟨u,hu,right⟩ := List.mem_flatMap.mp b
      by_cases same : t = u
      · subst u
        exact (gadget_linear (tag_legal ht)).2 r left s right different
      · exact (Finset.card_le_card (Finset.inter_subset_inter (row_scope left) (row_scope right))).trans
          (scope_overlap (tag_legal ht) (tag_legal hu) same)

def lift (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 64 = 3 then a (v / 128) else
    (v % 64 == 9) || (v % 64 == 14) || (v % 64 == 19) || (v % 64 == 24) ||
      (v % 64 == 29) || (v % 64 == 34)

theorem lift_source (a : Nat → Bool) : lift a ∘ source = a := by
  funext v
  have d : source v / 128 = v := by simp [source,label]; omega
  simp [lift,source_residue,d]

theorem gadget_lift {t : Tag} (legal : Legal t) (a : Nat → Bool) : (gadget t).eval (lift a) = true := by
  rw [gadget,CNF.eval_relabel]
  let model (k : Nat) := if k = 0 then lift a (label t.1 t.2) else
    if k = 2 then lift a (label t.1 (t.2+3)) else
      if k = 8 then lift a (label t.1 (next t.2+3)) else (k == 1) || (k == 6)
  have good : ThreeBoundaryNeutral.table.eval model = true := ThreeBoundaryNeutral.three_extends _ _ _
  have agree (k : Nat) (used : k ∈ ThreeBoundaryNeutral.table.vars) : (lift a ∘ place t) k = model k := by
    obtain ⟨r,hr,b,atK⟩ := CNF.mem_vars.mp used
    have small := ThreeBoundaryNeutral.range hr atK
    by_cases hx : exposed k
    · rcases hx with rfl | rfl | rfl <;> simp [model,place]
    have h : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 8 := by simpa [exposed] using hx
    have j : t.2 < 3 := legal
    have residue : place t k % 64 = 10*t.2+k+8 := by rw [private_place small hx]; omega
    have out : 10*t.2+k+8 ≠ 3 := by omega
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,model,h.1,h.2.1,h.2.2,ite_false,lift,residue,out,
      beq_iff_eq,Bool.or_eq_true]
    omega
  exact (CNF.eval_congr agree).trans good

theorem pad_pointwise (cap : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ source = a ∧ (pad cap f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,same,good⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same] at good
    exact good.1
  · intro good
    refine ⟨lift a,lift_source a,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,lift_source]
    refine ⟨good,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp (gadget_lift (tag_legal ht) a) r inside

theorem pad_sat (cap : Nat) (f : CNF Nat) : (pad cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ source,(pad_pointwise cap f _).mp ⟨b,rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,model⟩ := (pad_pointwise cap f a).mpr model
    exact ⟨b,model⟩

end CanonicalResidual.TwoTerminal.ThreeBoundaryPadding
