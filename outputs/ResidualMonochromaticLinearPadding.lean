import ResidualDenseLinearPadding
import ResidualUniformAutarkyTwist

/-! The existing affine-plane supports can block both constant-polarity
autarkies while extending either value of the single attachment name. -/
namespace CanonicalResidual.MonochromaticLinearPadding

open Cslib.Logic.PL Finset DistinctSupports
open DenseLinearPadding (home localName)
open UniformAutarky (MonochromaticOccurrences)

set_option maxHeartbeats 4650000
set_option maxRecDepth 20500

private def horizontal (keys : List Nat) : Bool := keys.all (fun k => k/3 == keys.headD 0/3)
private def paint (r : Clause Nat) (b : Bool) : Clause Nat := r.map fun l => (l.1,b)
private def keys (r : Clause Nat) : List Nat := r.map (fun l => l.1 % 16)

def colorRow (r : Clause Nat) : Clause Nat :=
  if (keys r).all (· == 0) then r else paint r (!horizontal (keys r))

def table : CNF Nat := DenseLinearPadding.table.map (fun r => paint r (!horizontal (r.map Prod.fst)))
def gadget (v : Nat) : CNF Nat := table.relabel (localName v)
def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap gadget

private theorem local_mod (v k : Nat) (small : k < 9) : localName v k % 16 = k := by
  unfold localName home
  omega

private theorem local_div (v k : Nat) (small : k < 9) : localName v k / 16 = v := by
  unfold localName home
  omega

private theorem source_local {r : Clause Nat} (used : r ∈ DenseLinearPadding.table) {l : Literal Nat} (seen : l ∈ r) :
    l.1 < 9 := by
  have yes : DenseLinearPadding.table.all (fun r => r.all (fun l => decide (l.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp yes r used) l seen)

private theorem source_aux {r : Clause Nat} (used : r ∈ DenseLinearPadding.table) : ∃ l ∈ r, l.1 ≠ 0 := by
  have yes : DenseLinearPadding.table.all (fun r => r.any (fun l => l.1 != 0)) = true := by decide +kernel
  obtain ⟨l,seen,off⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes r used)
  exact ⟨l,seen,bne_iff_ne.mp off⟩

private theorem color_core (r : Clause Nat) : colorRow (r.relabel home) = r.relabel home := by
  have on : (keys (r.relabel home)).all (· == 0) = true := by
    simp [keys,Clause.relabel,List.map_map,Function.comp_def,Prod.map,home]
  simp [colorRow,on]

private theorem color_gadget (v : Nat) {r : Clause Nat} (used : r ∈ DenseLinearPadding.table) :
    colorRow (r.relabel (localName v)) = (paint r (!horizontal (r.map Prod.fst))).relabel (localName v) := by
  have same : keys (r.relabel (localName v)) = r.map Prod.fst := by
    simp only [keys,Clause.relabel,List.map_map,Function.comp_def,Prod.map]
    exact List.map_congr_left (fun l seen => local_mod v l.1 (source_local used seen))
  have no : (r.map Prod.fst).all (· == 0) ≠ true := by
    intro all
    obtain ⟨l,seen,off⟩ := source_aux used
    exact off (beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem seen)))
  rw [colorRow,same,ite_eq_right no]
  simp [paint,Clause.relabel,List.map_map,Function.comp_def,Prod.map]

theorem pad_eq_color (f : CNF Nat) : pad f = (DenseLinearPadding.pad f).map colorRow := by
  unfold pad DenseLinearPadding.pad
  rw [List.map_append,List.map_flatMap]
  have core : (CNF.relabel home f).map colorRow = CNF.relabel home f := by
    rw [CNF.relabel,List.map_map]
    exact List.map_congr_left (fun r _ => color_core r)
  rw [core]
  congr 1
  apply List.flatMap_congr
  intro v _
  simp only [gadget,DenseLinearPadding.gadget,CNF.relabel,table,List.map_map,Function.comp_def]
  exact List.map_congr_left (fun r used => (color_gadget v used).symm)

private theorem color_support (r : Clause Nat) : support (colorRow r) = support r := by
  unfold colorRow
  split
  · rfl
  · simp [support,paint,List.map_map,Function.comp_def]

private theorem color_length (r : Clause Nat) : (colorRow r).length = r.length := by
  unfold colorRow
  split <;> simp [paint]

private theorem color_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (f.map colorRow) := by
  constructor
  · intro r hr
    obtain ⟨q,used,rfl⟩ := List.mem_map.mp hr
    simpa only [color_support,color_length] using shape.1 q used
  · intro r hr s hs ne
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    simpa only [color_support] using shape.2 q hq t ht (fun eq => ne (congrArg colorRow eq))

private theorem color_dense {f : CNF Nat} (shape : HornPair.LinearThree f) (dense : CNFPinHall.Dense f) :
    CNFPinHall.Dense (f.map colorRow) := by
  intro v live
  obtain ⟨r,hr,b,read⟩ := CNF.mem_vars.mp live
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have supportV : v ∈ support q := by
    rw [← color_support]
    exact support_mem.mpr ⟨(v,b),read,rfl⟩
  obtain ⟨l,hl,same⟩ := support_mem.mp supportV
  have original : v ∈ f.vars := by
    rw [← same]
    exact CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa only [Prod.eta] using hl⟩
  let covered := f.toFinset.filter (fun r => v ∈ support r)
  have included : covered.image colorRow ⊆ (f.map colorRow).toFinset.filter (fun r => v ∈ support r) := by
    intro r used
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp used
    obtain ⟨before,key⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp before)),
      by rwa [color_support]⟩
  have inj : Set.InjOn colorRow (↑covered : Set (Clause Nat)) := by
    intro r hr s hs equal
    by_contra ne
    have before := List.mem_toFinset.mp (Finset.mem_filter.mp (show r ∈ covered from hr)).1
    have after := List.mem_toFinset.mp (Finset.mem_filter.mp (show s ∈ covered from hs)).1
    have changed := congrArg support equal
    simp only [color_support] at changed
    have impossible := shape.2 r before s after ne
    rw [← changed,Finset.inter_self,(shape.1 _ before).2] at impossible
    omega
  have size := Finset.card_le_card included
  rw [Finset.card_image_of_injOn inj] at size
  exact (dense v original).trans size

theorem pad_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
  rw [pad_eq_color]
  exact color_linear (DenseLinearPadding.pad_linear shape)

theorem pad_dense {f : CNF Nat} (shape : HornPair.LinearThree f) : CNFPinHall.Dense (pad f) := by
  rw [pad_eq_color]
  exact color_dense (DenseLinearPadding.pad_linear shape) (DenseLinearPadding.pad_dense f)

private theorem table_range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (used : l ∈ r) : l.1 < 9 := by
  have yes : table.all (fun r => r.all (fun l => decide (l.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp yes r hr) l used)

private theorem table_mono {k : Nat} (small : k < 9) (b : Bool) :
    ∃ r ∈ table,(k,b) ∈ r ∧ ∀ l ∈ r,l.2 = b := by
  have yes (b : Bool) : (List.range 9).all (fun k => table.any
      (fun r => r.contains (k,b) && r.all (fun l => l.2 == b))) = true := by cases b <;> decide +kernel
  obtain ⟨r,used,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp (yes b) k (List.mem_range.mpr small))
  obtain ⟨here,all⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨r,used,List.contains_iff_mem.mp here,fun l hl => beq_iff_eq.mp (List.all_eq_true.mp all l hl)⟩

private theorem pad_name {f : CNF Nat} {x : Nat} (live : x ∈ (pad f).vars) :
    ∃ v ∈ f.distinctVars,∃ k < 9,x = localName v k := by
  obtain ⟨r,used,b,read⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp used with old | added
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp old
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp read
    have v : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa only [Prod.eta] using hl⟩)
    exact ⟨l.1,v,0,by decide,by simpa [localName] using (congrArg Prod.fst eq).symm⟩
  · obtain ⟨v,hv,box⟩ := List.mem_flatMap.mp added
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp box
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp read
    exact ⟨v,hv,l.1,table_range hq hl,(congrArg Prod.fst eq).symm⟩

theorem pad_mono (f : CNF Nat) : MonochromaticOccurrences (pad f) := by
  intro x used b
  obtain ⟨v,homeSeen,k,fit,rfl⟩ := pad_name used
  obtain ⟨r,rUsed,lit,uniform⟩ := table_mono fit b
  refine ⟨r.relabel (localName v),List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v,homeSeen,List.mem_map_of_mem rUsed⟩),
    List.mem_map_of_mem (f := Prod.map (localName v) id) lit,?_⟩
  intro l seen
  obtain ⟨old,hl,rfl⟩ := List.mem_map.mp seen
  exact uniform old hl

def fill (b : Bool) (k : Nat) : Bool := if b then !([1,3,7] : List Nat).contains k else !([0,4,7] : List Nat).contains k

theorem fill_eval (b : Bool) : table.eval (fill b) = true := by cases b <;> decide +kernel
theorem fill_home (b : Bool) : fill b 0 = b := by cases b <;> rfl

private def lift (a : Nat → Bool) (x : Nat) : Bool := fill (a (x/16)) (x%16)

private theorem lift_local (a : Nat → Bool) (v k : Nat) (fit : k < 9) :
    lift a (localName v k) = fill (a v) k := by rw [lift,local_div v k fit,local_mod v k fit]

theorem pad_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,agree,all⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true] at all
    have core := all.1
    rwa [CNF.eval_relabel,agree] at core
  · intro source
    have same : lift a ∘ home = a := by
      funext v
      change lift a (localName v 0) = a v
      rw [lift_local a v 0 (by decide),fill_home]
    refine ⟨lift a,same,?_⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same]
    refine ⟨source,(CNF.eval_flatMap_eq_true_iff ..).mpr (fun v _ => ?_)⟩
    rw [gadget,CNF.eval_relabel,CNF.eval_eq_true_iff]
    intro r hr
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp (fill_eval (a v)) r hr)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(lift_local a v l.1 (table_range hr used)).trans yes⟩

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ home,(pad_pointwise f _).mp ⟨b,rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (pad_pointwise f a).mpr model
    exact ⟨b,yes⟩

end CanonicalResidual.MonochromaticLinearPadding
