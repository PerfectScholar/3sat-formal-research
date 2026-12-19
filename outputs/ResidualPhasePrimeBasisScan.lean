import ResidualPhasePrimeBasis
import ResidualUnatePhaseWidth

namespace CanonicalResidual.ProjectionWidth.PrimeBasis

open Cslib.Logic.PL Turing.MultiTapeTM
open BinarySubstitution (encCNF)
open Unate (Phases)

def vocabulary (p : Phases) : Clause Nat := (p.1.flatten ++ p.2.flatten).dedup
def unionRow (p : Phases) (r s : Clause Nat) : Clause Nat := (vocabulary p).filter fun l => r.contains l || s.contains l

def hits (f : CNF Nat) (q : Clause Nat) : Bool := f.any fun r => r.all q.contains
def rejectBoth (p : Phases) (q : Clause Nat) : Bool := hits p.1 q && hits p.2 q
def essential (p : Phases) (q : Clause Nat) : Bool := q.all fun l => !rejectBoth p (q.filter (· != l))

def wideAt (p : Phases) (r s : Clause Nat) : Bool :=
  let q := (r ++ s).dedup
  decide (3 < q.length) && essential p q

def hasWide (p : Phases) : Bool := p.1.any fun r => p.2.any (wideAt p r)

def render (p : Phases) : CNF Nat :=
  (p.1.flatMap fun r => (p.2.filter (fun s => essential p (unionRow p r s))).map (unionRow p r)).dedup

def alignedCheck (p : Phases) : Bool := Unate.consistent (vocabulary p)

def synthesize (p : Phases) : Option (CNF Nat) :=
  if alignedCheck p && !hasWide p then some (render p) else none

def pack (f : CNF Nat) : Key := f.toFinset.image List.toFinset

theorem pack_member {f : CNF Nat} {r : Row} : r ∈ pack f ↔ ∃ c ∈ f, c.toFinset = r := by
  simp only [pack,Finset.mem_image,List.mem_toFinset]

theorem pack_holds (f : CNF Nat) (a : Nat → Bool) : Holds a (pack f) ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    obtain ⟨l,hl,good⟩ := model _ (pack_member.mpr ⟨r,hr,rfl⟩)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_toFinset.mp hl,good⟩
  · intro model c hc
    obtain ⟨r,hr,rfl⟩ := pack_member.mp hc
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp (model r hr)
    exact ⟨l,List.mem_toFinset.mpr hl,good⟩

theorem alignment {p : Phases} (ok : alignedCheck p = true) :
    ∃ sign, Aligned (pack p.1) sign ∧ Aligned (pack p.2) sign := by
  let sign (n : Nat) := (vocabulary p).contains (n,true)
  have setSign (l : Literal Nat) (hl : l ∈ vocabulary p) : l.2 = sign l.1 := by
    obtain ⟨n,b⟩ := l
    cases b
    · apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro opposite
      exact (Unate.consistent_spec _).mp ok (n,false) hl (List.contains_iff_mem.mp opposite)
    · exact (List.contains_iff_mem.mpr hl).symm
  have onSide {f : CNF Nat} (sub : f.flatten ⊆ vocabulary p) : Aligned (pack f) sign := by
    intro r hr l hl
    obtain ⟨c,hc,rfl⟩ := pack_member.mp hr
    exact setSign l (sub (List.mem_flatten.mpr ⟨c,hc,List.mem_toFinset.mp hl⟩))
  exact ⟨sign,onSide (fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h)),
    onSide (fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h))⟩

private theorem unionRow_key {p : Phases} {r s : Clause Nat} (hr : r ∈ p.1) (hs : s ∈ p.2) :
    (unionRow p r s).toFinset = r.toFinset ∪ s.toFinset := by
  ext l
  simp only [unionRow,List.mem_toFinset,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,Finset.mem_union]
  constructor
  · exact And.right
  · intro seen
    refine ⟨List.mem_dedup.mpr ?_,seen⟩
    rcases seen with here | here
    · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨r,hr,here⟩)
    · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨s,hs,here⟩)

private theorem key_local (r s : Clause Nat) : (r ++ s).dedup.toFinset = r.toFinset ∪ s.toFinset := by
  ext l
  simp

theorem hits_iff {f : CNF Nat} {q : Clause Nat} : hits f q = true ↔ ∃ r ∈ pack f, r ⊆ q.toFinset := by
  simp only [hits,List.any_eq_true,List.all_eq_true,List.contains_iff_mem,pack_member]
  constructor
  · rintro ⟨r,hr,all⟩
    exact ⟨r.toFinset,⟨r,hr,rfl⟩,fun _ h => List.mem_toFinset.mpr (all _ (List.mem_toFinset.mp h))⟩
  · rintro ⟨r,⟨c,hc,rfl⟩,sub⟩
    exact ⟨c,hc,fun _ h => List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h))⟩

private theorem rejectBoth_iff {p : Phases} {q : Clause Nat} : rejectBoth p q = true ↔
    ∃ c ∈ crossing (pack p.1) (pack p.2), c ⊆ q.toFinset := by
  simp only [rejectBoth,Bool.and_eq_true,hits_iff]
  constructor
  · rintro ⟨⟨r,hr,subR⟩,⟨s,hs,subS⟩⟩
    exact ⟨r ∪ s,in_crossing.mpr ⟨r,hr,s,hs,rfl⟩,Finset.union_subset subR subS⟩
  · rintro ⟨c,hc,sub⟩
    obtain ⟨r,hr,s,hs,rfl⟩ := in_crossing.mp hc
    exact ⟨⟨r,hr,Finset.subset_union_left.trans sub⟩,⟨s,hs,Finset.subset_union_right.trans sub⟩⟩

private theorem remove_key (q : Clause Nat) (l : Literal Nat) : (q.filter (· != l)).toFinset = q.toFinset.erase l := by
  ext x
  simp [Finset.mem_erase,and_comm]

theorem essential_iff {p : Phases} {q : Clause Nat} (formed : q.toFinset ∈ crossing (pack p.1) (pack p.2)) :
    essential p q = true ↔ q.toFinset ∈ minimal (crossing (pack p.1) (pack p.2)) := by
  constructor
  · intro check
    refine Finset.mem_filter.mpr ⟨formed,?_⟩
    rintro ⟨c,used,strict⟩
    obtain ⟨l,hl,off⟩ := Finset.not_subset.mp (not_le_of_gt strict)
    have contained : c ⊆ (q.filter (· != l)).toFinset := by
      rw [remove_key]
      exact fun x hx => Finset.mem_erase.mpr ⟨fun equal => off (equal ▸ hx),strict.subset hx⟩
    have yes := rejectBoth_iff.mpr ⟨c,used,contained⟩
    have test := List.all_eq_true.mp check l (List.mem_toFinset.mp hl)
    simp [yes] at test
  · intro found
    apply List.all_eq_true.mpr
    intro l hl
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    rintro yes
    obtain ⟨c,used,sub⟩ := rejectBoth_iff.mp yes
    rw [remove_key] at sub
    have no : l ∉ c := fun hit => Finset.notMem_erase l q.toFinset (sub hit)
    have strict : c ⊂ q.toFinset := Finset.ssubset_iff_subset_ne.mpr
      ⟨sub.trans (Finset.erase_subset ..),fun equal => no (equal.symm ▸ List.mem_toFinset.mpr hl)⟩
    exact (Finset.mem_filter.mp found).2 ⟨c,used,strict⟩

private theorem generated_cross {p : Phases} {r s : Clause Nat} (hr : r ∈ p.1) (hs : s ∈ p.2) :
    r.toFinset ∪ s.toFinset ∈ crossing (pack p.1) (pack p.2) :=
  in_crossing.mpr ⟨_,pack_member.mpr ⟨r,hr,rfl⟩,_,pack_member.mpr ⟨s,hs,rfl⟩,rfl⟩

private theorem pair_of_cross {p : Phases} {c : Row} (seen : c ∈ crossing (pack p.1) (pack p.2)) :
    ∃ r ∈ p.1, ∃ s ∈ p.2, r.toFinset ∪ s.toFinset = c := by
  obtain ⟨r,hr,s,hs,rfl⟩ := in_crossing.mp seen
  obtain ⟨l,hl,rfl⟩ := pack_member.mp hr
  obtain ⟨u,hu,rfl⟩ := pack_member.mp hs
  exact ⟨l,hl,u,hu,rfl⟩

theorem hasWide_iff (p : Phases) : hasWide p = true ↔ ∃ c ∈ minimal (crossing (pack p.1) (pack p.2)), 3 < c.card := by
  simp only [hasWide,List.any_eq_true,wideAt,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,s,hs,wide,check⟩
    have formed := (key_local r s).symm ▸ generated_cross hr hs
    have size := List.toFinset_card_of_nodup (List.nodup_dedup (r ++ s))
    exact ⟨_,(essential_iff formed).mp check,by rwa [size]⟩
  · rintro ⟨c,hc,wide⟩
    obtain ⟨r,hr,s,hs,same⟩ := pair_of_cross (minimal_subset _ hc)
    have key := (key_local r s).trans same
    refine ⟨r,hr,s,hs,?_,(essential_iff (key.symm ▸ minimal_subset _ hc)).mpr (key.symm ▸ hc)⟩
    rw [← key,List.toFinset_card_of_nodup (List.nodup_dedup _)] at wide
    exact wide

private theorem render_member {p : Phases} {q : Clause Nat} : q ∈ render p ↔
    ∃ r ∈ p.1, ∃ s ∈ p.2, essential p (unionRow p r s) = true ∧ unionRow p r s = q := by
  simp only [render,List.mem_dedup,List.mem_flatMap,List.mem_map,List.mem_filter]
  tauto

theorem render_keys (p : Phases) : ((render p).map List.toFinset).Perm (minimal (crossing (pack p.1) (pack p.2))).toList := by
  classical
  have nodup : ((render p).map List.toFinset).Nodup := by
    apply (List.nodup_map_iff_inj_on (List.nodup_dedup _)).mpr
    intro q hq u hu same
    obtain ⟨r,hr,s,hs,_,rfl⟩ := render_member.mp hq
    obtain ⟨t,ht,v,hv,_,rfl⟩ := render_member.mp hu
    apply List.filter_congr
    intro l inScope
    have eq := Finset.ext_iff.mp same l
    simp only [unionRow,List.mem_toFinset,List.mem_filter,inScope,true_and] at eq
    exact Bool.eq_iff_iff.mpr eq
  apply (List.perm_ext_iff_of_nodup nodup (Finset.nodup_toList _)).mpr
  intro c
  rw [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨row,used,rfl⟩
    obtain ⟨r,hr,s,hs,check,rfl⟩ := render_member.mp used
    exact (essential_iff ((unionRow_key hr hs).symm ▸ generated_cross hr hs)).mp check
  · intro prime
    obtain ⟨r,hr,s,hs,eq⟩ := pair_of_cross (minimal_subset _ prime)
    have same := (unionRow_key hr hs).trans eq
    have check := (essential_iff (same.symm ▸ minimal_subset _ prime)).mpr (same.symm ▸ prime)
    exact ⟨_,render_member.mpr ⟨r,hr,s,hs,check,rfl⟩,same⟩

private theorem render_row_nodup {p : Phases} {q : Clause Nat} (seen : q ∈ render p) : q.Nodup := by
  obtain ⟨r,hr,s,hs,_,rfl⟩ := render_member.mp seen
  exact List.filter_sublist.nodup (List.nodup_dedup _)

theorem render_count (p : Phases) : (render p).length = (minimal (crossing (pack p.1) (pack p.2))).card := by
  simpa only [List.length_map,Finset.length_toList] using (render_keys p).length_eq

theorem render_bits (p : Phases) :
    (encCNF (render p)).length = (encCNF (emit (minimal (crossing (pack p.1) (pack p.2))))).length := by
  let price (r : Clause Nat) := 2 * (BatchBinary.encRow r).length + 1
  have each (r : Clause Nat) (hr : r ∈ render p) : price r = price r.toFinset.toList := by
    have order : r.Perm r.toFinset.toList := (List.perm_ext_iff_of_nodup (render_row_nodup hr)
      (Finset.nodup_toList _)).mpr (by simp)
    have bits : (BatchBinary.encRow r).length = (BatchBinary.encRow r.toFinset.toList).length :=
      (order.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encLit)).length_eq
    simp [price,bits]
  change (encList BatchBinary.encRow (render p)).length = (encList BatchBinary.encRow (emit _)).length
  rw [length_encList,length_encList]
  change ((render p).map price).sum = ((emit _).map price).sum
  rw [List.map_congr_left each]
  have same := ((render_keys p).map (price ∘ Finset.toList)).sum_eq
  rw [List.map_map] at same
  change ((render p).map fun r => price r.toFinset.toList).sum = _ at same
  rw [emit,List.map_map]
  exact same

theorem render_pack (p : Phases) : pack (render p) = minimal (crossing (pack p.1) (pack p.2)) := by
  ext r
  calc
    r ∈ pack (render p) ↔ r ∈ (render p).map List.toFinset := pack_member.trans List.mem_map.symm
    _ ↔ r ∈ (minimal (crossing (pack p.1) (pack p.2))).toList := (render_keys p).mem_iff
    _ ↔ _ := Finset.mem_toList

theorem render_holds (p : Phases) (a : Nat → Bool) : (render p).eval a = true ↔ Unate.model p a := by
  rw [← (pack_holds (render p) a),render_pack,holds_minimal,crossing_holds,pack_holds,pack_holds]
  rfl

theorem render_scope (p : Phases) : (render p).flatten ⊆ vocabulary p := by
  intro l hl
  obtain ⟨r,hr,seen⟩ := List.mem_flatten.mp hl
  obtain ⟨a,ha,b,hb,_,rfl⟩ := render_member.mp hr
  exact (List.mem_filter.mp seen).1

theorem render_width {p : Phases} (good : hasWide p = false) : ∀ r ∈ render p, r.length ≤ 3 := by
  intro r hr
  have ready := (render_keys p).mem_iff.mp (List.mem_map_of_mem (f := List.toFinset) hr)
  by_contra! long
  have size := List.toFinset_card_of_nodup (render_row_nodup hr)
  have bad := (hasWide_iff p).mpr ⟨_,Finset.mem_toList.mp ready,by rwa [size]⟩
  simp [good] at bad

theorem recognized_optimum {p : Phases} (check : alignedCheck p = true) :
    ∀ g : CNF Nat, (∀ a, g.eval a = true ↔ Unate.model p a) →
      (render p).length ≤ g.length ∧ (encCNF (render p)).length ≤ (encCNF g).length := by
  obtain ⟨sign,first,second⟩ := alignment check
  intro g exactRep
  have exactKey (a : Nat → Bool) : g.eval a = true ↔ Holds a (pack p.1) ∨ Holds a (pack p.2) :=
    (exactRep a).trans (or_congr (pack_holds _ _).symm (pack_holds _ _).symm)
  have best := (pointwise_optimum first second).2 g exactKey
  rw [render_bits]
  exact ⟨(render_count p).trans_le ((emit_rows _).symm.trans_le best.1),best.2⟩

theorem synthesize_spec {p : Phases} {g : CNF Nat} (found : synthesize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ (∀ a, g.eval a = true ↔ Unate.model p a) ∧
      ∀ h : CNF Nat, (∀ a, h.eval a = true ↔ Unate.model p a) →
        g.length ≤ h.length ∧ (encCNF g).length ≤ (encCNF h).length := by
  unfold synthesize at found
  split at found
  · rename_i success
    obtain ⟨signs,short⟩ := Bool.and_eq_true_iff.mp success
    obtain rfl := Option.some.inj found
    exact ⟨render_width (by simpa only [Bool.not_eq_true'] using short),render_holds _,recognized_optimum signs⟩
  · contradiction

theorem accepts_width_three {p : Phases} (ready : alignedCheck p = true) : (synthesize p).isSome = true ↔
    ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a, g.eval a = true ↔ Unate.model p a := by
  obtain ⟨sign,first,second⟩ := alignment ready
  rw [synthesize,ready,Bool.true_and]
  have small : hasWide p = false ↔ ∀ c ∈ minimal (crossing (pack p.1) (pack p.2)), c.card ≤ 3 := by
    exact (Bool.eq_false_iff.trans (not_congr (hasWide_iff p))).trans (by simp only [not_exists,not_and,not_lt])
  have rep := (width_complete first second 3)
  constructor
  · intro someOutput
    have noWide : hasWide p = false := by cases h : hasWide p <;> simp [h] at someOutput ⊢
    obtain ⟨g,wide,models⟩ := rep.mp (small.mp noWide)
    exact ⟨g,wide,fun a => (models a).trans (or_congr (pack_holds _ _) (pack_holds _ _))⟩
  · rintro ⟨g,wide,models⟩
    have noWide := small.mpr (rep.mpr ⟨g,wide,fun a => (models a).trans
      (or_congr (pack_holds _ _).symm (pack_holds _ _).symm)⟩)
    simp [noWide]

end CanonicalResidual.ProjectionWidth.PrimeBasis

#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.accepts_width_three
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.synthesize_spec
