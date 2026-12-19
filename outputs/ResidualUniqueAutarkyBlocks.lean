import ResidualUniqueAutarky
import Mathlib.Data.Nat.Pairing

/-! Change clause frequencies using distinct, satisfiability-preserving rows. -/
namespace CanonicalResidual.AutarkyProfile.UniqueBlocks

open Cslib.Logic.PL ScopePadding AutarkyWidth

def guard : CNF Nat := parityImage 4 []

def main (f : CNF Nat) : CNF Nat := parityImage 4 f

def block (f : CNF Nat) (i : Nat) : CNF Nat := if i = 0 then main f else guard

def demand (f : CNF Nat) : Nat := max (main f).length guard.length + 1

def indices (f : CNF Nat) : List Nat := List.range (demand f + 2)

abbrev tag := Nat.pair

def copy (f : CNF Nat) (i : Nat) : CNF Nat := (block f i).relabel (tag i)

def coreRows (f : CNF Nat) : CNF Nat := (indices f).flatMap (copy f)

/-- Enumerate positive block numbers while skipping the target's own block. -/
def other (i j : Nat) : Nat := if j+1 < i then j+1 else j+2

def boost (i v j : Nat) : Clause Nat := [(tag i v,false),(tag j 2,false),(tag j 4,false)]

def targets (g : CNF Nat) : List Nat := g.distinctVars.filter fun v => v != 2 && v != 4

def votes (f : CNF Nat) (i v : Nat) : CNF Nat :=
  (List.range (demand f)).map fun j => boost i v (other i j)

def boostRows (f : CNF Nat) : CNF Nat :=
  (indices f).flatMap fun i => (targets (block f i)).flatMap (votes f i)

def image (f : CNF Nat) : CNF Nat := (coreRows f ++ boostRows f).dedup

theorem image_nodup (f : CNF Nat) : (image f).Nodup := List.nodup_dedup _

theorem block_as_parity (f : CNF Nat) (i : Nat) :
    block f i = parityImage 4 (if i = 0 then f else []) := by
  by_cases hi : i = 0 <;> simp [block,main,guard,hi]

theorem tag_injective (i : Nat) : Function.Injective (tag i) :=
  fun _ _ h => (Nat.pair_eq_pair.mp h).2

theorem other_spec (f : CNF Nat) (i : Nat) {j : Nat} (within : j ∈ List.range (demand f)) :
    other i j ∈ indices f ∧ other i j ≠ 0 ∧ other i j ≠ i := by
  have lt := List.mem_range.mp within
  simp only [indices,List.mem_range,other]
  split <;> omega

private theorem other_injective (i : Nat) : Function.Injective (other i) := by
  intro a b eq
  unfold other at eq
  split at eq <;> split at eq <;> omega

theorem boost_origin {f : CNF Nat} {r : Clause Nat} (used : r ∈ boostRows f) :
    ∃ i ∈ indices f, ∃ v ∈ (block f i).vars, v ≠ 2 ∧ v ≠ 4 ∧
      ∃ j ∈ indices f, j ≠ 0 ∧ j ≠ i ∧ r = boost i v j := by
  obtain ⟨i,hi,hrow⟩ := List.mem_flatMap.mp used
  obtain ⟨v,hv,hvote⟩ := List.mem_flatMap.mp hrow
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hvote
  obtain ⟨live,signs⟩ := List.mem_filter.mp hv
  have clean : v ≠ 2 ∧ v ≠ 4 := by simpa using signs
  obtain ⟨hj,pos,diff⟩ := other_spec f i ht
  exact ⟨i,hi,v,CNF.mem_distinctVars.mp live,clean.1,clean.2,other i t,hj,pos,diff,rfl⟩

theorem block_anchor (f : CNF Nat) (i : Nat) {v : Nat} (small : v < fenceSize (autarkyCap 8)) :
    v ∈ (block f i).vars := by
  simp only [block_as_parity,parityImage,PolarityChange.vars_formula]
  exact ((autarkyPad_retains 8 (if i = 0 then f else [])).names_eq v).mpr
    (aux_used _ _ small)

theorem copy_mem {f : CNF Nat} {i : Nat} (hi : i ∈ indices f)
    {r : Clause Nat} (hr : r ∈ copy f i) : r ∈ image f :=
  List.mem_dedup.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,hr⟩))

private theorem tagged_literal {i : Nat} {r : Clause Nat} {l : Literal Nat}
    (used : l ∈ r.relabel (tag i)) : ∃ v : Nat, (v,l.2) ∈ r ∧ l.1 = tag i v := by
  obtain ⟨⟨v,b⟩,h,eq⟩ := List.mem_map.mp used
  change (tag i v,b) = l at eq
  subst l
  exact ⟨v,h,rfl⟩

theorem image_name {f : CNF Nat} {w : Nat} (live : w ∈ (image f).vars) :
    ∃ i ∈ indices f, ∃ v ∈ (block f i).vars, w = tag i v := by
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with local_ | extra
  · obtain ⟨i,hi,present⟩ := List.mem_flatMap.mp local_
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp present
    obtain ⟨v,hv,eq⟩ := tagged_literal hb
    exact ⟨i,hi,v,CNF.mem_vars.mpr ⟨s,hs,b,hv⟩,eq⟩
  · obtain ⟨i,hi,v,hv,_,_,j,hj,_,_,rfl⟩ := boost_origin extra
    simp only [boost,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h
    · exact ⟨i,hi,v,hv,congrArg Prod.fst h⟩
    · exact ⟨j,hj,2,block_anchor f j (by decide),congrArg Prod.fst h⟩
    · exact ⟨j,hj,4,block_anchor f j (by decide),congrArg Prod.fst h⟩

private theorem rows_card_le {a b : CNF Nat} (uniq : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  rw [← List.toFinset_card_of_nodup uniq]
  exact (Finset.card_le_card (show a.toFinset ⊆ b.toFinset from fun _ h =>
    List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)))).trans (List.toFinset_card_le b)

private theorem positive_bound (f : CNF Nat) (i v : Nat) :
    occurrences (image f) (tag i v,true) ≤ (block f i).length := by
  unfold occurrences
  rw [← show (copy f i).length = (block f i).length by simp [copy,CNF.relabel]]
  apply rows_card_le ((image_nodup f).sublist (by exact List.filter_sublist))
  intro r hr
  obtain ⟨source,hit⟩ := List.mem_filter.mp hr
  have pos := List.contains_iff_mem.mp hit
  rcases List.mem_append.mp (List.mem_dedup.mp source) with local_ | extra
  · obtain ⟨j,_,inside⟩ := List.mem_flatMap.mp local_
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
    obtain ⟨w,_,eq⟩ := tagged_literal pos
    obtain ⟨rfl,_⟩ := Nat.pair_eq_pair.mp eq
    exact List.mem_map_of_mem hs
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := boost_origin extra
    simp [boost] at pos

private theorem negative_bound (f : CNF Nat) (i v : Nat) (hi : i ∈ indices f)
    (live : v ∈ (block f i).vars) (notTwo : v ≠ 2) (notFour : v ≠ 4) :
    demand f ≤ occurrences (image f) (tag i v,false) := by
  have len : (votes f i v).length = demand f := by simp [votes]
  rw [← len]
  apply rows_card_le
  · unfold votes
    apply List.Nodup.map _ List.nodup_range
    intro a b eq
    have labels : tag (other i a) 2 = tag (other i b) 2 := by
      simpa [boost] using eq
    exact other_injective i (Nat.pair_eq_pair.mp labels).1
  · intro r hr
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_dedup.mpr
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr
        ⟨v,List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr live,by simp [notTwo,notFour]⟩,hr⟩⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
      exact List.contains_iff_mem.mpr (by simp [boost])

private theorem prefers_false (f : CNF Nat) (i v : Nat) (hi : i ∈ indices f)
    (live : v ∈ (block f i).vars) (notTwo : v ≠ 2) (notFour : v ≠ 4) :
    prefers (image f) (tag i v) = false := by
  have p := positive_bound f i v
  have q := negative_bound f i v hi live notTwo notFour
  have cap : (block f i).length < demand f := by
    by_cases zero : i = 0
    · simp only [block,zero,ite_true,demand]
      exact Nat.lt_succ_of_le (Nat.le_max_left ..)
    · simp only [block,zero,ite_false,demand]
      exact Nat.lt_succ_of_le (Nat.le_max_right ..)
  exact decide_eq_false (by omega)

private theorem restricted_autarky {f : CNF Nat} {i : Nat} (hi : i ∈ indices f)
    {a : Finset Nat} {value : Nat → Bool} (safe : Autarky (image f) a value) :
    Autarky (block f i) ((block f i).vars.toFinset.filter fun v => tag i v ∈ a)
      (value ∘ tag i) := by
  intro r hr touching
  obtain ⟨⟨w,b⟩,hw,marked⟩ := touching
  have outer := copy_mem hi (List.mem_map_of_mem (f := Clause.relabel (tag i)) hr)
  have hit : (tag i w,b) ∈ r.relabel (tag i) := List.mem_map_of_mem hw
  obtain ⟨l,hl,chosen,good⟩ := safe _ outer ⟨(tag i w,b),hit,(Finset.mem_filter.mp marked).2⟩
  obtain ⟨v,hv,tagged⟩ := tagged_literal hl
  have present : v ∈ (block f i).vars.toFinset :=
    List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hv⟩)
  exact ⟨(v,l.2),hv,Finset.mem_filter.mpr ⟨present,tagged ▸ chosen⟩,by simpa [tagged] using good⟩

private theorem no_candidates (f : CNF Nat) (o : Option Nat) : greatest (image f) o = [] := by
  by_contra ne
  let a := (greatest (image f) o).toFinset
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  have within := greatest_within (image f) o (List.mem_toFinset.mpr hx)
  obtain ⟨i,hi,v,hv,rfl⟩ := image_name (List.mem_toFinset.mp within)
  let localSet := (block f i).vars.toFinset.filter fun w => tag i w ∈ a
  have someLocal : localSet.Nonempty :=
    ⟨v,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,List.mem_toFinset.mpr hx⟩⟩
  have safe := restricted_autarky hi (greatest_sound (image f) o)
  have sub : localSet ⊆ (block f i).vars.toFinset := fun _ h => (Finset.mem_filter.mp h).1
  let b := profile (image f) o ∘ tag i
  have need : 4 ≤ (localSet.filter fun w => b w = true).card := by
    have inside : localSet ⊆ (parityImage 4 (if i = 0 then f else [])).vars.toFinset := by
      rw [← block_as_parity f i]
      exact sub
    have valid : Autarky (parityImage 4 (if i = 0 then f else [])) localSet b := by
      rw [← block_as_parity f i]
      exact safe
    exact parity_sign_lower 4 (by decide) _ inside someLocal valid true
  let exceptions := (o.map fun w => (Nat.unpair w).2).toList.toFinset
  have limit : (localSet.filter fun w => b w = true).card ≤ 3 := by
    have small : (localSet.filter fun w => b w = true) ⊆ ({2,4} : Finset Nat) ∪ exceptions := by
      intro w hw
      obtain ⟨used,sign⟩ := Finset.mem_filter.mp hw
      by_cases two : w = 2
      · simp [two]
      by_cases four : w = 4
      · simp [four]
      have vote := prefers_false f i w hi (List.mem_toFinset.mp (sub used)) two four
      change (if o == some (tag i w) then !prefers (image f) (tag i w)
        else prefers (image f) (tag i w)) = true at sign
      rw [vote] at sign
      have same : o = some (tag i w) := by
        cases o <;> simp_all
      simp [exceptions,same,Nat.unpair_pair]
    refine (Finset.card_le_card small).trans ?_
    exact (Finset.card_union_le _ _).trans (by cases o <;> simp [exceptions])
  omega

theorem monochromatic (f : CNF Nat) : UniformAutarky.MonochromaticOccurrences (image f) := by
  intro w used b
  obtain ⟨i,hi,v,hv,rfl⟩ := image_name used
  rw [block_as_parity] at hv
  obtain ⟨r,hr,hit,all⟩ := parity_monochromatic 4 (by decide) _ v hv b
  rw [← block_as_parity f i] at hr
  refine ⟨r.relabel (tag i),copy_mem hi (List.mem_map_of_mem hr),List.mem_map_of_mem hit,?_⟩
  intro l hl
  obtain ⟨s,hs,e⟩ := List.mem_map.mp hl
  exact (congrArg Prod.snd e).symm.trans (all s hs)

theorem image_fixed (f : CNF Nat) : prepare (image f) = image f :=
  prepare_fixed_of_no_candidates (no_candidates f) (monochromatic f)

def guardModel : Nat → Bool := PolarityChange.assignment parityMask (fun _ => true)

theorem guard_model : guard.eval guardModel = true := by
  rw [guard,parityImage,PolarityChange.formula_eval,guardModel,PolarityChange.assignment_inverse]
  have good := autarkyPad_lift 8 ([] : CNF Nat) (fun _ => true) rfl
  have allTrue : lift (autarkyCap 8) (fun _ => true) = fun _ => true := by
    funext w
    simp [lift]
  simpa only [allTrue] using good

theorem image_sat (f : CNF Nat) : (image f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    have h : (copy f 0).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp ha r (copy_mem (by simp [indices]) hr)
    apply (parity_image_sat 4 f).mp
    exact ⟨a ∘ tag 0,by simpa only [copy,CNF.eval_relabel,block,ite_true,main] using h⟩
  · intro sat
    obtain ⟨a,ha⟩ := (parity_image_sat 4 f).mpr sat
    let lift (w : Nat) := if (Nat.unpair w).1 = 0 then a (Nat.unpair w).2 else guardModel (Nat.unpair w).2
    have local_ (i : Nat) : (copy f i).eval lift = true := by
      rw [copy,CNF.eval_relabel]
      have value : lift ∘ tag i = if i = 0 then a else guardModel := by
        funext v
        by_cases hi : i = 0 <;> simp [lift,Nat.unpair_pair,hi]
      rw [value,block]
      by_cases hi : i = 0
      · simpa only [hi,ite_true,main] using ha
      · simpa only [hi,ite_false] using guard_model
    refine ⟨lift,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp (List.mem_dedup.mp hr) with inside | extra
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp inside
      exact (CNF.eval_eq_true_iff ..).mp (local_ i) r h
    · obtain ⟨i,_,v,_,_,_,j,_,nonzero,_,rfl⟩ := boost_origin extra
      apply (Clause.eval_eq_true_iff ..).mpr
      exact ⟨(tag j 2,false),by simp [boost],by
        simp [lift,Nat.unpair_pair,nonzero,guardModel,parityMask,PolarityChange.assignment,
          SignedPropagationSubstitution.signedValue]⟩

end CanonicalResidual.AutarkyProfile.UniqueBlocks

#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.image_fixed
#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.image_sat
