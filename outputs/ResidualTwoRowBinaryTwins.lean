import ResidualSemanticSupportPairLearning
import ResidualTwinFold
import DistinctSupports
import ResidualTwinFixedNative

/-! Two exact ternary rows in an empty binary background can force a new short
clause only by resolving complementary literals over the same two-literal body. -/
namespace CanonicalResidual.Twin.BinaryConsequences

open Cslib.Logic.PL Finset

abbrev Lit := Literal Nat

def Hit (a : Nat → Bool) (r : Row) : Prop := ∃ l ∈ r, a l.1 = l.2

theorem hit_toFinset (a : Nat → Bool) (r : Clause Nat) : Hit a r.toFinset ↔ r.eval a = true := by
  simp only [Hit,List.mem_toFinset,Clause.eval_eq_true_iff]

private theorem eq_of_same_name_of_not_opposite {l t : Lit} (name : t.1 = l.1) (agree : t ≠ opposite l) : t = l := by
  rcases l with ⟨v,b⟩
  rcases t with ⟨w,c⟩
  change w = v at name
  subst w
  cases b <;> cases c <;> simp_all [opposite]

private theorem overwrite_miss {a : Nat → Bool} {d : Row} (miss : ¬ Hit a d) {l : Lit} (away : l ∉ d) :
    ¬ Hit (LocalWitnessRepair.overwrite a l.1 l.2) d := by
  rintro ⟨t,used,yes⟩
  by_cases name : t.1 = l.1
  · have bit : l.2 = t.2 := by simpa [LocalWitnessRepair.overwrite,name] using yes
    exact away ((Prod.ext name bit.symm : t = l) ▸ used)
  · exact miss ⟨t,used,by simpa [LocalWitnessRepair.overwrite,name] using yes⟩

private theorem outside_opposite {r s d : Row} {a : Nat → Bool} (miss : ¬ Hit a d)
    (forces : ∀ b, Hit b r → Hit b s → Hit b d) {l t : Lit}
    (inR : l ∈ r) (outR : l ∉ d) (inS : t ∈ s) (outS : t ∉ d) : t = opposite l := by
  by_contra notOpposite
  let b := LocalWitnessRepair.overwrite (LocalWitnessRepair.overwrite a t.1 t.2) l.1 l.2
  have usesR : Hit b r := ⟨l,inR,by simp [b,LocalWitnessRepair.overwrite]⟩
  have usesS : Hit b s := by
    refine ⟨t,inS,?_⟩
    by_cases name : t.1 = l.1
    · simp [eq_of_same_name_of_not_opposite name notOpposite,b,LocalWitnessRepair.overwrite]
    · simp [b,LocalWitnessRepair.overwrite,name]
  exact overwrite_miss (overwrite_miss miss outS) outR (forces b usesR usesS)

private theorem outside_exists {r d : Row} (large : d.card < r.card) : ∃ l ∈ r, l ∉ d := by
  by_contra none
  have sub : r ⊆ d := fun l hl => Classical.byContradiction fun no => none ⟨l,hl,no⟩
  exact (Nat.not_le_of_lt large) (card_le_card sub)

theorem pair_forces_iff {r s d : Row} (wideR : r.card = 3) (wideS : s.card = 3) (thin : d.card ≤ 2)
    (miss : ∃ a : Nat → Bool, ¬ Hit a d) :
    (∀ a, Hit a r → Hit a s → Hit a d) ↔ ∃ l ∈ r, r.erase l = d ∧ mate r l = s := by
  constructor
  · intro forces
    obtain ⟨a,off⟩ := miss
    obtain ⟨l,inR,outR⟩ := outside_exists (r := r) (d := d) (by omega)
    obtain ⟨t,inS,outS⟩ := outside_exists (r := s) (d := d) (by omega)
    have oppositeSign := outside_opposite off forces inR outR inS outS
    have subR : r.erase l ⊆ d := by
      intro u hu
      obtain ⟨notL,inRow⟩ := mem_erase.mp hu
      by_contra out
      have same := outside_opposite off forces inRow out inS outS
      have inj : Function.Injective opposite := by
        intro x y eq
        have involutive (p : Lit) : opposite (opposite p) = p := by rcases p with ⟨v,b⟩; cases b <;> rfl
        simpa only [involutive] using congrArg opposite eq
      exact notL (inj (same.symm.trans oppositeSign))
    have subS : s.erase t ⊆ d := by
      intro u hu
      obtain ⟨notT,inRow⟩ := mem_erase.mp hu
      by_contra out
      exact notT ((outside_opposite off forces inR outR inRow out).trans oppositeSign.symm)
    have twoR : (r.erase l).card = 2 := by have := card_erase_add_one inR; omega
    have twoS : (s.erase t).card = 2 := by have := card_erase_add_one inS; omega
    have sameR := eq_of_subset_of_card_le subR (by omega)
    have sameS := eq_of_subset_of_card_le subS (by omega)
    refine ⟨l,inR,sameR,?_⟩
    rw [mate,sameR,← oppositeSign,← sameS,insert_erase inS]
  · rintro ⟨l,_,body,rfl⟩ a fromLeft fromRight
    have each : Holds a ({r,mate r l} : Key) := by
      intro c hc
      rcases mem_insert.mp hc with rfl | other
      · exact fromLeft
      · cases mem_singleton.mp other
        exact fromRight
    exact body ▸ holds_body each (by simp) (by simp)

theorem row_card_of_support {r : Clause Nat} (width : r.length = 3)
    (support : (DistinctSupports.support r).card = 3) : r.toFinset.card = 3 := by
  have image : r.toFinset.image Prod.fst = DistinctSupports.support r := by ext; simp [DistinctSupports.support]
  have lower := card_image_le (s := r.toFinset) (f := Prod.fst)
  rw [image,support] at lower
  have upper := List.toFinset_card_le r
  omega

theorem nodup_of_full_card {α : Type} [DecidableEq α] {xs : List α} (full : xs.toFinset.card = xs.length) : xs.Nodup := by
  have size := (List.card_toFinset (l := xs)).symm.trans full
  have same := (List.dedup_sublist xs).eq_of_length_le size.ge
  simpa only [same] using List.nodup_dedup xs

theorem core_empty {f : CNF Nat} (wide : ∀ r ∈ f, r.length = 3) :
    ProjectionWidth.BinaryAffine.binaryCore f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨inF,short⟩ := List.mem_filter.mp hr
  have thin : r.length ≤ 2 := of_decide_eq_true short
  have three := wide r inF
  omega

theorem ternary_notTaut {r : Clause Nat} (width : r.length = 3) (scope : (DistinctSupports.support r).card = 3) :
    ¬ Tautological r.toFinset := by
  rintro ⟨⟨v,b⟩,left,right⟩
  have same : (r.map Prod.fst).Nodup := nodup_of_full_card (by
    change (DistinctSupports.support r).card = (r.map Prod.fst).length
    rw [scope,List.length_map,width])
  have unique := List.inj_on_of_nodup_map same (List.mem_toFinset.mp left) (List.mem_toFinset.mp right) rfl
  exact (by cases b <;> simp : b ≠ !b) (congrArg Prod.snd unique)

theorem miss_of_notTaut {r : Row} (proper : ¬ Tautological r) : ∃ a : Nat → Bool, ¬ Hit a r := by
  refine ⟨fun v => decide ((v,false) ∈ r),?_⟩
  rintro ⟨⟨v,b⟩,used,yes⟩
  cases b
  · have on := decide_eq_true used
    exact Bool.false_ne_true (yes.symm.trans on)
  · exact proper ⟨(v,true),used,of_decide_eq_true yes⟩

theorem fresh_body {f : CNF Nat} (wide : ∀ r ∈ f, r.length = 3 ∧ (DistinctSupports.support r).card = 3)
    {d : Clause Nat} (new : d ∈ SemanticSupport.PairLearning.fresh f) : d.toFinset ∈ bodies (encode f) := by
  obtain ⟨thin,_,⟨a,_,off⟩,p,hp,q,hq,law⟩ := SemanticSupport.PairLearning.fresh_exact.mp new
  have fails : ¬ Hit a d.toFinset := fun hit => Bool.false_ne_true (off.symm.trans ((hit_toFinset _ _).mp hit))
  have cardD : d.toFinset.card ≤ 2 := (List.toFinset_card_le d).trans thin
  have entails : ∀ b, Hit b p.toFinset → Hit b q.toFinset → Hit b d.toFinset := by
    intro b left right
    apply (hit_toFinset _ _).mpr
    exact law b (by rw [core_empty (fun r hr => (wide r hr).1)]; rfl)
      ((hit_toFinset _ _).mp left) ((hit_toFinset _ _).mp right)
  obtain ⟨l,used,same,mateEq⟩ := (pair_forces_iff (row_card_of_support (wide p hp).1 (wide p hp).2)
    (row_card_of_support (wide q hq).1 (wide q hq).2) cardD ⟨a,fails⟩).mp entails
  have encoded (r : Clause Nat) (hr : r ∈ f) : r.toFinset ∈ encode f :=
    mem_filter.mpr ⟨mem_image.mpr ⟨r,List.mem_toFinset.mpr hr,rfl⟩,ternary_notTaut (wide r hr).1 (wide r hr).2⟩
  exact mem_bodies.mpr ⟨p.toFinset,encoded p hp,l,used,mateEq.symm ▸ encoded q hq,same⟩

theorem fresh_empty_of_distinct {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) :
    SemanticSupport.PairLearning.fresh f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  have found := fresh_body shape.1 used
  rw [bodies_empty_of_unique (Paired.distinct_unique shape)] at found
  exact notMem_empty _ found

end CanonicalResidual.Twin.BinaryConsequences
