import ResidualChoiceFrontierMajorityNative
import ResidualChoiceFrontierLocalWitnessExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Examples

open SemanticScope (overwrite bucket)
open LocalWitness.Examples (leaves Omits)

private theorem in_palette (x : Value) : x ∈ palette := by
  cases x with
  | none => simp [palette]
  | some v => cases v <;> simp [palette]

private def score : Value → Nat
  | none => 0
  | some false => 1
  | some true => 2

private theorem vote_score (a b c : Value) :
    score (vote a b c) = max (min (score a) (score b)) (min (max (score a) (score b)) (score c)) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> decide +kernel

private def ordered (x y : Nat) : Table :=
  ([x,y],palette.flatMap fun a => (palette.filter fun b => decide (score a ≤ score b)).map fun b => [a,b])

private theorem ordered_eval (x y : Nat) (a : Assignment) :
    eval (ordered x y) a = true ↔ score (a x) ≤ score (a y) := by
  rw [eval,List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    have one : p = a x := (List.cons.inj eq).1
    have two : q = a y := (List.cons.inj (List.cons.inj eq).2).1
    exact one ▸ two ▸ of_decide_eq_true (List.mem_filter.mp hq).2
  · intro sorted
    exact List.mem_flatMap.mpr ⟨a x,in_palette _,List.mem_map.mpr
      ⟨a y,List.mem_filter.mpr ⟨in_palette _,decide_eq_true sorted⟩,rfl⟩⟩

theorem order_closed (x y : Nat) : TableClosed (ordered x y) := by
  intro a b c ha hb hc
  have u := (ordered_eval x y a).mp ha
  have v := (ordered_eval x y b).mp hb
  have w := (ordered_eval x y c).mp hc
  apply (ordered_eval x y _).mpr
  simp only [combine,vote_score]
  exact max_le_max (min_le_min u v) (min_le_min (max_le_max u v) w)

private def same (x y : Nat) : Table := ([x,y],palette.map fun k => [k,k])

private theorem same_eval (x y : Nat) (a : Assignment) : eval (same x y) a = true ↔ a x = a y := by
  rw [eval,List.contains_iff_mem]
  constructor
  · intro good
    obtain ⟨k,_,eq⟩ := List.mem_map.mp good
    exact (List.cons.inj eq).1.symm.trans (List.cons.inj (List.cons.inj eq).2).1
  · intro equal
    exact List.mem_map.mpr ⟨a x,in_palette _,by simp [same,equal]⟩

private theorem same_closed (x y : Nat) : TableClosed (same x y) := by
  intro a b c ha hb hc
  apply (same_eval x y _).mpr
  simp only [combine,(same_eval x y a).mp ha,(same_eval x y b).mp hb,(same_eval x y c).mp hc]

def equalityStar (n : Nat) : Network := (leaves n).map (same 0)

private theorem positive_leaf {n i : Nat} (used : i ∈ leaves n) : i ≠ 0 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  exact Nat.succ_ne_zero _

private theorem star_shape (n : Nat) : BinaryClosed (equalityStar n) := by
  intro t ht
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.le_refl 2,same_closed 0 x⟩

theorem equalityStar_total (n : Nat) : decideMajority (equalityStar n) = some true := by
  obtain ⟨b,hit⟩ := decideMajority_total.mpr (fun t ht => (star_shape n t ht).2)
  have valid : Sat (equalityStar n) := by
    refine ⟨fun _ => none,?_⟩
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact (same_eval 0 x _).mpr rfl
  rw [(decideMajority_exact hit).mpr valid] at hit
  exact hit

theorem equalityStar_binary_projection (n : Nat) (a : Assignment) :
    Holds (emitted (equalityStar n) 0) a ↔ ∀ i ∈ leaves n,∀ j ∈ leaves n,a i = a j := by
  have selected : bucket (equalityStar n) 0 = equalityStar n := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    simp [same]
  rw [emitted_exact (star_shape n) a,selected]
  constructor
  · rintro ⟨x,yes⟩ i hi j hj
    have fixes (u : Nat) (hu : u ∈ leaves n) : x = a u := by
      have eq := (same_eval 0 u _).mp (yes _ (List.mem_map_of_mem hu))
      simpa [overwrite,positive_leaf hu] using eq
    exact (fixes i hi).symm.trans (fixes j hj)
  · intro agreed
    by_cases empty : leaves n = []
    · exact ⟨none,fun t ht => by simp [equalityStar,empty] at ht⟩
    · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil (l := leaves n) empty
      refine ⟨a i,?_⟩
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact (same_eval 0 j _).mpr (by simpa [overwrite,positive_leaf hj] using agreed i hi j hj)

private def atThree (x y z : Value) : Assignment := read [1,2,3] [x,y,z]

theorem omitted_color_not_closed : ¬ Closed (Omits 3) := by
  let a := atThree none (some false) (some false)
  let b := atThree none none (some true)
  let c := atThree (some false) (some false) (some true)
  have ha : Omits 3 a := by
    refine ⟨some true,?_⟩
    intro v hv
    change v ∈ [1,2,3] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  have hb : Omits 3 b := by
    refine ⟨some false,?_⟩
    intro v hv
    change v ∈ [1,2,3] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  have hc : Omits 3 c := by
    refine ⟨none,?_⟩
    intro v hv
    change v ∈ [1,2,3] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  intro closure
  obtain ⟨x,omitted⟩ := closure a b c ha hb hc
  cases x with
  | none => exact omitted 1 (by decide) (by decide +kernel)
  | some k =>
    cases k
    · exact omitted 2 (by decide) (by decide +kernel)
    · exact omitted 3 (by decide) (by decide +kernel)

theorem omitted_color_has_no_majority_lift (ts : Network) (closed : ∀ t ∈ ts,TableClosed t) :
    ¬ (∀ a,Omits 3 a ↔ ∃ b,Holds ts b ∧ BlockSummary.agrees (leaves 3) b a) := by
  intro representation
  apply omitted_color_not_closed
  intro a b c ha hb hc
  obtain ⟨x,okX,agreeX⟩ := (representation a).mp ha
  obtain ⟨y,okY,agreeY⟩ := (representation b).mp hb
  obtain ⟨z,okZ,agreeZ⟩ := (representation c).mp hc
  refine (representation _).mpr ⟨combine x y z,holds_closed closed x y z okX okY okZ,?_⟩
  intro v hv
  simp [combine,agreeX v hv,agreeY v hv,agreeZ v hv]

private def pin (v : Nat) (x : Value) : Table := ([v],[[x]])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem concrete_verdicts :
    decideMajority [ordered 0 1,ordered 1 2,pin 0 none,pin 2 (some false)] = some true ∧
    decideMajority [ordered 0 1,ordered 1 2,pin 0 (some true),pin 2 none] = some false ∧
    decideMajority (LocalWitness.Examples.star 3) = none := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Examples
