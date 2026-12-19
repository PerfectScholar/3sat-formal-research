import AffineConditionalSyndromeShortDense
import AffineConditionalSyndromeFiberLinear
import AffineConditionalSyndromeTagged

/-! Translate each explicit row by the sum of its options, then test a designated
row against the span of the other rows before constructing any choice table. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.NonzeroReflection

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

private abbrev U := encUnary
private abbrev W := encBits
private abbrev R := encOptions
private abbrev B := encBlocks

def reflectRow (m : Nat) (row : Options) : Options :=
  row.map fun w => listXor m [w,listXor m row]

def reflect (q : Instance) : Instance :=
  (listXor q.1.length [],q.2.map (reflectRow q.1.length))

private theorem reflectRow_poly :
    ComputableInPolyTime (fun p : Nat × Options => reflectRow p.1 p.2) (encPair U R) R := by
  let A := encPair U R
  let input := fst A W
  let offset := bitsXorWithInput input.fst' input.snd'
  exact mapWithInput (f := fun (p : Nat × Options) w => listXor p.1 [w,listXor p.1 p.2])
    (snd U R) (twoXor_poly.comp (input.fst'.prod ((snd A W).prod offset)))

theorem reflect_poly : ComputableInPolyTime reflect encInstance encInstance := by
  let bits := fst W B
  let width := length_bits.comp bits
  let rows := mapWithInput (f := fun (q : Instance) row => reflectRow q.1.length row)
    (snd W B) (reflectRow_poly.comp ((width.comp (fst encInstance R)).prod (snd encInstance R)))
  exact (bitsXorWithInput width (const ([] : Options))).prod rows

private theorem shift_cancel {m : Nat} (x y a : Word m) : x + a = y ↔ x = y + a := by
  constructor
  · intro h
    rw [← h,add_assoc,FiberMass.vector_double,add_zero]
  · intro h
    rw [h,add_assoc,FiberMass.vector_double,add_zero]

theorem choices_reflect (m : Nat) (rows : Blocks) (z : Word m) :
    z ∈ choices m (rows.map (reflectRow m)) ↔
      z + ofList m (listXor m rows.flatten) ∈ choices m rows := by
  induction rows generalizing z with
  | nil =>
    have zero : ofList m (listXor m []) = 0 := by rw [DensePair.xor_list_read]; rfl
    simp only [List.map_nil,List.flatten_nil,zero,add_zero]
  | cons row rows ih =>
    have offset : ofList m (listXor m (row :: rows).flatten) =
        ofList m (listXor m row) + ofList m (listXor m rows.flatten) := by
      simp only [List.flatten_cons,DensePair.xor_list_read,List.map_append,List.sum_append]
    constructor
    · rintro ⟨w,hw,y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      refine ⟨x,hx,_,(ih y).mp hy,?_⟩
      rw [offset,ofList_listXor_pair]
      let a := ofList m (listXor m row)
      let b := ofList m (listXor m rows.flatten)
      change ofList m x + (y + b) = (ofList m x + a + y) + (a + b)
      calc
        _ = (ofList m x + (y + b)) + (a + a) := by rw [FiberMass.vector_double,add_zero]
        _ = _ := by abel
    · rintro ⟨x,hx,y,hy,eq⟩
      let b := ofList m (listXor m rows.flatten)
      have next : y + b ∈ choices m (rows.map (reflectRow m)) := (ih _).mpr (by
        change (y + b) + b ∈ choices m rows
        rwa [add_assoc,FiberMass.vector_double,add_zero])
      refine ⟨_,List.mem_map_of_mem (f := fun w => listXor m [w,listXor m row]) hx,_,next,?_⟩
      rw [ofList_listXor_pair]
      calc
        _ = (ofList m x + y) + (ofList m (listXor m row) + b) := by abel
        _ = z := (shift_cancel _ _ _).mpr (by simpa only [offset,b] using eq)

theorem reflect_exact {q : Instance} (target : q.1 = listXor q.1.length q.2.flatten) :
    RePair.HasSum (reflect q) ↔ RePair.HasSum q := by
  unfold RePair.HasSum reflect
  dsimp only
  have zero : ofList q.1.length (listXor q.1.length []) = 0 := by rw [DensePair.xor_list_read]; rfl
  rw [length_listXor,zero,choices_reflect,zero_add,← target]

theorem reflectRow_three {m : Nat} {row : Options} {a b : Word m}
    (form : (row.map (ofList m)).Perm [0,a,b]) :
    ((reflectRow m row).map (ofList m)).Perm [a+b,b,a] := by
  have shift : ofList m (listXor m row) = a + b := by
    rw [DensePair.xor_list_read,form.sum_eq]
    simp
  have mapped := form.map (fun v => v + (a + b))
  have cancelA : a + (a + b) = b := by rw [← add_assoc,FiberMass.vector_double,zero_add]
  have cancelB : b + (a + b) = a := by rw [add_comm a b,← add_assoc,FiberMass.vector_double,zero_add]
  simp only [List.map_cons,List.map_nil,zero_add,cancelA,cancelB] at mapped
  have reads : (reflectRow m row).map (ofList m) =
      (row.map (ofList m)).map (fun v => v + (a + b)) := by
    simp only [reflectRow,List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply,ofList_listXor_pair,shift]
  rwa [reads]

def restrictRow (t : Bits) (others : Blocks) (row : Options) : Options :=
  row.filter fun w => inSpan others.flatten (listXor t.length [w,t])

theorem restrictRow_poly :
    ComputableInPolyTime (fun p : Bits × Blocks × Options => restrictRow p.1 p.2.1 p.2.2)
      (encPair W (encPair B R)) R := by
  let A := encPair W (encPair B R)
  let input := fst A W
  let width := length_bits.comp input.fst'
  let needed := twoXor_poly.comp (width.prod ((snd A W).prod input.fst'))
  let cols := (flatten W).comp input.snd'.fst'
  exact filterWithInput
    (test := fun (p : Bits × Blocks × Options) w => inSpan p.2.1.flatten (listXor p.1.length [w,p.1]))
    (snd W (encPair B R)).snd' (inSpan_poly.comp (cols.prod needed))

theorem restrictRow_exact (t : Bits) (left right : Blocks) (row : Options) :
    RePair.HasSum (t,left ++ restrictRow t (left ++ right) row :: right) ↔
      RePair.HasSum (t,left ++ row :: right) := by
  unfold RePair.HasSum
  dsimp only
  rw [Occurrence.choices_append,Occurrence.choices_append]
  constructor
  · rintro ⟨x,hx,_,⟨v,hv,y,hy,rfl⟩,eq⟩
    exact ⟨x,hx,_,⟨v,(List.mem_filter.mp hv).1,y,hy,rfl⟩,eq⟩
  · rintro ⟨x,hx,_,⟨v,hv,y,hy,rfl⟩,eq⟩
    refine ⟨x,hx,_,⟨v,List.mem_filter.mpr ⟨hv,?_⟩,y,hy,rfl⟩,eq⟩
    rw [inSpan_exact,length_listXor,ofList_listXor_pair]
    have sum : x + y ∈ choices t.length (left ++ right) :=
      (Occurrence.choices_append ..).mpr ⟨x,hx,y,hy,rfl⟩
    have needed : ofList t.length v + ofList t.length t = x + y := by
      rw [← eq,show ofList t.length v + (x + (ofList t.length v + y)) =
        (ofList t.length v + ofList t.length v) + (x + y) by abel,
        FiberMass.vector_double,zero_add]
    exact needed.symm ▸ choices_span sum

theorem restrictRow_three_lengths {t : Bits} {others : Blocks} {row : Options}
    {a b : Word t.length} (zero : ofList t.length t = 0)
    (form : (row.map (ofList t.length)).Perm [a+b,b,a]) :
    let n := (restrictRow t others row).length
    n = 0 ∨ n = 1 ∨ n = 3 := by
  classical
  let space := span t.length others.flatten
  let keep : Word t.length → Bool := fun v => decide (v ∈ space)
  have test (w : Bits) : inSpan others.flatten (listXor t.length [w,t]) =
      keep (ofList t.length w) := by
    apply Bool.eq_iff_iff.mpr
    rw [inSpan_exact,length_listXor,ofList_listXor_pair,zero,add_zero]
    simp [keep,space]
  have count : (restrictRow t others row).length =
      ([a+b,b,a].filter keep).length := by
    have cards := (form.filter keep).length_eq
    rw [List.filter_map,List.length_map] at cards
    simpa only [restrictRow,Function.comp_def,test] using cards
  dsimp only
  rw [count]
  have add (ha : keep a = true) (hb : keep b = true) : keep (a + b) = true :=
    decide_eq_true (space.add_mem (of_decide_eq_true ha) (of_decide_eq_true hb))
  have cancelA (ha : keep a = true) (hc : keep (a + b) = true) : keep b = true := by
    have sum := space.add_mem (of_decide_eq_true ha) (of_decide_eq_true hc)
    change a + (a + b) ∈ space at sum
    rw [← add_assoc,FiberMass.vector_double,zero_add] at sum
    exact decide_eq_true sum
  have cancelB (hb : keep b = true) (hc : keep (a + b) = true) : keep a = true := by
    have sum := space.add_mem (of_decide_eq_true hb) (of_decide_eq_true hc)
    change b + (a + b) ∈ space at sum
    rw [add_comm a b,← add_assoc,FiberMass.vector_double,zero_add] at sum
    exact decide_eq_true sum
  cases ha : keep a <;> cases hb : keep b <;> cases hc : keep (a + b) <;>
    simp [ha,hb,hc]
  · exact (Bool.noConfusion (ha.symm.trans (cancelB hb hc)))
  · exact (Bool.noConfusion (hb.symm.trans (cancelA ha hc)))
  · exact (Bool.noConfusion (hc.symm.trans (add ha hb)))

end BooleanWitnessAlgebra.Conditional.Syndrome.NonzeroReflection
