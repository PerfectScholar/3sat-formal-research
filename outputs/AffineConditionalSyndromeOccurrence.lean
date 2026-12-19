import AffineConditionalSyndromeTagged
import ResidualGuardedParityStreamsNativeBarrier

/-! One XOR coordinate per literal occurrence couples global variables and local clause patterns. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open SpanQuotient (Mixed)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

abbrev Mark := Nat × Nat × Literal Nat

def marks (f : CNF Nat) : List Mark :=
  f.zipIdx.flatMap fun p => p.1.zipIdx.map fun l => (p.2, l.2, l.1)

def names (f : CNF Nat) : List Nat :=
  (f.flatten.map Prod.fst).eraseDupsBy (fun a b => decide (a = b))

def variableSources (f : CNF Nat) : List (Nat × List Bool) :=
  (names f).map fun v => (v, [false,true])

def variableRead (_ : Mark) (b : Bool) : Bool := b

def clauseRead (r : Mark) (mask : Bits) : Bool := mask.getD r.2.1 false

def patterns : Options :=
  [[false,false,false], [false,false,true], [false,true,false], [false,true,true],
   [true,false,false], [true,false,true], [true,true,false], [true,true,true]]

def legal (c : Clause Nat) (mask : Bits) : Bool :=
  c.zipIdx.any fun l => mask.getD l.2 false == l.1.2

def clauseSources (f : CNF Nat) : List (Nat × Options) :=
  f.zipIdx.map fun p => (p.2, patterns.filter (legal p.1))

def variableBlocks (f : CNF Nat) : Blocks :=
  paintBlocks (marks f) (fun r => r.2.2.1) variableRead (variableSources f)

def clauseBlocks (f : CNF Nat) : Blocks :=
  paintBlocks (marks f) Prod.fst clauseRead (clauseSources f)

def target (f : CNF Nat) : Bits := List.replicate (marks f).length false

def encode (f : CNF Nat) : Mixed :=
  let z := target f
  (z, (variableBlocks f ++ clauseBlocks f).map fun b => (b,[z]), [])

theorem mark_iff {f : CNF Nat} {j k : Nat} {l : Literal Nat} :
    (j,k,l) ∈ marks f ↔ ∃ c : Clause Nat, (c,j) ∈ f.zipIdx ∧ (l,k) ∈ c.zipIdx := by
  constructor
  · intro used
    obtain ⟨⟨c, i⟩, hc, h⟩ := List.mem_flatMap.mp used
    obtain ⟨⟨lit, pos⟩, hl, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨c,hc,hl⟩
  · rintro ⟨c,hc,hl⟩
    exact List.mem_flatMap.mpr ⟨(c,j),hc,List.mem_map_of_mem hl⟩

private theorem variables_distinct (f : CNF Nat) : ((variableSources f).map Prod.fst).Nodup := by
  simpa only [variableSources, List.map_map, Function.comp_def, List.map_id_fun', id_eq, names] using
    (List.nodup_eraseDupsBy_eq (f.flatten.map Prod.fst))

private theorem clauses_distinct (f : CNF Nat) : ((clauseSources f).map Prod.fst).Nodup := by
  simpa only [clauseSources, List.map_map, Function.comp_def] using List.nodup_zipIdx_map_snd f

private theorem hasVar {f : CNF Nat} {r : Mark} (used : r ∈ marks f) :
    r.2.2.1 ∈ (variableSources f).map Prod.fst := by
  obtain ⟨j,k,l⟩ := r
  obtain ⟨c,hc,hl⟩ := mark_iff.mp used
  have inCNF : c ∈ f := List.mem_iff_getElem?.mpr ⟨j,List.mk_mem_zipIdx_iff_getElem?.mp hc⟩
  have inClause : l ∈ c := List.mem_iff_getElem?.mpr ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp hl⟩
  have source : l.1 ∈ names f :=
    List.mem_eraseDupsBy_eq.mpr (List.mem_map_of_mem (List.mem_flatten.mpr ⟨c,inCNF,inClause⟩))
  exact List.mem_map.mpr ⟨(l.1,[false,true]), List.mem_map_of_mem source, rfl⟩

private theorem hasClause {f : CNF Nat} {r : Mark} (used : r ∈ marks f) :
    r.1 ∈ (clauseSources f).map Prod.fst := by
  obtain ⟨j,k,l⟩ := r
  obtain ⟨c,hc,_⟩ := mark_iff.mp used
  exact List.mem_map.mpr ⟨(j,patterns.filter (legal c)), List.mem_map_of_mem hc, rfl⟩

theorem variables_exact (f : CNF Nat) (x : Word (marks f).length) :
    x ∈ choices (marks f).length (variableBlocks f) ↔
      ∃ a : Nat → Bool, ∀ i : Fin (marks f).length, x i = a (marks f)[i.val].2.2.1 := by
  rw [variableBlocks, tagged_choices _ _ _ _ (variables_distinct f)]
  simp only [ite_eq_left (hasVar (List.getElem_mem (Fin.isLt _))), variableRead]
  refine exists_congr fun a => and_iff_right ?_
  intro r hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  cases a v <;> simp

theorem clauses_exact (f : CNF Nat) (y : Word (marks f).length) :
    y ∈ choices (marks f).length (clauseBlocks f) ↔
      ∃ choose : Nat → Bits, (∀ c j, (c,j) ∈ f.zipIdx → choose j ∈ patterns.filter (legal c)) ∧
        ∀ i : Fin (marks f).length, y i = clauseRead (marks f)[i.val] (choose (marks f)[i.val].1) := by
  rw [clauseBlocks, tagged_choices _ _ _ _ (clauses_distinct f)]
  simp only [ite_eq_left (hasClause (List.getElem_mem (Fin.isLt _)))]
  refine exists_congr fun a => and_congr_left' ?_
  constructor
  · intro chosen c j hc
    exact chosen (j,patterns.filter (legal c)) (List.mem_map_of_mem hc)
  · intro chosen p hp
    obtain ⟨⟨c,j⟩,hc,rfl⟩ := List.mem_map.mp hp
    exact chosen c j hc

theorem legal_witness {c : Clause Nat} {mask : Bits} :
    legal c mask = true ↔
      ∃ l : Literal Nat, ∃ k : Nat, (l,k) ∈ c.zipIdx ∧ mask.getD k false = l.2 := by
  rw [legal, List.any_eq_true]
  constructor
  · rintro ⟨⟨l,k⟩,hl,ok⟩
    exact ⟨l,k,hl,beq_iff_eq.mp ok⟩
  · rintro ⟨l,k,hl,ok⟩
    exact ⟨(l,k),hl,beq_iff_eq.mpr ok⟩

private def slot (a : Nat → Bool) (c : Clause Nat) (k : Nat) : Bool :=
  (c[k]?.map (fun l => a l.1)).getD false

private def pattern (a : Nat → Bool) (c : Clause Nat) : Bits :=
  [slot a c 0, slot a c 1, slot a c 2]

private theorem pattern_listed (a : Nat → Bool) (c : Clause Nat) : pattern a c ∈ patterns := by
  unfold pattern
  cases slot a c 0 <;> cases slot a c 1 <;> cases slot a c 2 <;> decide +kernel

private theorem pattern_read {a : Nat → Bool} {c : Clause Nat} {l : Literal Nat} {k : Nat}
    (width : c.length ≤ 3) (used : (l,k) ∈ c.zipIdx) :
    (pattern a c).getD k false = a l.1 := by
  have loc := List.mk_mem_zipIdx_iff_getElem?.mp used
  have bound : k < 3 := ((List.getElem?_eq_some_iff.mp loc).choose).trans_le width
  have value : slot a c k = a l.1 := by simp [slot,loc]
  rw [← value]
  interval_cases k <;> rfl

private theorem same_bit (x y : Bool) : x + y = 0 ↔ x = y := by cases x <;> cases y <;> decide

theorem encode_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    PairClosure.HasSum (encode f) ↔ f.Satisfiable := by
  let m := (marks f).length
  have targetWidth : (target f).length = m := List.length_replicate
  have targetZero : ofList m (target f) = 0 := by
    funext i
    simp [target,m,ofList,Bool.zero_eq_false]
  unfold PairClosure.HasSum PairClosure.asInstance
  change ofList (target f).length (target f) ∈ choices (target f).length
    (DensePair.unpack ((variableBlocks f ++ clauseBlocks f).map (fun b => (b,[target f]))) ++ []) ↔ _
  rw [targetWidth, targetZero, List.append_nil, neutral_pairs _ _ targetZero, choices_append]
  constructor
  · rintro ⟨x,hx,y,hy,total⟩
    obtain ⟨a,readVar⟩ := (variables_exact f x).mp hx
    obtain ⟨pick,listed,readClause⟩ := (clauses_exact f y).mp hy
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨j,atRow⟩ := List.mem_iff_getElem?.mp hc
    have onRow := List.mk_mem_zipIdx_iff_getElem?.mpr atRow
    obtain ⟨l,k,atLit,hit⟩ := legal_witness.mp (List.mem_filter.mp (listed c j onRow)).2
    have mark := mark_iff.mpr ⟨c,onRow,atLit⟩
    obtain ⟨t,ht,idx⟩ := List.mem_iff_getElem.mp mark
    let i : Fin (marks f).length := ⟨t,ht⟩
    have left := readVar i
    have right := readClause i
    have equal := (same_bit (x i) (y i)).mp (congrFun total i)
    change (marks f)[i.val] = (j,k,l) at idx
    rw [idx] at left right
    have litTrue : a l.1 = l.2 := left.symm.trans (equal.trans (right.trans hit))
    have inClause : l ∈ c := by
      rw [List.mem_iff_getElem?]
      exact ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp atLit⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inClause,by simpa [Literal.eval] using litTrue⟩
  · rintro ⟨a,model⟩
    let pick := fun j : Nat => pattern a (f[j]?.getD [])
    let x : Word m := fun i => a (marks f)[i.val].2.2.1
    let y : Word m := fun i => clauseRead (marks f)[i.val] (pick (marks f)[i.val].1)
    have onRow (c : Clause Nat) (j : Nat) (hc : (c,j) ∈ f.zipIdx) :
        pick j = pattern a c := by simp [pick,List.mk_mem_zipIdx_iff_getElem?.mp hc]
    have inCNF (c : Clause Nat) (j : Nat) (hc : (c,j) ∈ f.zipIdx) : c ∈ f :=
      List.mem_iff_getElem?.mpr ⟨j,List.mk_mem_zipIdx_iff_getElem?.mp hc⟩
    refine ⟨x,(variables_exact f x).mpr ⟨a,fun _ => rfl⟩, y, (clauses_exact f y).mpr ⟨pick,?_,fun _ => rfl⟩,?_⟩
    · intro c j hc
      rw [onRow c j hc]
      refine List.mem_filter.mpr ⟨pattern_listed a c,legal_witness.mpr ?_⟩
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c (inCNF c j hc))
      obtain ⟨k,atLit⟩ := List.mem_iff_getElem?.mp hl
      have used := List.mk_mem_zipIdx_iff_getElem?.mpr atLit
      refine ⟨l,k,used,(pattern_read (width c (inCNF c j hc)) used).trans ?_⟩
      simpa [Literal.eval] using truth
    · funext i
      apply (same_bit (x i) (y i)).mpr
      have used : (marks f)[i.val] ∈ marks f := List.getElem_mem i.isLt
      rcases eq : (marks f)[i.val] with ⟨j,k,l⟩
      rw [eq] at used
      obtain ⟨c,hc,hl⟩ := mark_iff.mp used
      change a (marks f)[i.val].2.2.1 = clauseRead (marks f)[i.val] (pick (marks f)[i.val].1)
      rw [eq, onRow c j hc]
      exact (pattern_read (width c (inCNF c j hc)) hl).symm

end BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence
