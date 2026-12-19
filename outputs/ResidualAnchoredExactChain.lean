import ResidualAnchoredChainMinimum
import ResidualLinearTwoPinRingLiftGeometry

/-! Exact ternary clauses with one indispensable occurrence for every padding pattern. -/
namespace CanonicalResidual.LinearTwoPinMinimum.ExactChain

open Cslib.Logic.PL DistinctSupports
open AnchoredChain (projected cut name cut_name)

set_option maxHeartbeats 1000000

def size (n : Nat) : Nat := 2*n+8

def group (n k : Nat) : Nat :=
  if k < 4 then 0 else if k < 2*n+4 then (k-4)/2+1 else n+1

def digit (n k : Nat) : Nat :=
  if k < 4 then k else if k < 2*n+4 then (k-4)%2 else k-(2*n+4)

def endpoint (n g : Nat) : Prop := g = 0 ∨ g = n+1
instance (n g : Nat) : Decidable (endpoint n g) := inferInstanceAs (Decidable (g = 0 ∨ g = n+1))

def low (d : Nat) : Bool := decide (d % 2 = 1)
def high (d : Nat) : Bool := decide (2 ≤ d)

def mark (g : Nat) : Nat := 5*g+1
def mark2 (g : Nat) : Nat := 5*g+2

private def padded (n g d : Nat) : Row :=
  projected n g ++ (if endpoint n g then [(mark g,low d),(mark2 g,high d)] else [(mark g,low d)])

def sourceRow (n k : Nat) : Row := padded n (group n k) (digit n k)

def source (n : Nat) : CNF Nat := (List.range (size n)).map (sourceRow n)

theorem source_length (n : Nat) : (source n).length = 2*n+8 := by simp [source,size]

private theorem coordinates {n k : Nat} (bound : k < size n) :
    group n k < n+2 ∧ digit n k < (if endpoint n (group n k) then 4 else 2) := by
  by_cases first : k < 4
  · simp [group,digit,first,endpoint]
  · by_cases middle : k < 2*n+4
    · have ne : (k-4)/2 ≠ n := by omega
      simp [group,digit,first,middle,endpoint,ne]
      omega
    · simp [group,digit,first,middle,endpoint,size] at *
      omega

def index (n g d : Nat) : Nat :=
  if g = 0 then d else if g = n+1 then 2*n+4+d else 4+2*(g-1)+d

private theorem index_specs {n g d : Nat} (groupBound : g < n+2)
    (digitBound : d < (if endpoint n g then 4 else 2)) :
    index n g d < size n ∧ group n (index n g d) = g ∧ digit n (index n g d) = d := by
  by_cases first : g = 0
  · subst g
    have good : d < 4 := by simpa [endpoint] using digitBound
    simp [group,digit,index,size,good]
    omega
  · by_cases last : g = n+1
    · subst g
      have good : d < 4 := by simpa [endpoint] using digitBound
      have large : ¬ 2*n+4+d < 4 := by omega
      simp [group,digit,index,size,large]
      omega
    · have good : d < 2 := by simpa [endpoint,first,last] using digitBound
      have before : 4+2*(g-1)+d < 2*n+4 := by omega
      have after : ¬ 4+2*(g-1)+d < 4 := by omega
      simp [group,digit,index,size,first,last,before,after]
      omega

private theorem recover_index (n k : Nat) :
    index n (group n k) (digit n k) = k := by
  by_cases first : k < 4
  · simp [group,digit,index,first]
  · by_cases middle : k < 2*n+4
    · have ne : (k-4)/2 ≠ n := by omega
      simp [group,digit,index,first,middle,ne]
      omega
    · simp [group,digit,index,first,middle]
      omega

private theorem name_ne_mark (i g : Nat) : name i ≠ mark g := by unfold name mark; omega
private theorem name_ne_mark2 (i g : Nat) : name i ≠ mark2 g := by unfold name mark2; omega
private theorem marks_ne (g h : Nat) : mark g ≠ mark2 h := by unfold mark mark2; omega
private theorem mark_inj : Function.Injective mark := by intro i j eq; unfold mark at eq; omega
private theorem mark2_inj : Function.Injective mark2 := by intro i j eq; unfold mark2 at eq; omega

private theorem padded_shape (n g d : Nat) : (padded n g d).length = 3 ∧ (support (padded n g d)).card = 3 := by
  by_cases first : g = 0
  · subst g
    simp [padded,projected,endpoint,support,name_ne_mark,name_ne_mark2,marks_ne]
  · by_cases last : g = n+1
    · subst g
      simp [padded,projected,endpoint,support,name_ne_mark,name_ne_mark2,marks_ne]
    · have part : ¬ endpoint n g := by simp [endpoint,first,last]
      have separated : name (g-1) ≠ name g := by
        intro eq
        unfold name at eq
        omega
      simp [padded,projected,first,last,part,support,name_ne_mark,separated]

theorem source_shape (n : Nat) : RingLift.TripleRows (source n) := by
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact padded_shape n _ _

private theorem row_eval (n k : Nat) (a : Nat → Bool) :
    (sourceRow n k).eval a = true ↔
      (projected n (group n k)).eval a = true ∨
      a (mark (group n k)) = low (digit n k) ∨
      (endpoint n (group n k) ∧ a (mark2 (group n k)) = high (digit n k)) := by
  by_cases first : endpoint n (group n k) <;>
    simp [sourceRow,padded,first,Clause.eval,List.any_append,Literal.eval]

def witness (n k v : Nat) : Bool :=
  if v = mark (group n k) then !(low (digit n k))
  else if v = mark2 (group n k) then !(high (digit n k))
  else cut (group n k) v

private theorem projected_cut {n g h : Nat} (hg : g < n+2) (hh : h < n+2) :
    (projected n g).eval (cut h) = true ↔ g ≠ h := by
  have row := AnchoredChain.cut_payload_exact hg hh
  rw [AnchoredChain.payload_eval hg (AnchoredChain.binary_cut n h)] at row
  exact row

private theorem projected_witness (n k g : Nat) :
    (projected n g).eval (witness n k) = (projected n g).eval (cut (group n k)) := by
  apply Clause.eval_congr
  intro l used
  have agree (i : Nat) : witness n k (name i) = cut (group n k) (name i) := by
    simp [witness,name_ne_mark,name_ne_mark2]
  by_cases first : g = 0
  · simp [projected,first] at used
    rw [used]
    exact agree 0
  · by_cases last : g = n+1
    · simp [projected,last] at used
      rw [used]
      exact agree n
    · simp [projected,first,last] at used
      rcases used with rfl | rfl
      · exact agree (g-1)
      · exact agree g

private theorem digits_differ {e d : Nat} (edge : Prop) [Decidable edge]
    (hd : d < (if edge then 4 else 2)) (he : e < (if edge then 4 else 2)) :
    ((!low e) = low d ∨ (edge ∧ (!high e) = high d)) ↔ d ≠ e := by
  by_cases active : edge
  · simp only [active,ite_true] at hd he
    simp only [active,true_and]
    interval_cases d <;> interval_cases e <;> decide
  · simp only [active,ite_false] at hd he
    simp only [active,false_and,or_false]
    interval_cases d <;> interval_cases e <;> decide

theorem witness_exact {n i k : Nat} (hi : i < size n) (hk : k < size n) :
    (sourceRow n i).eval (witness n k) = true ↔ i ≠ k := by
  have cI := coordinates hi
  have cK := coordinates hk
  rw [row_eval,projected_witness,projected_cut cI.1 cK.1]
  by_cases eq : group n i = group n k
  · have sameLow : witness n k (mark (group n k)) = !(low (digit n k)) := by simp [witness]
    have sameHigh : witness n k (mark2 (group n k)) = !(high (digit n k)) := by
      simp [witness,(Ne.symm (marks_ne _ _))]
    rw [eq,ne_self_iff_false,false_or,sameLow,sameHigh,
      digits_differ (endpoint n (group n k)) (by simpa [eq] using cI.2) cK.2]
    constructor
    · exact fun diff e => diff (congrArg (digit n) e)
    · intro diff e
      apply diff
      rw [← recover_index n i,← recover_index n k,eq,e]
  · exact ⟨fun _ e => eq (congrArg (group n) e),fun _ => .inl eq⟩

theorem source_nodup (n : Nat) : (source n).Nodup := by
  apply (List.nodup_range (n := size n)).map_on
  intro i hi k hk eq
  by_contra different
  have sat := (witness_exact (List.mem_range.mp hi) (List.mem_range.mp hk)).mpr different
  rw [eq] at sat
  exact ((witness_exact (List.mem_range.mp hk) (List.mem_range.mp hk)).mp sat) rfl

theorem source_subsets_open {n : Nat} {f : CNF Nat} (part : f ⊆ source n)
    (few : f.length < size n) : f.Satisfiable := by
  have missing : ∃ k < size n, sourceRow n k ∉ f := by
    by_contra no
    push Not at no
    have all : source n ⊆ f := fun r hr => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      exact no i (List.mem_range.mp hi)
    have large := (source_nodup n).length_le_of_subset all
    rw [source_length] at large
    unfold size at few
    omega
  obtain ⟨k,hk,absent⟩ := missing
  refine ⟨witness n k,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (part hr)
  exact (witness_exact (List.mem_range.mp hi) hk).mpr (fun eq => absent (eq ▸ hr))

private def signs (b c : Bool) : Nat := b.toNat + 2*c.toNat

private theorem signs_spec (b c : Bool) :
    signs b c < 4 ∧ low (signs b c) = b ∧ high (signs b c) = c := by
  cases b <;> cases c <;> decide

theorem group_bound {n k : Nat} (used : k < size n) : group n k < n+2 :=
  (coordinates used).1

theorem source_row_form (n k : Nat) :
    sourceRow n k = projected n (group n k) ++
      (if endpoint n (group n k) then
        [(mark (group n k),low (digit n k)),(mark2 (group n k),high (digit n k))]
      else [(mark (group n k),low (digit n k))]) := rfl

theorem source_variants {n g : Nat} (used : g < n+2) (lowBit highBit : Bool) :
    (projected n g ++ (if endpoint n g then [(mark g,lowBit),(mark2 g,highBit)] else [(mark g,lowBit)]))
      ∈ source n := by
  let h := if endpoint n g then highBit else false
  let d := signs lowBit h
  have bound : d < (if endpoint n g then 4 else 2) := by
    by_cases edge : endpoint n g
    · simpa only [edge,ite_true] using (signs_spec lowBit h).1
    · have bit : lowBit.toNat ≤ 1 := by cases lowBit <;> decide
      simp [d,h,edge,signs,bit]
  obtain ⟨inside,groupEq,digitEq⟩ := index_specs used bound
  have rowHere : sourceRow n (index n g d) ∈ source n := List.mem_map_of_mem (List.mem_range.mpr inside)
  rw [source_row_form,groupEq,digitEq,(signs_spec lowBit h).2.1,(signs_spec lowBit h).2.2] at rowHere
  by_cases shape : endpoint n g <;> simpa [shape,h] using rowHere

private theorem projected_unsat (n : Nat) (a : Nat → Bool)
    (all : ∀ g < n+2,(projected n g).eval a = true) : False := by
  have through (j : Nat) (hj : j ≤ n) : a (name j) = true := by
    induction j with
    | zero => simpa [projected,Clause.eval_cons,Clause.eval_nil,Literal.eval] using all 0 (by omega)
    | succ j ih =>
      have atJ := ih (by omega)
      have rest : j ≠ n := by omega
      simpa [projected,Clause.eval_cons,Clause.eval_nil,Literal.eval,rest,atJ,Nat.succ_eq_add_one] using
        all (j+1) (by omega)
  have last := all (n+1) (by omega)
  simp [projected,Clause.eval_cons,Clause.eval_nil,Literal.eval,through n (by omega)] at last

theorem source_unsat (n : Nat) : ¬ (source n).Satisfiable := by
  rintro ⟨a,yes⟩
  apply projected_unsat n a
  intro g active
  let b := !(a (mark g))
  let c := if endpoint n g then !(a (mark2 g)) else false
  let d := signs b c
  have bound : d < (if endpoint n g then 4 else 2) := by
    by_cases edge : endpoint n g
    · simpa [edge] using (signs_spec b c).1
    · have capped : b.toNat ≤ 1 := by cases b <;> decide
      simp [d,signs,c,edge,capped]
  obtain ⟨inside,atG,atD⟩ := index_specs active bound
  have selected := (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_map_of_mem (List.mem_range.mpr inside))
  rw [row_eval,atG,atD,(signs_spec b c).2.1,(signs_spec b c).2.2] at selected
  rcases selected with done | lowBad | ⟨edge,highBad⟩
  · exact done
  · simp [b] at lowBad
  · simp [c,edge] at highBad

end CanonicalResidual.LinearTwoPinMinimum.ExactChain
