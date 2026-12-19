import ResidualJointBoundaryOneShared
import ResidualIncidenceSaturatedOneSharedBarrier
import AffineConditionalSyndromeSharedChoice

/-! Exact auxiliary complexity of two four-literal clauses sharing two names. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared

open Cslib.Logic.PL BoundaryStates

set_option maxHeartbeats 900000
set_option maxRecDepth 13000

abbrev Cell := Literal Nat
abbrev Duo := Cell × Cell
abbrev Wires := Duo × Duo × Duo
abbrev Layout := Wires × Bool × Bool
abbrev Assignment := Nat → Bool
abbrev Values := Fin 6 → Bool

def wire (p : Layout) : Fin 6 → Cell :=
  ![p.1.1.1,p.1.1.2,p.1.2.1.1,p.1.2.1.2,p.1.2.2.1,p.1.2.2.2]

def name (p : Layout) (i : Fin 6) : Nat := (wire p i).1

def Shape (p : Layout) : Prop := Function.Injective (name p)

def read (p : Layout) (a : Assignment) (i : Fin 6) : Bool :=
  a (name p i) == (wire p i).2

def value (f g : Bool) (a : Values) : Bool :=
  (a 0 || a 1 || a 2 || a 3) && ((a 0 != f) || (a 1 != g) || a 4 || a 5)

def Target (p : Layout) (a : Assignment) : Prop := value p.2.1 p.2.2 (read p a) = true

private def leftIndices : Finset (Fin 6) := {0,1,2,3}
private def rightIndices : Finset (Fin 6) := {0,1,4,5}

private def rightSign (f g : Bool) (i : Fin 6) : Bool :=
  if i = 0 then !f else if i = 1 then !g else true

theorem value_exact (f g : Bool) (a : Values) : value f g a = true ↔
    (∃ i ∈ leftIndices,a i = true) ∧ (∃ i ∈ rightIndices,a i = rightSign f g i) := by
  simp only [value,Bool.and_eq_true,Bool.or_eq_true]
  have left : (∃ i ∈ leftIndices,a i = true) ↔
      ((a 0 = true ∨ a 1 = true) ∨ a 2 = true) ∨ a 3 = true := by
    simp [leftIndices,or_assoc]
  have right : (∃ i ∈ rightIndices,a i = rightSign f g i) ↔
      (((a 0 != f) = true ∨ (a 1 != g) = true) ∨ a 4 = true) ∨ a 5 = true := by
    cases f <;> cases g <;> simp [rightIndices,rightSign,or_assoc]
  rw [left,right]

private theorem pair_free (pins : Finset (Fin 6)) (few : pins.card ≤ 3) :
    ∃ i ∈ leftIndices,∃ j ∈ rightIndices,i ∉ pins ∧ j ∉ pins ∧ i ≠ j := by
  have leftCount : leftIndices.card = 4 := by decide
  have rightCount : rightIndices.card = 4 := by decide
  have unionCount : (leftIndices ∪ rightIndices).card = 6 := by decide
  obtain ⟨i,hi,offI⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := pins) (t := leftIndices) (by omega)
  obtain ⟨j,hj,offJ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := pins) (t := rightIndices) (by omega)
  by_cases diff : i = j
  · subst j
    have bigger := Finset.card_insert_le i pins
    obtain ⟨k,hk,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert i pins) (t := leftIndices ∪ rightIndices) (by omega)
    obtain ⟨apart,offK⟩ := by simpa using off
    rcases Finset.mem_union.mp hk with left | right
    · exact ⟨k,left,i,hj,offK,offI,apart⟩
    · exact ⟨i,hi,k,right,offI,offK,Ne.symm apart⟩
  · exact ⟨i,hi,j,hj,offI,offJ,diff⟩

private theorem read_inj_at (p : Layout) (i : Fin 6) {a b : Assignment}
    (same : read p a i = read p b i) : a (name p i) = b (name p i) := by
  unfold read at same
  cases s : (wire p i).2 <;> simp_all

noncomputable def write (p : Layout) (bits : Values) (otherwise : Assignment) (v : Nat) : Bool :=
  if found : ∃ i, name p i = v then
    if bits (Classical.choose found) then (wire p (Classical.choose found)).2
    else !(wire p (Classical.choose found)).2
  else otherwise v

theorem read_write {p : Layout} (shape : Shape p) (bits : Values) (otherwise : Assignment) :
    read p (write p bits otherwise) = bits := by
  funext i
  let found : ∃ j, name p j = name p i := ⟨i,rfl⟩
  have same : Classical.choose found = i := shape (Classical.choose_spec found)
  unfold read write
  rw [dite_eq_left found,same]
  cases bits i <;> cases (wire p i).2 <;> decide

private theorem write_absent (p : Layout) (bits : Values) (otherwise : Assignment) {v : Nat}
    (outside : ¬ ∃ i,name p i = v) : write p bits otherwise v = otherwise v := by
  simp [write,outside]

theorem extends_triples {p : Layout} (shape : Shape p) : ExtendsTriples (Target p) := by
  classical
  intro pins few a
  let seen := (Finset.univ : Finset (Fin 6)).filter fun i => name p i ∈ pins
  have size : seen.card ≤ pins.card := by
    rw [← Finset.card_image_of_injective seen shape]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨i,hi,j,hj,offI,offJ,apart⟩ := pair_free seen (size.trans few)
  let bits := Function.update (Function.update (read p a) j (rightSign p.2.1 p.2.2 j)) i true
  refine ⟨write p bits a,?_,?_⟩
  · intro v inside
    by_cases hit : ∃ i,name p i = v
    · obtain ⟨k,rfl⟩ := hit
      have pinned : k ∈ seen := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩
      have kI : k ≠ i := fun eq => offI (eq ▸ pinned)
      have kJ : k ≠ j := fun eq => offJ (eq ▸ pinned)
      apply read_inj_at p k
      rw [read_write shape]
      simp [bits,Function.update_of_ne kI,Function.update_of_ne kJ]
    · exact write_absent p bits a hit
  · unfold Target
    rw [read_write shape,value_exact]
    exact ⟨⟨i,hi,by simp [bits]⟩,⟨j,hj,by simp [bits,Function.update_of_ne apart.symm]⟩⟩

private theorem some_rejected {p : Layout} (shape : Shape p) :
    ∃ a : Assignment,¬ Target p a := by
  refine ⟨write p (fun _ => false) (fun _ => false),?_⟩
  simp [Target,read_write shape,value]

theorem no_zero {p : Layout} (shape : Shape p) {f : CNF Nat}
    (width : ∀ r ∈ f,r.length ≤ 3) : ¬ RepresentsRelation f ∅ (Target p) := by
  intro exact
  obtain ⟨a,no⟩ := some_rejected shape
  apply no
  apply (exact a).mp
  refine ⟨a,fun _ _ => rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  let pins := (r.map Prod.fst).toFinset
  have size : pins.card ≤ 3 :=
    (by simpa only [List.length_map] using List.toFinset_card_le (r.map Prod.fst) :
      pins.card ≤ r.length).trans (width r used)
  obtain ⟨b,same,yes⟩ := extends_triples shape pins size a
  have holds := (OneShared.eval_of_empty_extends f b).mp ((exact b).mpr yes)
  have eq : r.eval b = r.eval a :=
    Clause.eval_congr fun l hl => same l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hl))
  exact eq ▸ ((CNF.eval_eq_true_iff ..).mp holds r used)

private def swapPins (flip : Bool) (i : Fin 6) : Fin 6 :=
  if flip then Equiv.swap 0 1 i else i

private def witnesses : Fin 5 → Values :=
  ![![false,false,true,false,false,false],
    ![false,false,false,true,false,false],
    ![false,true,false,false,true,false],
    ![false,true,false,false,false,true],
    ![true,false,false,false,false,false]]

private def witness (flip : Bool) (i : Fin 5) (v : Fin 6) : Bool :=
  witnesses i (swapPins flip v)

private theorem accepts_witness (flip : Bool) (i : Fin 5) :
    value flip (!flip) (witness flip i) = true := by
  cases flip <;> fin_cases i <;> decide +kernel

private theorem rejects_majority (flip : Bool) (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    value flip (!flip) (fun v => majority (witness flip i v) (witness flip j v) (witness flip k v)) = false := by
  cases flip <;> revert i j k <;> decide +kernel

private def picked (flip : Bool) (i : Fin 6) : Fin 5 :=
  (![4,2,0,1,2,3] : Fin 6 → Fin 5) (swapPins flip i)

private def withFlip (a : Values) (i : Fin 6) (j : Fin 6) : Bool :=
  if j = i then !a j else a j

private theorem essential_flip (flip : Bool) (i : Fin 6) :
    value flip (!flip) (withFlip (witness flip (picked flip i)) i) = false := by
  cases flip <;> fin_cases i <;> decide +kernel

private noncomputable def samples (p : Layout) (i : Fin 5) : Assignment :=
  write p (witness p.2.1 i) (fun _ => false)

private theorem samples_valid {p : Layout} (shape : Shape p) (mixed : p.2.2 = !p.2.1)
    (i : Fin 5) : Target p (samples p i) := by
  unfold samples Target
  rw [read_write shape,mixed]
  exact accepts_witness p.2.1 i

private theorem mixed_exterior {p : Layout} (shape : Shape p) (mixed : p.2.2 = !p.2.1)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p)) (i : Fin 6) :
    name p i ∉ aux := by
  intro inside
  let bits := witness p.2.1 (picked p.2.1 i)
  let a := write p bits (fun _ => false)
  let b := write p (withFlip bits i) (fun _ => false)
  have yes : Target p a := samples_valid shape mixed (picked p.2.1 i)
  have no : ¬ Target p b := by
    change value p.2.1 p.2.2 (read p (write p _ _)) ≠ true
    rw [read_write shape,mixed,essential_flip]
    decide
  have elsewhere (v : Nat) (off : v ≠ name p i) : b v = a v := by
    by_cases hit : ∃ j,name p j = v
    · obtain ⟨j,rfl⟩ := hit
      have apart : j ≠ i := fun h => off (congrArg (name p) h)
      apply read_inj_at p j
      change read p (write p _ _) j = read p (write p _ _) j
      rw [read_write shape,read_write shape]
      simp [withFlip,apart]
    · rw [show b v = false from write_absent p _ _ hit,show a v = false from write_absent p _ _ hit]
  obtain ⟨c,same,model⟩ := (exact a).mpr yes
  exact no ((exact b).mp ⟨c,fun v outside =>
    (same v outside).trans (elsewhere v (fun eq => outside (eq.symm ▸ inside))).symm,model⟩)

private theorem read_majority (p : Layout) (a b c : Assignment) (i : Fin 6) :
    read p (fun v => majority (a v) (b v) (c v)) i =
    majority (read p a i) (read p b i) (read p c i) := by
  change (majority (a (name p i)) (b (name p i)) (c (name p i)) == (wire p i).2) =
    majority (a (name p i) == (wire p i).2) (b (name p i) == (wire p i).2) (c (name p i) == (wire p i).2)
  cases a (name p i) <;> cases b (name p i) <;> cases c (name p i) <;> cases (wire p i).2 <;> decide

private theorem sample_cap {p : Layout} (shape : Shape p) (mixed : p.2.2 = !p.2.1)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p))
    (width : ∀ r ∈ f,r.length ≤ 3) (q : Phase aux) :
    (OneShared.realized f aux (samples p) q).card ≤ 2 := by
  classical
  by_contra! tooMany
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp tooMany
  obtain ⟨a,ag,aa⟩ := OneShared.mem_realized.mp hi
  obtain ⟨b,bg,bb⟩ := OneShared.mem_realized.mp hj
  obtain ⟨c,cg,cc⟩ := OneShared.mem_realized.mp hk
  have actual := phase_majority_of_triples exact (extends_triples shape) width q a b c aa bb cc
  let m (v : Nat) := majority (a v) (b v) (c v)
  have yes : Target p m := (exact _).mp ⟨m,fun _ _ => rfl,actual.2⟩
  have lift {a : Assignment} {s : Fin 5} (same : ∀ v ∉ aux,a v = samples p s v) :
      read p a = witness p.2.1 s := by
    calc
      _ = read p (samples p s) := by
        funext v
        unfold read
        rw [same _ (mixed_exterior shape mixed exact v)]
      _ = _ := read_write shape _ _
  have values : read p m =
      fun v => majority (witness p.2.1 i v) (witness p.2.1 j v) (witness p.2.1 k v) := by
    funext v
    rw [show read p m v = _ from read_majority p a b c v,lift ag,lift bg,lift cg]
  unfold Target at yes
  rw [values,mixed,rejects_majority p.2.1 i j k ij ik jk] at yes
  contradiction

theorem mixed_two_required {p : Layout} (shape : Shape p) (mixed : p.2.2 = !p.2.1)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p))
    (width : ∀ r ∈ f,r.length ≤ 3) : 2 ≤ aux.card := by
  have bound : 5 ≤ 2^aux.card * 2 := by
    simpa using OneShared.capacity exact (samples p) (samples_valid shape mixed) 2
      (sample_cap shape mixed exact width)
  by_contra! few
  have small : 2^aux.card ≤ 2 := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show aux.card ≤ 1 by omega)
  omega

end CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared
