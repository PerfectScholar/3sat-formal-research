import PolarityRejectionParityCNF

/-! A cut matching forces many distinct suffix responses even when auxiliary variables may
appear on either side of the cut. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

open Cslib.Logic.PL
open PolarityProjection (xorRows xorRows_exact)

abbrev Edge (m : Nat) := {p : Fin m × Fin m // p.1 < p.2}
abbrev Wire (m : Nat) := Fin m ⊕ Edge m

def rowsBetween {m : Nat} (u v : Fin m) : CNF (Wire m) :=
  if ordered : u < v then xorRows (.inl u) (.inl v) (.inr ⟨(u,v),ordered⟩) else []

def formula (m : Nat) : CNF (Wire m) :=
  (List.finRange m).flatMap fun u => (List.finRange m).flatMap (rowsBetween u)

theorem formula_exact {m : Nat} (a : Wire m → Bool) :
    (formula m).eval a = true ↔ ∀ e : Edge m, a (.inr e) = (a (.inl e.val.1) ^^ a (.inl e.val.2)) := by
  simp only [formula,CNF.eval_flatMap_eq_true_iff,List.mem_finRange,true_implies]
  constructor
  · intro yes e
    simpa [rowsBetween,e.property,xorRows_exact] using yes e.val.1 e.val.2
  · intro good u v
    by_cases ordered : u < v
    · have edge := good ⟨(u,v),ordered⟩
      simpa [rowsBetween,ordered,xorRows_exact] using edge
    · simp [rowsBetween,ordered]

theorem formula_ternary (m : Nat) : ∀ row ∈ formula m, row.length = 3 := by
  intro row used
  obtain ⟨u,_,other⟩ := List.mem_flatMap.mp used
  obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp other
  unfold rowsBetween at inside
  split at inside
  · simp only [xorRows,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl <;> rfl
  · exact (List.not_mem_nil inside).elim

theorem formula_clause_bound (m : Nat) : (formula m).length ≤ 4*m^2 := by
  have flat_le {A B : Type} (rows : A → List B) (bound : Nat)
      (small : ∀ a, (rows a).length ≤ bound) (xs : List A) :
      (xs.flatMap rows).length ≤ xs.length*bound := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add (small a) ih |>.trans_eq (Nat.add_comm _ _)
  have small (u v : Fin m) : (rowsBetween u v).length ≤ 4 := by
    unfold rowsBetween
    split <;> simp [xorRows]
  have perTerminal (u : Fin m) : ((List.finRange m).flatMap (rowsBetween u)).length ≤ m*4 := by
    simpa only [List.length_finRange] using flat_le (rowsBetween u) 4 (small u) (List.finRange m)
  have total := flat_le (fun u => (List.finRange m).flatMap (rowsBetween u)) (m*4) perTerminal (List.finRange m)
  simpa only [formula,List.length_finRange,pow_two,Nat.mul_comm 4,Nat.mul_assoc] using total

def restore {m : Nat} (a : Fin m → Bool) : Wire m → Bool :=
  Sum.elim a (fun e => a e.val.1 ^^ a e.val.2)

theorem restore_exact {m : Nat} (a : Fin m → Bool) : (formula m).eval (restore a) = true :=
  (formula_exact _).mpr fun _ => rfl

theorem restore_unique {m : Nat} {a : Wire m → Bool} (good : (formula m).eval a = true) :
    restore (fun v => a (.inl v)) = a := by
  funext w
  cases w with
  | inl _ => rfl
  | inr e => exact ((formula_exact a).mp good e).symm

def stitch {m : Nat} (done : Finset (Wire m)) (a b : Wire m → Bool) (w : Wire m) : Bool :=
  if w ∈ done then a w else b w

structure Matching {m : Nat} (done : Finset (Wire m)) (k : Nat) where
  left : Fin k ↪ Fin m
  right : Fin k ↪ Fin m
  left_past : ∀ i, .inl (left i) ∈ done
  right_future : ∀ i, .inl (right i) ∉ done

namespace Matching

variable {m k : Nat} {done : Finset (Wire m)} (s : Matching done k)

def edge (i : Fin k) : Edge m :=
  if less : s.left i < s.right i then ⟨(s.left i,s.right i),less⟩ else
    ⟨(s.right i,s.left i),lt_of_le_of_ne (le_of_not_gt less) (by
      change s.right i ≠ s.left i
      intro eq
      exact s.right_future i (by rw [eq]; exact s.left_past i))⟩

private theorem xor_edge (a : Fin m → Bool) (i : Fin k) :
    (a (s.edge i).val.1 ^^ a (s.edge i).val.2) = (a (s.left i) ^^ a (s.right i)) := by
  unfold edge
  split
  · rfl
  · exact Bool.xor_comm ..

def pastBit (a : Wire m → Bool) (i : Fin k) : Bool :=
  a (.inl (s.left i)) ^^ (if .inr (s.edge i) ∈ done then a (.inr (s.edge i)) else false)

def futureBit (b : Wire m → Bool) (i : Fin k) : Bool :=
  b (.inl (s.right i)) ^^ (if .inr (s.edge i) ∈ done then false else b (.inr (s.edge i)))

private theorem cancel_left (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> decide
private theorem cancel_right (a b : Bool) : (b ^^ (a ^^ b)) = a := by cases a <;> cases b <;> decide

theorem bits_eq {a b : Wire m → Bool} (model : (formula m).eval (stitch done a b) = true)
    (i : Fin k) : s.pastBit a i = s.futureBit b i := by
  have h := (formula_exact _).mp model (s.edge i)
  rw [s.xor_edge (fun v => stitch done a b (.inl v)) i] at h
  by_cases earlier : .inr (s.edge i) ∈ done
  · simp only [stitch,ite_eq_left earlier,ite_eq_left (s.left_past i),ite_eq_right (s.right_future i)] at h
    simp only [pastBit,futureBit,ite_eq_left earlier,Bool.xor_false,h,cancel_left]
  · simp only [stitch,ite_eq_right earlier,ite_eq_left (s.left_past i),ite_eq_right (s.right_future i)] at h
    simp only [pastBit,futureBit,ite_eq_right earlier,Bool.xor_false,h,cancel_right]

private noncomputable def values (bits : Fin k → Bool) (v : Fin m) : Bool := by
  classical
  exact if hit : ∃ i, s.left i = v then bits hit.choose else
    if hit : ∃ i, s.right i = v then
      if .inr (s.edge hit.choose) ∈ done then bits hit.choose else false
    else false

private theorem values_left (bits : Fin k → Bool) (i : Fin k) : s.values bits (s.left i) = bits i := by
  classical
  have hit : ∃ j, s.left j = s.left i := ⟨i,rfl⟩
  simp only [values,dite_eq_left hit,s.left.injective hit.choose_spec]

private theorem values_right (bits : Fin k → Bool) (i : Fin k) :
    s.values bits (s.right i) = (if .inr (s.edge i) ∈ done then bits i else false) := by
  classical
  have no : ¬ ∃ j, s.left j = s.right i := by
    rintro ⟨j,eq⟩
    exact s.right_future i (eq ▸ s.left_past j)
  have hit : ∃ j, s.right j = s.right i := ⟨i,rfl⟩
  simp only [values,dite_eq_right no,dite_eq_left hit,s.right.injective hit.choose_spec]

theorem realizes (bits : Fin k → Bool) :
    ∃ a : Wire m → Bool, (formula m).eval a = true ∧ ∀ i, s.pastBit a i = bits i := by
  refine ⟨restore (s.values bits),restore_exact _,fun i => ?_⟩
  change (s.values bits (s.left i) ^^ (if .inr (s.edge i) ∈ done then
    s.values bits (s.edge i).val.1 ^^ s.values bits (s.edge i).val.2 else false)) = bits i
  rw [s.xor_edge,s.values_left,s.values_right]
  by_cases earlier : .inr (s.edge i) ∈ done <;> simp [earlier]

include s in
theorem suffix_cover_lower (histories : List (Wire m → Bool))
    (covers : ∀ a b, (formula m).eval (stitch done a b) = true →
      ∃ a' ∈ histories, (formula m).eval (stitch done a' b) = true) :
    2^k ≤ histories.length := by
  classical
  have present (bits : Fin k → Bool) : ∃ a ∈ histories, ∀ i, s.pastBit a i = bits i := by
    obtain ⟨a,model,same⟩ := s.realizes bits
    have sameAssignment : stitch done a a = a := by funext w; simp [stitch]
    have good : (formula m).eval (stitch done a a) = true := sameAssignment.symm ▸ model
    obtain ⟨kept,used,ok⟩ := covers a a good
    exact ⟨kept,used,fun i => (s.bits_eq ok i).trans ((s.bits_eq good i).symm.trans (same i))⟩
  choose kept used read using present
  let select (bits : Fin k → Bool) : ↥histories.toFinset := ⟨kept bits,List.mem_toFinset.mpr (used bits)⟩
  have injective : Function.Injective select := by
    intro x y same
    funext i
    have eq : kept x = kept y := congrArg Subtype.val same
    exact (read x i).symm.trans ((congrArg (fun a => s.pastBit a i) eq).trans (read y i))
  have count := (Nat.card_le_card_of_injective select injective).trans
    (show Nat.card ↥histories.toFinset ≤ histories.length by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact List.toFinset_card_le histories)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using count

end Matching

def pastTerminals {m : Nat} (done : Finset (Wire m)) : Finset (Fin m) :=
  Finset.univ.filter fun v => Sum.inl v ∈ done

@[simp] theorem mem_pastTerminals {m : Nat} {done : Finset (Wire m)} {v : Fin m} :
    v ∈ pastTerminals done ↔ Sum.inl v ∈ done := by simp [pastTerminals]

private theorem pastTerminals_insert_le {m : Nat} (w : Wire m) (done : Finset (Wire m)) :
    (pastTerminals (insert w done)).card ≤ (pastTerminals done).card+1 := by
  cases w with
  | inl v =>
    have shape : pastTerminals (insert (.inl v) done) = insert v (pastTerminals done) := by
      ext x
      simp
    rw [shape]
    exact Finset.card_insert_le ..
  | inr e =>
    have shape : pastTerminals (insert (.inr e) done) = pastTerminals done := by
      ext x
      simp
    rw [shape]
    omega

theorem balanced_cut_lower (n : Nat) {done : Finset (Wire (2*n))}
    (half : (pastTerminals done).card = n) (histories : List (Wire (2*n) → Bool))
    (covers : ∀ a b, (formula (2*n)).eval (stitch done a b) = true →
      ∃ a' ∈ histories, (formula (2*n)).eval (stitch done a' b) = true) :
    2^n ≤ histories.length := by
  classical
  let early := pastTerminals done
  let late := (Finset.univ : Finset (Fin (2*n))) \ early
  have rest : late.card = n := by
    simp only [late,Finset.card_sdiff_of_subset (Finset.subset_univ early),Finset.card_univ,Fintype.card_fin]
    change 2*n-(pastTerminals done).card = n
    rw [half]
    omega
  let pickEarly := (early.equivFinOfCardEq half).symm
  let pickLate := (late.equivFinOfCardEq rest).symm
  let pairing : Matching done n :=
    { left := ⟨fun i => (pickEarly i).val,fun _ _ eq => pickEarly.injective (Subtype.ext eq)⟩
      right := ⟨fun i => (pickLate i).val,fun _ _ eq => pickLate.injective (Subtype.ext eq)⟩
      left_past := fun i => mem_pastTerminals.mp (pickEarly i).property
      right_future := fun i read => (Finset.mem_sdiff.mp (pickLate i).property).2 (mem_pastTerminals.mpr read) }
  exact pairing.suffix_cover_lower histories covers

theorem prefix_with_measure {A : Type} [DecidableEq A] (count : Finset A → Nat)
    (step : ∀ w done, count (insert w done) ≤ count done+1)
    (order : List A) (done : Finset A) (k : Nat)
    (low : count done ≤ k) (high : k ≤ count (done ∪ order.toFinset)) :
    ∃ first rest, order = first ++ rest ∧ count (done ∪ first.toFinset) = k := by
  induction order generalizing done with
  | nil =>
    refine ⟨[],[],rfl,?_⟩
    simp only [List.toFinset_nil,Finset.union_empty] at high ⊢
    omega
  | cons w order ih =>
    by_cases stop : count done = k
    · exact ⟨[],w::order,rfl,by simpa using stop⟩
    · have next : count (insert w done) ≤ k := by
        have bound := step w done
        omega
      have move (xs : List A) : done ∪ (w::xs).toFinset = insert w done ∪ xs.toFinset := by
        ext v
        simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
        tauto
      have enter : k ≤ count (insert w done ∪ order.toFinset) := by rwa [move] at high
      obtain ⟨first,rest,split,balance⟩ := ih (insert w done) next enter
      exact ⟨w::first,rest,congrArg (List.cons w) split,by rwa [move]⟩

theorem every_order_suffix_cover_lower (n : Nat) (order : List (Wire (2*n)))
    (coversTerminals : ∀ v : Fin (2*n), Sum.inl v ∈ order) :
    ∃ first rest, order = first ++ rest ∧
      ∀ histories : List (Wire (2*n) → Bool),
        (∀ a b, (formula (2*n)).eval (stitch first.toFinset a b) = true →
          ∃ a' ∈ histories, (formula (2*n)).eval (stitch first.toFinset a' b) = true) →
        2^n ≤ histories.length := by
  have all : pastTerminals ((∅ : Finset (Wire (2*n))) ∪ order.toFinset) = Finset.univ := by
    ext v
    simp [coversTerminals v]
  have low : (pastTerminals (∅ : Finset (Wire (2*n)))).card ≤ n := by simp [pastTerminals]
  have high : n ≤ (pastTerminals ((∅ : Finset (Wire (2*n))) ∪ order.toFinset)).card := by
    rw [all,Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨first,rest,split,balance⟩ :=
    prefix_with_measure (fun done => (pastTerminals done).card) pastTerminals_insert_le order ∅ n low high
  simp only [Finset.empty_union] at balance
  exact ⟨first,rest,split,balanced_cut_lower n balance⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.Matching.suffix_cover_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.every_order_suffix_cover_lower
