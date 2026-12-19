import ResidualPrivateLinkCommonBoundaryControls

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Minimum

open Cslib.Logic.PL
open Controls (wideFamily common)
open BooleanWitnessAlgebra.Conditional.Syndrome
open WideAuxiliary (ExtendsBy)

set_option maxHeartbeats 1200000

def Represents (f : CNF Nat) (aux : Finset Nat) (target : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, ExtendsBy f aux a ↔ target.eval a = true

private abbrev left (i : Nat) := 2*i+2
private abbrev right (i : Nat) := 2*i+3

private def row (i : Nat) : Clause Nat := [(0,true),(1,true),(left i,true),(right i,true)]

private theorem row_mem (i : Fin n) : row i.val ∈ wideFamily n :=
  List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

private def baseline (v : Nat) : Bool := decide (2 ≤ v)

private def inBlock (i v : Nat) : Prop := v = left i ∨ v = right i

private instance (i v : Nat) : Decidable (inBlock i v) :=
  inferInstanceAs (Decidable (v = left i ∨ v = right i))

private def blockFalse (a : Nat → Bool) (i v : Nat) : Bool :=
  if inBlock i v then false else a v

private theorem blocks_apart {i j v : Nat} (different : j ≠ i) (there : inBlock j v) :
    ¬ inBlock i v := by
  intro here
  rcases there with h | h <;> rcases here with k | k <;> simp only [left,right] at h k <;> omega

private theorem absent_heads (i : Nat) : ¬ inBlock i 0 ∧ ¬ inBlock i 1 := by
  simp [inBlock,left,right]

private theorem baseline_block {i v : Nat} (here : inBlock i v) : baseline v = true := by
  unfold baseline
  apply decide_eq_true
  rcases here with h | h <;> simp only [left,right] at h <;> omega

private theorem baseline_model (n : Nat) : (wideFamily n).eval baseline = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(left i,true),by simp,baseline_block (.inl rfl)⟩

private theorem block_rejects (i : Fin n) :
    (wideFamily n).eval (blockFalse baseline i.val) ≠ true := by
  intro on
  have hit := (CNF.eval_eq_true_iff ..).mp on _ (row_mem i)
  have a : blockFalse baseline i.val 0 = false := by simp [blockFalse,(absent_heads i.val).1,baseline]
  have b : blockFalse baseline i.val 1 = false := by simp [blockFalse,(absent_heads i.val).2,baseline]
  have l : blockFalse baseline i.val (left i.val) = false := by
    exact ite_eq_left (.inl rfl)
  have r : blockFalse baseline i.val (right i.val) = false := by
    exact ite_eq_left (.inr rfl)
  simp [row,Clause.eval_cons,Clause.eval_nil,Literal.eval,a,b,l,r] at hit

private theorem restore_block (i : Fin n) {v : Nat} (belongs : inBlock i.val v) :
    (wideFamily n).eval (Function.update (blockFalse baseline i.val) v true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases equal : j = i.val
  · subst j
    refine ⟨(v,true),?_,Function.update_self ..⟩
    rcases belongs with h | h <;> simp [h]
  · have different : left j ≠ v := fun eq => blocks_apart equal (.inl rfl) (eq.symm ▸ belongs)
    have outside : ¬ inBlock i.val (left j) := blocks_apart equal (.inl rfl)
    refine ⟨(left j,true),by simp,?_⟩
    rw [Function.update_of_ne different]
    exact (ite_eq_right outside).trans (baseline_block (.inl rfl))

private theorem false_clause {f : CNF Nat} {a : Nat → Bool} (off : f.eval a ≠ true) :
    ∃ r ∈ f, r.eval a ≠ true := by
  classical
  by_contra absent
  exact off ((CNF.eval_eq_true_iff ..).mpr (fun r hr =>
    Classical.byContradiction (fun h => absent ⟨r,hr,h⟩)))

/-- If turning a single exterior variable on changes the predicate, it is
visible and a positive occurrence of that name is necessary in the encoding. -/
theorem essential_positive {f target : CNF Nat} {aux : Finset Nat} {a : Nat → Bool} {v : Nat}
    (exact : Represents f aux target) (value : a v = false) (off : target.eval a ≠ true)
    (on : target.eval (Function.update a v true) = true) : v ∉ aux ∧ (v,true) ∈ f.flatten := by
  obtain ⟨b,kept,model⟩ := (exact _).mpr on
  have visible : v ∉ aux := by
    intro hidden
    apply off ((exact a).mp ⟨b,?_,model⟩)
    intro w hw
    have different : w ≠ v := by
      intro eq
      subst w
      exact hw hidden
    exact (kept w hw).trans (Function.update_of_ne different ..)
  refine ⟨visible,?_⟩
  let c := Function.update b v false
  have agrees (w : Nat) (hw : w ∉ aux) : c w = a w := by
    by_cases equal : w = v
    · subst w
      exact (Function.update_self ..).trans value.symm
    · exact (Function.update_of_ne equal ..).trans ((kept w hw).trans (Function.update_of_ne equal ..))
  obtain ⟨r,hr,failed⟩ := false_clause (a := c) (fun yes => off ((exact a).mp ⟨c,agrees,yes⟩))
  have old := (CNF.eval_eq_true_iff ..).mp model r hr
  obtain ⟨l,hl,hval⟩ := (Clause.eval_eq_true_iff ..).mp old
  have name : l.1 = v := by
    by_contra different
    exact failed ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Function.update_of_ne different ..).trans hval⟩)
  have sign : l.2 = true := by
    cases flag : l.2
    · exact (failed ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [c,name,flag]⟩)).elim
    · rfl
  exact List.mem_flatten.mpr ⟨r,hr,(Prod.ext name sign : l = (v,true)) ▸ hl⟩

private theorem tail_essential {f : CNF Nat} {aux : Finset Nat} (exact : Represents f aux (wideFamily n))
    (i : Fin n) {v : Nat} (belongs : inBlock i.val v) :
    v ∉ aux ∧ (v,true) ∈ f.flatten :=
  essential_positive exact (ite_eq_left belongs) (block_rejects i) (restore_block i belongs)

private theorem head_one_model (n : Nat) :
    (wideFamily n).eval (fun v => v == 1) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(1,true),by simp,by decide⟩

private theorem restore_head {a : Nat → Bool} {v : Nat} (head : v = 0 ∨ v = 1) :
    (wideFamily n).eval (Function.update a v true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),?_,Function.update_self ..⟩
  rcases head with rfl | rfl <;> simp

private theorem head_zero_essential {f : CNF Nat} {aux : Finset Nat} (exact : Represents f aux (wideFamily n))
    (positive : 0 < n) : 0 ∉ aux ∧ (0,true) ∈ f.flatten := by
  refine essential_positive exact (a := fun _ => false) rfl ?_ ?_
  · intro h
    have bad := (CNF.eval_eq_true_iff ..).mp h _ (row_mem ⟨0,positive⟩)
    simp [row,Clause.eval_cons,Clause.eval_nil,Literal.eval] at bad
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),by simp,Function.update_self ..⟩

private def Marks (i : Nat) (r : Clause Nat) : Prop := (left i,true) ∈ r ∨ (right i,true) ∈ r

private theorem isolated_failure {f : CNF Nat} {aux : Finset Nat}
    (exact : Represents f aux (wideFamily n)) {b : Nat → Bool}
    (kept : ∀ v ∉ aux, b v = baseline v) (model : f.eval b = true) (i : Fin n) :
    ∃ r ∈ f, Marks i.val r ∧ ∀ j : Fin n, j ≠ i → ¬ Marks j.val r := by
  let c := blockFalse b i.val
  have agrees (v : Nat) (off : v ∉ aux) : c v = blockFalse baseline i.val v := by
    by_cases here : inBlock i.val v
    · simp [c,blockFalse,here]
    · simp [c,blockFalse,here,kept v off]
  obtain ⟨r,hr,failed⟩ := false_clause (a := c)
    (fun on => block_rejects i ((exact _).mp ⟨c,agrees,on⟩))
  refine ⟨r,hr,?_,?_⟩
  · obtain ⟨l,hl,hval⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    have here : inBlock i.val l.1 := by
      by_contra outside
      exact failed ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(ite_eq_right outside : c l.1 = b l.1).trans hval⟩)
    have sign : l.2 = true := by
      cases flag : l.2
      · exact (failed ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [c,blockFalse,here,flag]⟩)).elim
      · rfl
    rcases here with eq | eq
    · exact .inl ((Prod.ext eq sign : l = (left i.val,true)) ▸ hl)
    · exact .inr ((Prod.ext eq sign : l = (right i.val,true)) ▸ hl)
  · intro j different hit
    obtain ⟨v,hv,hit⟩ : ∃ v, inBlock j.val v ∧ (v,true) ∈ r := by
      rcases hit with h | h
      · exact ⟨_,.inl rfl,h⟩
      · exact ⟨_,.inr rfl,h⟩
    have apart : j.val ≠ i.val := fun eq => different (Fin.ext eq)
    have outside := blocks_apart apart hv
    have live := (tail_essential exact j hv).1
    exact failed ((Clause.eval_eq_true_iff ..).mpr
      ⟨(v,true),hit,(ite_eq_right outside : c v = b v).trans ((kept v live).trans (baseline_block hv))⟩)

theorem clause_lower {f : CNF Nat} {aux : Finset Nat} (positive : 0 < n)
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux (wideFamily n)) :
    n+1 ≤ f.length := by
  classical
  by_contra! small
  have cap : f.length ≤ n := by omega
  obtain ⟨b,agree,model⟩ := (exact baseline).mpr (baseline_model n)
  choose picked pickedMem marks noOther using isolated_failure exact agree model
  have injective : Function.Injective picked := by
    intro i j eq
    by_contra different
    apply noOther i j (Ne.symm different)
    rw [eq]
    exact marks j
  let used : Finset (Clause Nat) := Finset.univ.image picked
  have allUsed : used ⊆ f.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    exact List.mem_toFinset.mpr (pickedMem i)
  have chosenCount : used.card = n := by
    change (Finset.univ.image picked).card = n
    rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
  have exhaustive : used = f.toFinset :=
    Finset.eq_of_subset_of_card_le allUsed ((List.toFinset_card_le f).trans (cap.trans_eq chosenCount.symm))
  have assigned {r : Clause Nat} (hr : r ∈ f) : ∃ i, picked i = r := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (exhaustive.symm ▸ List.mem_toFinset.mpr hr)
    exact ⟨i,eq⟩
  have both (i : Fin n) {v : Nat} (hv : inBlock i.val v) : (v,true) ∈ picked i := by
    obtain ⟨r,hr,lit⟩ := List.mem_flatten.mp (tail_essential exact i hv).2
    obtain ⟨j,eq⟩ := assigned hr
    have same : i = j := by
      by_contra different
      apply noOther j i different
      rw [eq]
      rcases hv with h | h
      · exact .inl (h ▸ lit)
      · exact .inr (h ▸ lit)
    subst j
    rwa [eq]
  obtain ⟨r,hr,guard⟩ := List.mem_flatten.mp (head_zero_essential exact positive).2
  obtain ⟨i,eq⟩ := assigned hr
  have l : (left i.val,true) ∈ r := eq ▸ both i (.inl rfl)
  have t : (right i.val,true) ∈ r := eq ▸ both i (.inr rfl)
  let forced : Clause Nat := [(0,true),(left i.val,true),(right i.val,true)]
  have different : forced.Nodup := by simp [forced,left,right]
  have contains : forced ⊆ r := by
    intro v hv
    simp only [forced,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have order : forced.Perm r := (List.subperm_of_subset different contains).perm_of_length_le
    (show r.length ≤ forced.length from width r hr)
  obtain ⟨a,kept,on⟩ := (exact (fun v => v == 1)).mpr (head_one_model n)
  have values (v : Nat) (hv : inBlock i.val v) : a v = false := by
    rw [kept v (tail_essential exact i hv).1]
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := beq_iff_eq.mp h
    rcases hv with h | h <;> simp only [left,right] at h <;> omega
  have atHead : a 0 = false := (kept 0 (head_zero_essential exact positive).1).trans (by decide)
  have failure := (CNF.eval_eq_true_iff ..).mp on r hr
  have wrong : forced.eval a = true := by
    simpa only [Clause.eval_eq_true_iff,order.mem_iff] using failure
  have lOff := values (left i.val) (.inl rfl)
  have rOff := values (right i.val) (.inr rfl)
  simp [forced,Clause.eval_cons,Clause.eval_nil,Literal.eval,atHead,lOff,rOff] at wrong

theorem auxiliary_lower {f : CNF Nat} {aux : Finset Nat} (positive : 0 < n)
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux (wideFamily n)) :
    ∃ v ∈ aux, v ∈ f.vars := by
  classical
  by_contra! unused
  have same (a : Nat → Bool) : f.eval a = true ↔ (wideFamily n).eval a = true := by
    refine ⟨fun on => (exact a).mp ⟨a,fun _ _ => rfl,on⟩,?_⟩
    intro on
    obtain ⟨b,kept,model⟩ := (exact a).mpr on
    exact (CNF.eval_congr (fun v hv => kept v (fun inside => unused v inside hv))).symm ▸ model
  let i : Fin n := ⟨0,positive⟩
  let a := blockFalse baseline i.val
  obtain ⟨r,hr,off⟩ := false_clause (fun yes => block_rejects i ((same a).mp yes))
  have present {v : Nat} (on : (wideFamily n).eval (Function.update a v true) = true) :
      (v,true) ∈ r := by
    have model := (same _).mpr on
    obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    have eq : l.1 = v := by
      by_contra outside
      rw [Function.update_of_ne outside] at holds
      exact off ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,holds⟩)
    have sign : l.2 = true := by simpa [eq] using holds.symm
    exact (Prod.ext eq sign : l = (v,true)) ▸ hl
  have complete : row i.val ⊆ r := by
    intro l hl
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact present (restore_head (.inl rfl))
    · exact present (restore_head (.inr rfl))
    · exact present (restore_block i (.inl rfl))
    · exact present (restore_block i (.inr rfl))
  have unique : (row i.val).Nodup := by simp [row,left,right]
  have four : 4 ≤ r.length := unique.length_le_of_subset complete
  exact (Nat.not_le_of_gt (by omega : 3 < r.length)) (width r hr)

private def binaryTails (n : Nat) : CNF Nat :=
  (List.range n).map fun i => [(left i,true),(right i,true)]

def witness (n : Nat) : CNF Nat :=
  SharedChoice.commonEncode (2*n+2) [(0,true),(1,true)] (binaryTails n)

theorem witness_exact (n : Nat) : Represents (witness n) {2*n+2} (wideFamily n) := by
  have head : ∀ l ∈ ([(0,true),(1,true)] : Clause Nat), l.1 ≠ 2*n+2 := by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> simp
  have tail : ∀ r ∈ binaryTails n, ∀ l ∈ r, l.1 ≠ 2*n+2 := by
    intro r hr l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    have small := List.mem_range.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · change 2*j+2 ≠ 2*n+2
      omega
    · change 2*j+3 ≠ 2*n+2
      omega
  intro a
  have factored := SharedChoice.commonEncode_exact (2*n+2) [(0,true),(1,true)] (binaryTails n) head tail a
  simpa only [witness,SharedChoice.independent,SharedChoice.common,binaryTails,wideFamily,
    List.map_map,Function.comp_def,List.cons_append,List.nil_append] using factored

theorem witness_size (n : Nat) : (witness n).length = n+1 ∧ ∀ r ∈ witness n, r.length ≤ 3 := by
  constructor
  · simp [witness,SharedChoice.commonEncode_size,binaryTails]
  · apply SharedChoice.commonEncode_width (by decide)
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact (le_rfl : 2 ≤ 2)

theorem sharp_minimum (positive : 0 < n) :
    (∃ f : CNF Nat, ∃ aux : Finset Nat, Represents f aux (wideFamily n) ∧
      (∀ r ∈ f, r.length ≤ 3) ∧ f.length = n+1 ∧ aux.card = 1) ∧
    ∀ (f : CNF Nat) (aux : Finset Nat), Represents f aux (wideFamily n) →
      (∀ r ∈ f, r.length ≤ 3) → n+1 ≤ f.length ∧ ∃ v ∈ aux,v ∈ f.vars :=
  ⟨⟨witness n,{2*n+2},witness_exact n,(witness_size n).2,(witness_size n).1,Finset.card_singleton _⟩,
    fun _ _ exact width => ⟨clause_lower positive width exact,auxiliary_lower positive width exact⟩⟩

#print axioms essential_positive
#print axioms clause_lower
#print axioms auxiliary_lower
#print axioms witness_exact
#print axioms sharp_minimum

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Minimum
