import ResidualScopeExteriorTrace

/-! Two chains give a square set of independently necessary exterior pins. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.MaskLower

open Cslib.Logic.PL

abbrev Cell (k : Nat) := Fin k × Fin k

private abbrev index (k : Nat) : Cell k ≃ Fin (k*k) := finProdFinEquiv

private def pick (right : Bool) (i : Nat) : Nat := 4*i + if right then 1 else 0
private def flag (right : Bool) (i : Nat) : Nat := 4*i + if right then 3 else 2

def scope (k : Nat) : List Nat := List.range (4*k) ++ [flag false k, flag true k]

def address (k : Nat) (i : Cell k) : Nat := 4*k+4+(index k i).val

theorem scope_length (k : Nat) : (scope k).length = 4*k+2 := by simp [scope]

private theorem pick_mem {k i : Nat} (h : i < k) (b : Bool) : pick b i ∈ scope k := by
  apply List.mem_append_left
  apply List.mem_range.mpr
  cases b <;> simp [pick] <;> omega

private theorem flag_mem {k i : Nat} (h : i ≤ k) (b : Bool) : flag b i ∈ scope k := by
  obtain lt | rfl := h.lt_or_eq
  · apply List.mem_append_left
    apply List.mem_range.mpr
    cases b <;> simp [flag] <;> omega
  · cases b <;> simp [scope]

theorem address_outside {k : Nat} (i : Cell k) : address k i ∉ scope k := by
  simp [scope,address,flag]
  omega

theorem address_injective (k : Nat) : Function.Injective (address k) := by
  intro p q same
  apply (index k).injective
  apply Fin.ext
  unfold address at same
  omega

private def step (b : Bool) (i : Nat) : Clause Nat :=
  [(flag b i,false),(pick b i,true),(flag b (i+1),true)]

private def bank (k : Nat) (b : Bool) : CNF Nat :=
  [[(flag b 0,true)],[(flag b k,false)]] ++ (List.range k).map (step b)

private def constraint {k : Nat} (sign : Cell k → Bool) (i : Cell k) : Clause Nat :=
  [(pick false i.1,false),(pick true i.2,false),(address k i,!sign i)]

private def mixed {k : Nat} (sign : Cell k → Bool) : CNF Nat :=
  (List.finRange (k*k)).map (constraint sign ∘ (index k).symm)

def family {k : Nat} (sign : Cell k → Bool) : CNF Nat := bank k false ++ bank k true ++ mixed sign

private theorem all_banks_short {k : Nat} {b : Bool} : WidthThree (bank k b) := by
  intro r in_
  rw [bank,List.mem_append] at in_
  rcases in_ with units | steps
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at units
    rcases units with rfl | rfl <;> simp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp steps
    simp [step]

theorem family_width {k : Nat} (sign : Cell k → Bool) : WidthThree (family sign) := by
  intro r in_
  rcases List.mem_append.mp in_ with bankRows | mixedRows
  · rcases List.mem_append.mp bankRows with left | right
    · exact all_banks_short _ left
    · exact all_banks_short _ right
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mixedRows
    simp [constraint,Function.comp_apply]

theorem family_length {k : Nat} (sign : Cell k → Bool) : (family sign).length = k*k+2*k+4 := by
  simp [family,bank,mixed]
  omega

theorem family_unsigned {k : Nat} (a b : Cell k → Bool) :
    (family a).map (List.map Prod.fst) = (family b).map (List.map Prod.fst) := by
  simp [family,mixed,List.map_map,Function.comp_def,constraint]

private theorem bank_step_mem {k i : Nat} (small : i < k) (b : Bool) : step b i ∈ bank k b :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr small,rfl⟩)

private theorem some_pick {k : Nat} {b : Bool} {u : Nat → Bool} (yes : (bank k b).eval u = true) :
    ∃ i : Fin k, u (pick b i) = true := by
  have eval := (CNF.eval_eq_true_iff ..).mp yes
  have start : u (flag b 0) = true := by
    simpa [Clause.eval_cons,Literal.eval] using eval [(flag b 0,true)] (by simp [bank])
  have stop : u (flag b k) = false := by
    simpa [Clause.eval_cons,Literal.eval] using eval [(flag b k,false)] (by simp [bank])
  by_contra! none
  have force : ∀ i ≤ k, u (flag b i) = true := by
    intro i
    induction i with
    | zero => exact fun _ => start
    | succ i ih =>
      intro bounded
      have small : i < k := by omega
      have off : u (pick b i) = false := Bool.eq_false_of_not_eq_true (none ⟨i,small⟩)
      simpa [step,Clause.eval_cons,Literal.eval,off,ih (by omega)] using eval _ (bank_step_mem small b)
  exact Bool.false_ne_true (stop.symm.trans (force k (by rfl)))

private def select (i j v : Nat) : Bool :=
  if v%4 = 0 then decide (v/4 = i)
  else if v%4 = 1 then decide (v/4 = j)
  else if v%4 = 2 then decide (v/4 ≤ i)
  else decide (v/4 ≤ j)

private theorem select_pick (i j a : Nat) (b : Bool) :
    select i j (pick b a) = decide (a = if b then j else i) := by
  cases b <;> simp [pick,select, show (4*a+1)%4 = 1 by omega, show (4*a+1)/4 = a by omega]

private theorem select_flag (i j a : Nat) (b : Bool) :
    select i j (flag b a) = decide (a ≤ if b then j else i) := by
  cases b <;> simp [flag,select, show (4*a+2)%4 = 2 by omega, show (4*a+2)/4 = a by omega,
    show (4*a+3)%4 = 3 by omega, show (4*a+3)/4 = a by omega]

private theorem select_bank {k : Nat} (i j : Fin k) (a : Nat → Bool) (b : Bool) :
    (bank k b).eval (blend (scope k) (select i j) a) = true := by
  let n := if b then j.val else i.val
  have nsmall : n < k := by unfold n; split <;> exact Fin.isLt _
  have switch {r : Nat} (small : r ≤ k) :
      blend (scope k) (select i j) a (flag b r) = decide (r ≤ n) := by
    simpa [blend,flag_mem small b,n] using select_flag i j r b
  have chose {r : Nat} (small : r < k) :
      blend (scope k) (select i j) a (pick b r) = decide (r = n) := by
    simpa [blend,pick_mem small b,n] using select_pick i j r b
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r in_
  rw [bank,List.mem_append] at in_
  rcases in_ with units | rows
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at units
    rcases units with rfl | rfl
    · simp [Clause.eval_cons,Literal.eval,switch (Nat.zero_le k)]
    · simp [Clause.eval_cons,Literal.eval,switch (Nat.le_refl k),show ¬ k ≤ n by omega]
  · obtain ⟨c,used,rfl⟩ := List.mem_map.mp rows
    have small := List.mem_range.mp used
    simp only [step,Clause.eval_cons,Literal.eval,switch (by omega : c ≤ k),
      switch (by omega : c+1 ≤ k),chose small]
    by_cases equal : c = n
    · simp [equal]
    · by_cases lt : c < n
      · simp [equal,show c+1 ≤ n by omega]
      · simp [equal,show ¬ c ≤ n by omega]

private theorem clause_mem {k : Nat} (sign : Cell k → Bool) (p : Cell k) :
    constraint sign p ∈ mixed sign :=
  List.mem_map.mpr ⟨index k p,by simp,by simp⟩

theorem scope_occurs {k : Nat} (sign : Cell k → Bool) : (scope k) ⊆ (family sign).distinctVars := by
  have bankRows (b : Bool) {r : Clause Nat} (bank_ : r ∈ bank k b) : r ∈ family sign := by
    cases b
    · exact List.mem_append_left _ (List.mem_append_left _ bank_)
    · exact List.mem_append_left _ (List.mem_append_right _ bank_)
  have mention {v : Nat} {t : Bool} {r : Clause Nat} (here : (v,t) ∈ r) (used : r ∈ family sign) :
      v ∈ (family sign).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,t,here⟩)
  have stepNames (b : Bool) {i : Nat} (small : i < k) :
      pick b i ∈ (family sign).distinctVars ∧ flag b i ∈ (family sign).distinctVars := by
    have used := bankRows b (bank_step_mem small b)
    exact ⟨mention (t := true) (by simp [step]) used, mention (t := false) (by simp [step]) used⟩
  have endName (b : Bool) : flag b k ∈ (family sign).distinctVars := by
    have row : [(flag b k,false)] ∈ bank k b := by simp [bank]
    exact mention (t := false) (by simp) (bankRows b row)
  intro v h
  obtain start | stop := List.mem_append.mp h
  · have small : v < 4*k := List.mem_range.mp start
    have i_small : v/4 < k := by omega
    have slot : v%4 = 0 ∨ v%4 = 1 ∨ v%4 = 2 ∨ v%4 = 3 := by omega
    rcases slot with a | a | a | a
    · have eq : pick false (v/4) = v := by simp [pick]; omega
      rw [← eq]
      exact (stepNames false i_small).1
    · have eq : pick true (v/4) = v := by simp [pick]; omega
      rw [← eq]
      exact (stepNames true i_small).1
    · have eq : flag false (v/4) = v := by simp [flag]; omega
      rw [← eq]
      exact (stepNames false i_small).2
    · have eq : flag true (v/4) = v := by simp [flag]; omega
      rw [← eq]
      exact (stepNames true i_small).2
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stop
    rcases stop with rfl | rfl
    · exact endName false
    · exact endName true

private theorem blend_pick {k : Nat} (i : Fin k) (b : Bool) (x a : Nat → Bool) :
    blend (scope k) x a (pick b i) = x (pick b i) := by simp [blend,pick_mem i.isLt]

private theorem blend_address {k : Nat} (p : Cell k) (x a : Nat → Bool) :
    blend (scope k) x a (address k p) = a (address k p) := by simp [blend,address_outside]

theorem completion_iff {k : Nat} (sign : Cell k → Bool) (a : Nat → Bool) :
    (∃ x, (family sign).eval (blend (scope k) x a) = true) ↔
      ∃ p : Cell k, a (address k p) ≠ sign p := by
  constructor
  · rintro ⟨x,model⟩
    let u := blend (scope k) x a
    have eval := (CNF.eval_eq_true_iff ..).mp model
    have left : (bank k false).eval u = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      eval r (List.mem_append_left _ (List.mem_append_left _ hr)))
    have right : (bank k true).eval u = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      eval r (List.mem_append_left _ (List.mem_append_right _ hr)))
    obtain ⟨i,hi⟩ := some_pick left
    obtain ⟨j,hj⟩ := some_pick right
    let p : Cell k := (i,j)
    have proof := eval (constraint sign p) (List.mem_append_right _ (clause_mem sign p))
    change (constraint sign p).eval u = true at proof
    have pickL : u (pick false p.1) = true := hi
    have pickR : u (pick true p.2) = true := hj
    have outer : u (address k p) = a (address k p) := blend_address p x a
    refine ⟨p,?_⟩
    intro same
    cases bit : sign p <;> simp [constraint,Clause.eval_cons,Literal.eval,pickL,pickR,outer,same,bit] at proof
  · rintro ⟨p,mismatch⟩
    let x := select p.1 p.2
    let u := blend (scope k) x a
    have left := (CNF.eval_eq_true_iff ..).mp (select_bank p.1 p.2 a false)
    have right := (CNF.eval_eq_true_iff ..).mp (select_bank p.1 p.2 a true)
    refine ⟨x,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r in_
    change r.eval u = true
    rcases List.mem_append.mp in_ with banks | rows
    · exact (List.mem_append.mp banks).elim (left r) (right r)
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp rows
      let q := (index k).symm c
      change (constraint sign q).eval u = true
      have pickL : u (pick false q.1) = decide (q.1.val = p.1.val) := by
        exact (blend_pick q.1 false x a).trans (select_pick p.1 p.2 q.1 false)
      have pickR : u (pick true q.2) = decide (q.2.val = p.2.val) := by
        exact (blend_pick q.2 true x a).trans (select_pick p.1 p.2 q.2 true)
      have outer : u (address k q) = a (address k q) := blend_address q x a
      by_cases l : q.1.val = p.1.val
      · by_cases r : q.2.val = p.2.val
        · have same : q = p := Prod.ext (Fin.ext l) (Fin.ext r)
          have opposite : a (address k q) ≠ sign q := by rwa [same]
          have lit : Literal.eval u (address k q,!sign q) = true := by
            cases sa : a (address k q) <;> cases sq : sign q <;>
              simp [Literal.eval,outer,sa,sq] at opposite ⊢
          simp [constraint,Clause.eval_cons,lit]
        · simp [constraint,Clause.eval_cons,Literal.eval,pickR,r]
      · simp [constraint,Clause.eval_cons,Literal.eval,pickL,l]

theorem failure_iff {k : Nat} (sign : Cell k → Bool) (a : Nat → Bool) :
    Fails (family sign) (scope k) a ↔ ∀ p : Cell k, a (address k p) = sign p := by
  constructor
  · intro bad p
    by_contra diff
    obtain ⟨x,yes⟩ := (completion_iff sign a).mpr ⟨p,diff⟩
    rw [bad x] at yes
    contradiction
  · intro fixed x
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨p,diff⟩ := (completion_iff sign a).mp ⟨x,yes⟩
    exact diff (fixed p)

theorem trace_iff {k : Nat} {sign : Cell k → Bool} {a : Nat → Bool}
    (bad : Fails (family sign) (scope k) a) (trace : List Nat) :
    (∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails (family sign) (scope k) b) ↔
      ∀ p : Cell k, address k p ∈ trace := by
  constructor
  · intro locks p
    by_contra missing
    let b (v : Nat) := if v = address k p then !a v else a v
    have agrees (v : Nat) (in_ : v ∈ trace) : b v = a v := by
      have ne : v ≠ address k p := fun eq => missing (eq ▸ in_)
      simp [b,ne]
    have old := (failure_iff sign a).mp bad p
    have new := (failure_iff sign b).mp (locks b agrees) p
    simp [b,old] at new
  · intro containsAll b agrees
    exact (failure_iff sign b).mpr (fun p => (agrees _ (containsAll p)).trans ((failure_iff sign a).mp bad p))

theorem trace_lower {k : Nat} {sign : Cell k → Bool} {a : Nat → Bool}
    (bad : Fails (family sign) (scope k) a) {trace : List Nat}
    (locks : ∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails (family sign) (scope k) b) :
    k*k ≤ trace.length := by
  classical
  let f (p : Cell k) : trace.toFinset := ⟨address k p,
    List.mem_toFinset.mpr ((trace_iff bad trace).mp locks p)⟩
  have inj : Function.Injective f := fun p q eq => address_injective k (congrArg Subtype.val eq)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at bound
  exact bound.trans (List.toFinset_card_le trace)

theorem trace_attains_bound {k : Nat} {sign : Cell k → Bool} {a : Nat → Bool}
    (bad : Fails (family sign) (scope k) a) :
    ∃ trace : List Nat, trace.length = k*k ∧
      trace ⊆ (family sign).distinctVars ∧ (∀ v ∈ trace, v ∉ scope k) ∧
      (∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails (family sign) (scope k) b) := by
  let trace := (List.finRange (k*k)).map (address k ∘ (index k).symm)
  have all (p : Cell k) : address k p ∈ trace :=
    List.mem_map.mpr ⟨index k p,by simp,by simp⟩
  refine ⟨trace,by simp [trace],?_,?_,(trace_iff bad trace).mpr all⟩
  · intro v in_
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp in_
    let p := (index k).symm j
    change address k p ∈ (family sign).distinctVars
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨constraint sign p,
      List.mem_append_right _ (clause_mem sign p),!sign p,by simp [constraint]⟩)
  · intro v in_
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp in_
    exact address_outside ((index k).symm j)

theorem masks_lower {k : Nat} (probes : List (Nat → Bool))
    (hits : ∀ sign : Cell k → Bool, ∃ a ∈ probes, Fails (family sign) (scope k) a) :
    2^(k*k) ≤ probes.length := by
  classical
  let masks := probes.map (fun a (p : Cell k) => a (address k p))
  have all : masks.toFinset = Finset.univ := Finset.eq_univ_of_forall fun sign => by
    obtain ⟨a,has,bad⟩ := hits sign
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,has,funext ((failure_iff sign a).mp bad)⟩)
  have bound := List.toFinset_card_le masks
  rw [all,Finset.card_univ] at bound
  simpa only [masks,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,List.length_map] using bound

theorem family_sat {k : Nat} (positive : 0 < k) (sign : Cell k → Bool) :
    ∃ a : Nat → Bool, (family sign).eval a = true := by
  let p : Cell k := (⟨0,positive⟩,⟨0,positive⟩)
  let a : Nat → Bool := fun _ => !sign p
  have diff : a (address k p) ≠ sign p := by cases h : sign p <;> simp [a,h]
  obtain ⟨x,yes⟩ := (completion_iff sign a).mpr ⟨p,diff⟩
  exact ⟨blend (scope k) x a,yes⟩

private theorem suffix_exact {k : Nat} (sign : Cell k → Bool) :
    (family sign).drop (2*k+4) = mixed sign := by
  have len : (bank k false ++ bank k true).length = 2*k+4 := by simp [bank]; omega
  rw [family,← len,List.drop_append_length]

theorem mask_source_rows {k : Nat} (sign : Cell k → Bool) :
    ((family sign).drop (2*k+4)).length = k*k := by rw [suffix_exact]; simp [mixed]

private def readRow (r : Clause Nat) : Option Nat :=
  match r[2]? with
  | some (v,false) => some v
  | _ => none

def readMask (k : Nat) (f : CNF Nat) : List Nat := (f.drop (2*k+4)).filterMap readRow

private theorem readRow_constraint {k : Nat} (sign : Cell k → Bool) (p : Cell k) :
    readRow (constraint sign p) = if sign p then some (address k p) else none := by
  cases h : sign p <;> simp [readRow,constraint,h]

theorem readMask_exact {k : Nat} (sign : Cell k → Bool) (p : Cell k) :
    (readMask k (family sign)).contains (address k p) = sign p := by
  rw [readMask,suffix_exact]
  by_cases yes : sign p = true
  · rw [yes]
    exact List.contains_iff_mem.mpr (List.mem_filterMap.mpr
      ⟨constraint sign p,clause_mem sign p,by simp [readRow_constraint,yes]⟩)
  · rw [Bool.eq_false_of_not_eq_true yes]
    apply Bool.eq_false_of_not_eq_true
    intro found
    obtain ⟨r,used,hit⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp found)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    let q := (index k).symm i
    change readRow (constraint sign q) = some (address k p) at hit
    rw [readRow_constraint] at hit
    split at hit
    next sq =>
      have equal := address_injective k (Option.some.inj hit)
      exact yes (equal ▸ sq)
    next => contradiction

theorem readMask_fails {k : Nat} (sign : Cell k → Bool) :
    Fails (family sign) (scope k) (readMask k (family sign)).contains :=
  (failure_iff sign _).mpr (readMask_exact sign)

end CanonicalResidual.PinSummary.ExteriorScope.MaskLower
