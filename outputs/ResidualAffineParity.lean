import ResidualAffineCertificate

/-! Summed parity certificates conserve an odd charge under edge assignments. -/
namespace CanonicalResidual.AffineCertificate

open Cslib.Logic.PL Cslib.Complexity DistinctSupports Finset

def allNames (f : XORSAT.System) : List Nat := f.flatMap AffineEquation.vars

def charge (f : XORSAT.System) : Bool := (f.map AffineEquation.rhs).sum

theorem aggregate_holds {f : XORSAT.System} {a : Nat → Bool} (model : f.Holds a) :
    ((allNames f).map a).sum = charge f := by
  induction f with
  | nil => rfl
  | cons e rest ih =>
    have head : (e.vars.map a).sum = e.rhs := model e List.mem_cons_self
    have tail := ih (fun q hq => model q (List.mem_cons_of_mem _ hq))
    simp only [allNames,List.flatMap_cons,List.map_append,List.sum_append,charge,List.map_cons,List.sum_cons]
    rw [head]
    exact congrArg (e.rhs + ·) tail

theorem coefficient_all (f : XORSAT.System) (v : Nat) :
    XORSAT.coefficient (allNames f) v = (f.map fun e => XORSAT.coefficient e.vars v).sum := by
  induction f with
  | nil => rfl
  | cons e rest ih =>
    simp only [allNames,XORSAT.coefficient,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons]
    exact congrArg (XORSAT.coefficient e.vars v + ·) ih

def balanced (f : XORSAT.System) : Prop :=
  ∀ v, XORSAT.coefficient (allNames f) v = false

theorem balanced_of_pairs {f : XORSAT.System} {es : List Nat}
    (same : (allNames f).Perm (es.flatMap fun v => [v,v])) : balanced f := by
  intro w
  unfold XORSAT.coefficient
  rw [(same.map fun v => decide (v = w)).sum_eq]
  clear same
  induction es with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    rw [ih]
    cases h : decide (v = w) <;> rfl

private theorem dot_zero (a : List Bool) : ∀ p : List Bool,
    (∀ b ∈ p, b = false) → XORSAT.Dense.dot p a = false := by
  induction a with
  | nil => intro p _; cases p <;> rfl
  | cons b rest ih =>
    intro p known
    cases p with
    | nil => rfl
    | cons c tail =>
      have cf := known c List.mem_cons_self
      have ht := ih tail (fun d hd => known d (List.mem_cons_of_mem _ hd))
      simp [XORSAT.Dense.dot,cf,ht,← Bool.zero_eq_false]

theorem odd_balanced_unsat {f : XORSAT.System} (closed : balanced f) (odd : charge f = true) :
    ¬ XORSAT.Satisfiable f := by
  rintro ⟨a,model⟩
  let e : AffineEquation Nat := ⟨allNames f,charge f⟩
  let singleton : XORSAT.System := [e]
  have dot := XORSAT.dot_compile_row singleton e List.mem_cons_self a
  have zero := dot_zero ((XORSAT.labels singleton).map a)
    ((XORSAT.labels singleton).map (XORSAT.coefficient e.vars)) (by
      intro b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact closed v)
  rw [zero] at dot
  have sum := aggregate_holds model
  change false = ((allNames f).map a).sum at dot
  simp [sum,odd] at dot

def fixEquation (v : Nat) (b : Bool) (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.filter (· ≠ v),e.rhs + XORSAT.coefficient e.vars v * b⟩

private theorem fixed_sum (v : Nat) (b : Bool) (a : Nat → Bool) (xs : List Nat) :
    (xs.map (Function.update a v b)).sum =
      ((xs.filter (· ≠ v)).map a).sum + XORSAT.coefficient xs v * b := by
  induction xs with
  | nil => cases b <;> rfl
  | cons w rest ih =>
    by_cases same : w = v
    · subst w
      simp [XORSAT.coefficient,ih,← Bool.one_eq_true,add_mul]
      ac_rfl
    · simp [XORSAT.coefficient,same,Function.update_of_ne,ih,← Bool.zero_eq_false,add_assoc]

theorem fix_holds (v : Nat) (b : Bool) (e : AffineEquation Nat) (a : Nat → Bool) :
    (fixEquation v b e).Holds a ↔ e.Holds (Function.update a v b) := by
  simp only [AffineEquation.Holds,fixEquation,fixed_sum]
  generalize ((e.vars.filter (· ≠ v)).map a).sum = x
  generalize XORSAT.coefficient e.vars v * b = k
  cases x <;> cases k <;> cases e.rhs <;> decide

theorem fix_charge (v : Nat) (b : Bool) (f : XORSAT.System) :
    charge (f.map (fixEquation v b)) = charge f + XORSAT.coefficient (allNames f) v * b := by
  rw [coefficient_all]
  induction f with
  | nil => cases b <;> rfl
  | cons e rest ih =>
    simp only [charge,List.map_cons,List.sum_cons,fixEquation] at ih ⊢
    rw [ih,add_mul]
    ac_rfl

theorem fix_names (v : Nat) (b : Bool) (f : XORSAT.System) :
    allNames (f.map (fixEquation v b)) = (allNames f).filter (· ≠ v) := by
  induction f with
  | nil => rfl
  | cons e rest ih =>
    simp only [allNames,List.map_cons,List.flatMap_cons,List.filter_append,fixEquation] at ih ⊢
    rw [ih]

private theorem coefficient_filter (xs : List Nat) (v w : Nat) :
    XORSAT.coefficient (xs.filter (· ≠ v)) w =
      if w = v then false else XORSAT.coefficient xs w := by
  induction xs with
  | nil => by_cases h : w = v <;> simp [XORSAT.coefficient,h,Bool.zero_eq_false]
  | cons t rest ih =>
    by_cases tv : t = v
    · subst t
      by_cases eq : w = v
      · simpa [eq] using ih
      · simp [XORSAT.coefficient,eq,Ne.symm eq,← Bool.zero_eq_false] at ih ⊢
        exact ih
    · by_cases eq : w = v
      · subst w
        simp [XORSAT.coefficient,tv,Bool.zero_eq_false] at ih ⊢
        exact ih
      · simp [XORSAT.coefficient,tv,eq] at ih ⊢
        exact ih

theorem fix_balanced {f : XORSAT.System} (closed : balanced f) (v : Nat) (b : Bool) :
    balanced (f.map (fixEquation v b)) := by
  intro w
  rw [fix_names,coefficient_filter,closed w]
  split <;> rfl

theorem fix_balanced_charge {f : XORSAT.System} (closed : balanced f) (v : Nat) (b : Bool) :
    charge (f.map (fixEquation v b)) = charge f := by
  rw [fix_charge,closed v]
  simp [← Bool.zero_eq_false]

theorem fix_cut_charge {f : XORSAT.System} {v : Nat}
    (crosses : XORSAT.coefficient (allNames f) v = true) :
    charge (f.map (fixEquation v true)) = !(charge (f.map (fixEquation v false))) := by
  rw [fix_charge,fix_charge,crosses]
  cases charge f <;> rfl

private theorem covers_sub {f : CNF Nat} {target : Clause Nat} (h : covers f target = true) :
    ∃ q ∈ f, q ⊆ target := by
  obtain ⟨q,hq,checked⟩ := List.any_eq_true.mp h
  exact ⟨q,hq,fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp checked l hl)⟩

theorem visible_empty {f : CNF Nat} (shape : DistinctSupports.DistinctThree f) : extract f = [] := by
  have miss (g : Gate) : (rows g).all (covers f) = false := by
    obtain ⟨x,y,z,b⟩ := g
    let p : Clause Nat := [(x,true),(y,true),(z,b)]
    let q : Clause Nat := [(x,true),(y,false),(z,!b)]
    cases h : (rows (x,y,z,b)).all (covers f)
    · rfl
    exfalso
    obtain ⟨a,ha,laid⟩ := covers_sub (List.all_eq_true.mp h p (by simp [p,rows]))
    obtain ⟨d,hd,found⟩ := covers_sub (List.all_eq_true.mp h q (by simp [q,rows]))
    let s : Finset Nat := {x,y,z}
    have bound : s.card ≤ 3 :=
      (card_insert_le x {y,z}).trans (Nat.add_le_add_right (card_pair y z) 1)
    have aIn : support a ⊆ s := by simpa only [s,p,support_triple] using support_mono laid
    have dIn : support d ⊆ s := by simpa only [s,q,support_triple] using support_mono found
    have aeq := eq_of_subset_of_card_le aIn (by rw [(shape.1 a ha).2]; exact bound)
    have deq := eq_of_subset_of_card_le dIn (by rw [(shape.1 d hd).2]; exact bound)
    have same := shape.2 a ha d hd (aeq.trans deq.symm)
    have enough : 3 ≤ s.card := (shape.1 a ha).2 ▸ card_le_card aIn
    have yx : y ≠ x := by
      intro same
      have small : s.card ≤ 2 := by simpa [s,same] using card_pair x z
      omega
    have yz : y ≠ z := by
      intro same
      have small : s.card ≤ 2 := by simpa [s,same] using card_pair x z
      omega
    have live : y ∈ support a := by rw [aeq]; simp [s]
    obtain ⟨⟨v,bit⟩,inA,vy⟩ := support_mem.mp live
    change v = y at vy
    subst v
    have one : bit = true := by simpa [p,yx,yz] using laid inA
    have inQ := found (same ▸ inA)
    simp only [q,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at inQ
    have zero : bit = false := by
      rcases inQ with ⟨eq,_⟩ | ⟨_,bitEq⟩ | ⟨eq,_⟩
      · exact (yx eq).elim
      · exact bitEq
      · exact (yz eq).elim
    simp [one] at zero
  have empty : f.filter (eligible f) = [] :=
    List.filter_eq_nil_iff.mpr (fun r _ => by simp [eligible,miss])
  simp [extract,empty]

end CanonicalResidual.AffineCertificate

#print axioms CanonicalResidual.AffineCertificate.odd_balanced_unsat
#print axioms CanonicalResidual.AffineCertificate.fix_holds
#print axioms CanonicalResidual.AffineCertificate.fix_balanced_charge
#print axioms CanonicalResidual.AffineCertificate.fix_cut_charge
#print axioms CanonicalResidual.AffineCertificate.visible_empty
