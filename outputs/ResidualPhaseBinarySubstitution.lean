import ResidualPhaseRelayReorder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.ProjectionWidth.BinarySubstitution

open Cslib.Logic.PL Turing.MultiTapeTM
open BinaryAffine (Lit)

abbrev Bridge := Lit × Lit
abbrev encCNF := encList BatchBinary.encRow

def present (f : CNF Nat) (b : Bridge) : Bool := f.contains [b.1,b.2] || f.contains [b.2,b.1]

def valid (f : CNF Nat) (b : Bridge) : Bool :=
  (b.1.1 != b.2.1) && present f b && f.all (fun r => !r.contains b.1 || r.contains b.2)

def kept (f : CNF Nat) (b : Bridge) : CNF Nat := f.filter (fun r => !r.contains b.1)
def dropped (f : CNF Nat) (b : Bridge) : CNF Nat := f.filter (fun r => r.contains b.1)

def replace (b : Bridge) (l : Lit) : Lit := if l == Unate.flip b.1 then b.2 else l

def output (f : CNF Nat) (b : Bridge) : CNF Nat := (kept f b).map (List.map (replace b))

def occurrences (f : CNF Nat) (b : Bridge) : Nat := (kept f b).flatten.count (Unate.flip b.1)
def price (l : Lit) : Nat := 2 * (BatchBinary.encLit l).length + 1

def withinBudget (f : CNF Nat) (b : Bridge) : Bool :=
  let count := occurrences f b
  decide (count * (2 * price b.2) ≤ (encCNF (dropped f b)).length + count * (2 * price (Unate.flip b.1)))

def admissible (f : CNF Nat) (b : Bridge) : Bool :=
  valid f b && withinBudget f b

def orientations (r : Clause Nat) : List Bridge :=
  let pair := (r.headD (0,false), r.tail.headD (0,false))
  if r.length == 2 then [pair,pair.swap] else []

def candidates (f : CNF Nat) : List Bridge := f.flatMap orientations
def pick (f : CNF Nat) : Option Bridge := (candidates f).find? (admissible f)
def advance (f : CNF Nat) : CNF Nat := (pick f).elim f (output f)
def sweep (f : CNF Nat) : CNF Nat := advance^[f.length] f
def refute (f : CNF Nat) : Option Bool :=
  match RelayReorder.refute f with
  | some b => some b
  | none => RelayReorder.refute (sweep f)

theorem present_iff {f : CNF Nat} {b : Bridge} : present f b = true ↔ [b.1,b.2] ∈ f ∨ [b.2,b.1] ∈ f := by
  simp [present]

theorem valid_iff {f : CNF Nat} {b : Bridge} : valid f b = true ↔
    (b.1.1 ≠ b.2.1 ∧ present f b = true) ∧ ∀ r ∈ f, b.1 ∈ r → b.2 ∈ r := by
  have tested (r : Clause Nat) : (!r.contains b.1 || r.contains b.2) = true ↔ b.1 ∈ r → b.2 ∈ r := by
    constructor
    · intro check has
      have seen := List.contains_iff_mem.mpr has
      apply List.contains_iff_mem.mp
      simpa only [seen,Bool.not_true,Bool.false_or] using check
    · intro rule
      by_cases has : b.1 ∈ r
      · have yes := List.contains_iff_mem.mpr (rule has)
        rw [yes,Bool.or_true]
      · have no : r.contains b.1 = false := Bool.eq_false_iff.mpr fun yes => has (List.contains_iff_mem.mp yes)
        rw [no,Bool.not_false,Bool.true_or]
  simp only [valid,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,tested]

private theorem kept_iff {f : CNF Nat} {b : Bridge} {r : Clause Nat} : r ∈ kept f b ↔ r ∈ f ∧ b.1 ∉ r := by
  simp [kept]

private theorem bridge_true {f : CNF Nat} {b : Bridge} (edge : present f b = true)
    {a : Nat → Bool} (model : f.eval a = true) : b.1.eval a = true ∨ b.2.eval a = true := by
  rcases present_iff.mp edge with left | right
  · simpa [Clause.eval_cons,Clause.eval_nil] using (CNF.eval_eq_true_iff ..).mp model _ left
  · simpa [Clause.eval_cons,Clause.eval_nil,or_comm] using (CNF.eval_eq_true_iff ..).mp model _ right

private theorem opposite_of_same {l k : Lit} (same : l.1 = k.1) (other : l ≠ k) : l = Unate.flip k := by
  obtain ⟨i,sign⟩ := k
  obtain ⟨j,value⟩ := l
  change j = i at same
  subst j
  cases sign <;> cases value <;> simp_all [Unate.flip]

private def lift (b : Bridge) (a : Nat → Bool) : Nat → Bool :=
  Function.update a b.1.1 (b.1.2 ^^ b.2.eval a)

private theorem lift_off (b : Bridge) (a : Nat → Bool) {n : Nat} (other : n ≠ b.1.1) :
    lift b a n = a n := Function.update_of_ne other _ _

private theorem lift_pivot (b : Bridge) (a : Nat → Bool) : b.1.eval (lift b a) = !b.2.eval a := by
  change (Function.update a b.1.1 (b.1.2 ^^ b.2.eval a) b.1.1 == b.1.2) = !b.2.eval a
  rw [Function.update_self]
  cases b.1.2 <;> cases b.2.eval a <;> rfl

private theorem replace_eval (b : Bridge) (a : Nat → Bool) {l : Lit} (other : l ≠ b.1) :
    (replace b l).eval a = l.eval (lift b a) := by
  by_cases same : l.1 = b.1.1
  · rw [opposite_of_same same other]
    simp [replace,Unate.eval_flip,lift_pivot]
  · have differs : l ≠ Unate.flip b.1 := by
      intro eq
      have names : l.1 = (Unate.flip b.1).1 := congrArg Prod.fst eq
      exact same names
    simp [replace,differs,Literal.eval,lift_off b a same]

private theorem output_eval (f : CNF Nat) (b : Bridge) (a : Nat → Bool) :
    (output f b).eval a = true ↔ (kept f b).eval (lift b a) = true := by
  rw [output,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  apply forall_congr' fun r => forall_congr' fun hr => ?_
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,seen,holds⟩
    obtain ⟨old,inRow,rfl⟩ := List.mem_map.mp seen
    have value : (replace b old).eval a = true := beq_iff_eq.mpr holds
    rw [replace_eval b a (fun eq => (kept_iff.mp hr).2 (eq ▸ inRow))] at value
    exact ⟨old,inRow,beq_iff_eq.mp value⟩
  · rintro ⟨l,seen,holds⟩
    have value := replace_eval b a (l := l) (fun eq => (kept_iff.mp hr).2 (eq ▸ seen))
    exact ⟨replace b l,List.mem_map_of_mem seen,beq_iff_eq.mp (value.trans (beq_iff_eq.mpr holds))⟩

theorem output_exact {f : CNF Nat} {b : Bridge} (healthy : valid f b = true) (a : Nat → Bool) :
    (output f b).eval a = true ↔ ∃ value : Bool, f.eval (Function.update a b.1.1 value) = true := by
  obtain ⟨⟨apart,edge⟩,rows⟩ := valid_iff.mp healthy
  rw [output_eval]
  constructor
  · intro keptModel
    refine ⟨b.1.2 ^^ b.2.eval a,?_⟩
    change f.eval (lift b a) = true
    refine (CNF.eval_eq_true_iff ..).mpr fun r hr => ?_
    by_cases has : b.1 ∈ r
    · apply (Clause.eval_eq_true_iff ..).mpr
      cases value : b.2.eval a with
      | false =>
        have holds : b.1.eval (lift b a) = true := by rw [lift_pivot,value]; rfl
        exact ⟨b.1,has,beq_iff_eq.mp holds⟩
      | true =>
        have keepsValue : b.2.eval (lift b a) = true := by
          simpa only [Literal.eval,lift_off b a apart.symm] using value
        exact ⟨b.2,rows r hr has,beq_iff_eq.mp keepsValue⟩
    · exact (CNF.eval_eq_true_iff ..).mp keptModel r (kept_iff.mpr ⟨hr,has⟩)
  · rintro ⟨value,model⟩
    have keepSame : b.2.eval (Function.update a b.1.1 value) = b.2.eval a := by
      simp only [Literal.eval,Function.update_of_ne apart.symm]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨inside,absent⟩ := kept_iff.mp hr
    obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r inside)
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,?_⟩
    by_cases atPivot : l.1 = b.1.1
    · have same := opposite_of_same atPivot (fun eq => absent (eq ▸ seen))
      have on : (Unate.flip b.1).eval (Function.update a b.1.1 value) = true := by
        rw [← same]
        exact beq_iff_eq.mpr holds
      have keepOn : b.2.eval a = true := by
        rcases bridge_true edge model with eliminated | saved
        · simp [Unate.eval_flip,eliminated] at on
        · exact keepSame ▸ saved
      apply beq_iff_eq.mp
      change l.eval (lift b a) = true
      rw [same,Unate.eval_flip,lift_pivot,keepOn]
      rfl
    · simpa only [lift_off b a atPivot,Function.update_of_ne atPivot] using holds

theorem output_sat {f : CNF Nat} {b : Bridge} (healthy : valid f b = true) :
    (output f b).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨value,holds⟩ := (output_exact healthy a).mp yes
    exact ⟨_,holds⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(output_exact healthy a).mpr ⟨a b.1.1,by simpa only [Function.update_eq_self] using yes⟩⟩

theorem output_width {f : CNF Nat} {b : Bridge} (n : Nat) (wide : ∀ r ∈ f, r.length ≤ n) :
    ∀ r ∈ output f b, r.length ≤ n := by
  intro r hr
  obtain ⟨old,inside,rfl⟩ := List.mem_map.mp hr
  simpa only [List.length_map] using wide old (kept_iff.mp inside).1

theorem output_eliminates {f : CNF Nat} {b : Bridge} (healthy : valid f b = true) : b.1.1 ∉ (output f b).vars := by
  intro used
  obtain ⟨r,hr,t,seen⟩ := CNF.mem_vars.mp used
  obtain ⟨old,inside,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp seen
  by_cases hit : l = Unate.flip b.1
  · have name : b.2.1 = b.1.1 := by simpa [replace,hit] using congrArg Prod.fst eq
    exact (valid_iff.mp healthy).1.1 name.symm
  · have name : l.1 = b.1.1 := by simpa [replace,hit] using congrArg Prod.fst eq
    exact hit (opposite_of_same name (fun same => (kept_iff.mp inside).2 (same ▸ hl)))

theorem output_decreases {f : CNF Nat} {b : Bridge} (healthy : valid f b = true) :
    (output f b).length < f.length := by
  have missing : ∃ r ∈ f, r ∉ kept f b := by
    rcases present_iff.mp (valid_iff.mp healthy).1.2 with h | h
    · exact ⟨_,h,by simp [kept_iff]⟩
    · exact ⟨_,h,by simp [kept_iff]⟩
  rw [output,List.length_map]
  have sub : (kept f b).Sublist f := List.filter_sublist
  by_contra! notShorter
  have same := sub.eq_of_length (Nat.le_antisymm sub.length_le notShorter)
  obtain ⟨r,hr,absent⟩ := missing
  exact absent (same.symm ▸ hr)

private theorem row_cons_bits (l : Lit) (r : Clause Nat) :
    (BatchBinary.encRow (l :: r)).length = price l + (BatchBinary.encRow r).length := by
  simp only [BatchBinary.encRow,encList_cons,List.length_append,length_frame,price]

private theorem row_balance (b : Bridge) (r : Clause Nat) :
    (BatchBinary.encRow (r.map (replace b))).length + r.count (Unate.flip b.1) * price (Unate.flip b.1) =
    (BatchBinary.encRow r).length + r.count (Unate.flip b.1) * price b.2 := by
  induction r with
  | nil => simp
  | cons l r ih =>
    change (BatchBinary.encRow (replace b l :: r.map (replace b))).length + _ = _
    rw [row_cons_bits,row_cons_bits]
    by_cases same : l = Unate.flip b.1
    · subst l
      simp only [replace,beq_self_eq_true,ite_true,List.count_cons_self,Nat.add_mul,Nat.one_mul]
      omega
    · simp only [replace,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,ite_false,
        List.count_cons_of_ne same]
      omega

private theorem formula_balance (b : Bridge) (g : CNF Nat) :
    (encCNF (g.map (List.map (replace b)))).length + g.flatten.count (Unate.flip b.1) * (2 * price (Unate.flip b.1)) =
    (encCNF g).length + g.flatten.count (Unate.flip b.1) * (2 * price b.2) := by
  induction g with
  | nil => simp
  | cons r g ih =>
    simp only [encCNF,List.map_cons,encList_cons,List.length_append,length_frame,List.flatten_cons,
      List.count_append,Nat.add_mul] at ih ⊢
    have thisRow := row_balance b r
    rw [Nat.mul_left_comm (List.count (Unate.flip b.1) r),
      Nat.mul_left_comm (List.count (Unate.flip b.1) r)]
    omega

private theorem partition_bits (f : CNF Nat) (b : Bridge) :
    (encCNF f).length = (encCNF (kept f b)).length + (encCNF (dropped f b)).length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    cases h : r.contains b.1 <;>
      simp only [kept,dropped,List.filter_cons,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ↓reduceIte,encCNF,encList_cons,List.length_append,length_frame] at ih ⊢ <;> omega

theorem withinBudget_iff (f : CNF Nat) (b : Bridge) : withinBudget f b = true ↔
    (encCNF (output f b)).length ≤ (encCNF f).length := by
  simp only [withinBudget,decide_eq_true_eq]
  have equation := formula_balance b (kept f b)
  change (encCNF (output f b)).length + occurrences f b * (2 * price (Unate.flip b.1)) =
    (encCNF (kept f b)).length + occurrences f b * (2 * price b.2) at equation
  rw [partition_bits f b]
  omega

theorem admissible_spec {f : CNF Nat} {b : Bridge} : admissible f b = true ↔
    valid f b = true ∧ (encCNF (output f b)).length ≤ (encCNF f).length := by
  simp only [admissible,Bool.and_eq_true,withinBudget_iff]

theorem price_flip (l : Lit) : price (Unate.flip l) = price l := by
  rcases l with ⟨name,sign⟩
  simp [price,Unate.flip,BatchBinary.encLit]

theorem admissible_if_price_le {f : CNF Nat} {b : Bridge} (healthy : valid f b = true)
    (small : price b.2 ≤ price b.1) : admissible f b = true := by
  have costs := Nat.mul_le_mul_left (occurrences f b) (Nat.mul_le_mul_left 2 small)
  rw [admissible,healthy,Bool.true_and,withinBudget,decide_eq_true_eq,price_flip]
  exact costs.trans (Nat.le_add_left ..)

theorem admits_one_orientation {f : CNF Nat} {b : Bridge} (forward : valid f b = true)
    (reverse : valid f b.swap = true) : admissible f b = true ∨ admissible f b.swap = true := by
  rcases Nat.le_total (price b.2) (price b.1) with small | small
  · exact Or.inl (admissible_if_price_le forward small)
  · exact Or.inr (admissible_if_price_le reverse small)

theorem member_candidates {f : CNF Nat} {b : Bridge} (edge : present f b = true) : b ∈ candidates f := by
  rcases present_iff.mp edge with h | h
  · exact List.mem_flatMap.mpr ⟨_,h,by simp [orientations]⟩
  · exact List.mem_flatMap.mpr ⟨_,h,by simp [orientations]⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔ ∀ b, admissible f b = false := by
  rw [pick,List.find?_eq_none]
  constructor
  · intro stop b
    apply Bool.eq_false_iff.mpr
    intro pass
    have listed := member_candidates (valid_iff.mp (admissible_spec.mp pass).1).1.2
    exact stop b listed pass
  · exact fun stop b _ => Bool.eq_false_iff.mp (stop b)

theorem picked {f : CNF Nat} {b : Bridge} (h : pick f = some b) : admissible f b = true :=
  List.find?_some (p := admissible f) h

theorem advance_sat (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  cases h : pick f with
  | none => simp [advance,h]
  | some b => simpa only [advance,h,Option.elim_some] using output_sat (admissible_spec.mp (picked h)).1

theorem advance_bits (f : CNF Nat) : (encCNF (advance f)).length ≤ (encCNF f).length := by
  cases h : pick f with
  | none => simp [advance,h]
  | some b => simpa only [advance,h,Option.elim_some] using (admissible_spec.mp (picked h)).2

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  have loop (n : Nat) : (advance^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]
  exact loop _

theorem sweep_width {f : CNF Nat} (n : Nat) (wide : ∀ r ∈ f, r.length ≤ n) :
    ∀ r ∈ sweep f, r.length ≤ n := by
  have loop (k : Nat) : ∀ r ∈ advance^[k] f, r.length ≤ n := by
    induction k with
    | zero => exact wide
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases h : pick (advance^[k] f) with
      | none => simpa only [advance,h,Option.elim_none] using ih
      | some b => simpa only [advance,h,Option.elim_some] using output_width (b := b) n ih
  exact loop _

theorem sweep_terminal (f : CNF Nat) : ∀ b, admissible (sweep f) b = false := by
  have loop (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) : pick (advance^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,pick,candidates]
    | succ n ih =>
      cases h : pick g with
      | none =>
        have steady : advance g = g := by simp [advance,h]
        rwa [Function.iterate_fixed steady]
      | some b =>
        have less := output_decreases (admissible_spec.mp (picked h)).1
        have shorter : (advance g).length < g.length := by simpa [advance,h] using less
        rw [Function.iterate_succ_apply]
        exact ih (advance g) (by omega)
  exact (pick_none_iff _).mp (loop _ _ le_rfl)

theorem refute_includes {f : CNF Nat} {b : Bool} (answer : RelayReorder.refute f = some b) :
    refute f = some b := by simp [refute,answer]

theorem refute_exact {f : CNF Nat} {b : Bool} (answer : refute f = some b) :
    b = true ↔ ¬ f.Satisfiable := by
  cases h : RelayReorder.refute f with
  | none =>
    have final : RelayReorder.refute (sweep f) = some b := by simpa [refute,h] using answer
    exact (RelayReorder.refute_exact final).trans (not_congr (sweep_sat f))
  | some a =>
    have same : a = b := Option.some.inj (by simpa only [refute,h] using answer)
    subst a
    exact RelayReorder.refute_exact h

end CanonicalResidual.ProjectionWidth.BinarySubstitution

#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.output_exact
#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.withinBudget_iff
#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.admits_one_orientation
#print axioms CanonicalResidual.ProjectionWidth.BinarySubstitution.sweep_terminal
