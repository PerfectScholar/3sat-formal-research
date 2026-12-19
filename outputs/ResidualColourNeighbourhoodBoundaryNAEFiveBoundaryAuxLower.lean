import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedAux

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL

set_option maxRecDepth 21000
set_option maxHeartbeats 7500000

abbrev Ports (n : Nat) := Fin n → Bool
abbrev OneName (n : Nat) := Option (Fin n)

def nonconstant {n : Nat} (p : Ports n) : Prop := ∃ i j, p i ≠ p j

def one {n : Nat} (p : Ports n) (bit : Bool) : OneName n → Bool :=
  fun x => x.elim bit p

def RepresentsOne {n : Nat} (bad : Ports n)
    (eqs : AffineSystem (OneName n)) (raw : CNF (OneName n)) : Prop :=
  ∀ p : Ports n, (∃ bit : Bool, eqs.Holds (one p bit) ∧ raw.evalNAE (one p bit) = true) ↔
    nonconstant (p + bad)

section Affine

variable {n : Nat}

def parity {V : Type} (xs : List V) (a : V → Bool) : Bool := (xs.map a).sum

theorem parity_add {V : Type} (xs : List V) (a b : V → Bool) :
    parity xs (a+b) = parity xs a + parity xs b := by
  change (xs.map (fun x => a x + b x)).sum = (xs.map a).sum + (xs.map b).sum
  exact List.sum_map_add

def boundaryParity (xs : List (OneName n)) (p : Ports n) : Bool := parity xs (one p false)

def auxiliaryParity (xs : List (OneName n)) : Bool := parity xs (one 0 true)

theorem one_add (p q : Ports n) (b c : Bool) : one (p+q) (b+c) = one p b + one q c := by
  funext x
  cases x <;> rfl

theorem boundaryParity_add (xs : List (OneName n)) (p q : Ports n) :
    boundaryParity xs (p+q) = boundaryParity xs p + boundaryParity xs q := by
  have same : one (p+q) false = one p false + one q false := one_add p q false false
  rw [boundaryParity,same,parity_add]
  rfl

theorem parity_one (xs : List (OneName n)) (p : Ports n) (bit : Bool) :
    parity xs (one p bit) = boundaryParity xs p + auxiliaryParity xs * bit := by
  cases bit
  · change boundaryParity xs p = boundaryParity xs p + auxiliaryParity xs * 0
    simp
  · have eq : one p true = one p false + one 0 true := by
      funext x
      cases x <;> simp [one,Pi.add_apply,Bool.add_eq_xor]
    rw [eq,parity_add]
    change boundaryParity xs p + auxiliaryParity xs = boundaryParity xs p + auxiliaryParity xs * 1
    simp

def forcedBit (e : AffineEquation (OneName n)) (p : Ports n) : Bool :=
  e.rhs + boundaryParity e.vars p

theorem forces_bit {e : AffineEquation (OneName n)} (active : auxiliaryParity e.vars = true)
    (p : Ports n) (bit : Bool) : e.Holds (one p bit) ↔ bit = forcedBit e p := by
  change parity e.vars (one p bit) = e.rhs ↔ _
  rw [parity_one,active,forcedBit]
  cases hx : boundaryParity e.vars p <;> cases hy : e.rhs <;> cases bit <;> decide +kernel

theorem independent_aux {e : AffineEquation (OneName n)}
    (inactive : auxiliaryParity e.vars = false) (p : Ports n) (bit : Bool) :
    e.Holds (one p bit) ↔ boundaryParity e.vars p = e.rhs := by
  change parity e.vars (one p bit) = e.rhs ↔ _
  rw [parity_one,inactive]
  change boundaryParity e.vars p + 0 * bit = e.rhs ↔ _
  simp

/-- The linear part of the assignment obtained by substituting for the private bit. -/
def liftDelta (e : AffineEquation (OneName n)) (p : Ports n) : OneName n → Bool :=
  one p (boundaryParity e.vars p)

theorem liftDelta_add (e : AffineEquation (OneName n)) (p q : Ports n) :
    liftDelta e (p+q) = liftDelta e p + liftDelta e q := by
  simp only [liftDelta,boundaryParity_add,one_add]

theorem forced_translate (e : AffineEquation (OneName n)) (p q : Ports n) :
    one (p+q) (forcedBit e (p+q)) = one p (forcedBit e p) + liftDelta e q := by
  simp only [forcedBit,boundaryParity_add,add_assoc,← one_add,liftDelta]

end Affine

section Row

variable {V : Type}

def rowMix (a : V → Bool) (r : Clause V) : Prop :=
  r.eval a = true ∧ r.eval (fun x => !a x) = true

theorem models_iff (a : V → Bool) (f : CNF V) :
    f.evalNAE a = true ↔ ∀ r ∈ f, rowMix a r := by
  simp only [CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff,rowMix]
  exact ⟨fun ⟨p,q⟩ r hr => ⟨p r hr,q r hr⟩,fun h => ⟨fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩⟩

theorem row_congr {a b : V → Bool} {r : Clause V} (agree : ∀ l ∈ r, a l.1 = b l.1) :
    rowMix a r ↔ rowMix b r := by
  have neg : r.eval (fun x => !a x) = r.eval (fun x => !b x) :=
    Clause.eval_congr (fun l hl => congrArg Bool.not (agree l hl))
  rw [rowMix,rowMix,Clause.eval_congr agree,neg]

theorem rowMix_neg (a : V → Bool) (r : Clause V) : rowMix (fun x => !a x) r ↔ rowMix a r := by
  simp [rowMix,and_comm]

/-- At width three, two differences record all values modulo a common flip. -/
def observeRow (r : Clause V) (a : V → Bool) : Bool × Bool :=
  match r with
  | l :: m :: k :: _ => (a l.1 + a m.1,a l.1 + a k.1)
  | l :: m :: [] => (a l.1 + a m.1,false)
  | _ => (false,false)

theorem observe_add (r : Clause V) (a b : V → Bool) :
    observeRow r (a+b) = observeRow r a + observeRow r b := by
  obtain _ | ⟨l,_ | ⟨m,_ | ⟨k,tail⟩⟩⟩ := r <;>
    simp [observeRow,Pi.add_apply,add_comm,add_left_comm] <;> rfl

theorem bit_sum_zero {a b : Bool} : a + b = false ↔ a = b := by
  cases a <;> cases b <;> decide +kernel

theorem observe_constant {r : Clause V} (small : r.length ≤ 3) {d : V → Bool}
    (zero : observeRow r d = 0) : ∃ bit, ∀ l ∈ r, d l.1 = bit := by
  obtain _ | ⟨l,_ | ⟨m,_ | ⟨k,tail⟩⟩⟩ := r
  · exact ⟨false,by simp⟩
  · exact ⟨d l.1,by simp⟩
  · have lm : d l.1 = d m.1 := bit_sum_zero.mp (congrArg Prod.fst zero)
    exact ⟨d l.1,by simp [lm]⟩
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
    subst tail
    have lm : d l.1 = d m.1 := bit_sum_zero.mp (congrArg Prod.fst zero)
    have lk : d l.1 = d k.1 := bit_sum_zero.mp (congrArg Prod.snd zero)
    refine ⟨d l.1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with eq | hx
    · rw [eq]
    · rcases List.mem_cons.mp hx with eq | hx
      · rw [eq,← lm]
      · rw [List.mem_singleton.mp hx,← lk]

theorem add_bit_true (bit : Bool) : bit + true = !bit := by cases bit <;> decide +kernel

theorem row_translate {r : Clause V} (small : r.length ≤ 3) (a : V → Bool) {d : V → Bool}
    (zero : observeRow r d = 0) : rowMix (a+d) r ↔ rowMix a r := by
  obtain ⟨bit,same⟩ := observe_constant small zero
  cases bit
  · exact row_congr (fun l used => by
      change a l.1 + d l.1 = a l.1
      rw [same l used]
      exact add_zero _)
  · exact (row_congr (b := fun x => !a x) (fun l used => by
      change a l.1 + d l.1 = !a l.1
      rw [same l used,add_bit_true])).trans (rowMix_neg ..)

end Row

section Boundary

variable {n : Nat}

def unit (i : Fin n) : Ports n := fun j => decide (j = i)

theorem spare {names : List (Fin n)} (small : names.length < n) : ∃ i, i ∉ names := by
  by_contra! all
  have incl : (Finset.univ : Finset (Fin n)) ⊆ names.toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (all i)
  have cap := (Finset.card_le_card incl).trans (List.toFinset_card_le names)
  simp at cap
  omega

theorem unit_nonconstant (large : 5 ≤ n) (i : Fin n) : nonconstant (unit i) := by
  obtain ⟨j,unused⟩ := spare (names := [i]) (by simp; omega)
  have different : j ≠ i := by simpa using unused
  exact ⟨i,j,by simp [unit,different]⟩

theorem double_nonconstant (large : 5 ≤ n) {i j : Fin n} (different : i ≠ j) :
    nonconstant (unit i + unit j) := by
  obtain ⟨k,unused⟩ := spare (names := [i,j]) (by simp; omega)
  have offI : k ≠ i := fun eq => unused (eq ▸ List.mem_cons_self)
  have offJ : k ≠ j := fun eq => unused (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨i,k,by simp [Pi.add_apply,unit,different,offI,offJ,Bool.add_eq_xor]⟩

/-- Five columns cannot give distinct pairs of bits. Toggling a repeated pair cancels. -/
theorem two_bit_kernel (large : 5 ≤ n) (obs : Ports n → Bool × Bool)
    (additive : ∀ p q, obs (p+q) = obs p + obs q) :
    ∃ d : Ports n, nonconstant d ∧ obs d = 0 := by
  have duplicate : ¬ Function.Injective (fun i : Fin n => obs (unit i)) := by
    intro unique
    have size := Fintype.card_le_of_injective (fun i : Fin n => obs (unit i)) unique
    simp at size
    omega
  obtain ⟨i,j,eq,different⟩ := Function.not_injective_iff.mp duplicate
  refine ⟨unit i + unit j,double_nonconstant large different,?_⟩
  rw [additive,eq]
  obtain ⟨a,b⟩ := obs (unit j)
  cases a <;> cases b <;> decide +kernel

def support (r : Clause (OneName n)) : List (Fin n) := r.filterMap Prod.fst

theorem support_restrict {r : Clause (OneName n)} {i : Fin n} (off : i ∉ support r)
    (p : Ports n) (bit : Bool) : rowMix (one (p + unit i) bit) r ↔ rowMix (one p bit) r := by
  apply row_congr
  rintro ⟨name,sign⟩ used
  cases name with
  | none => rfl
  | some j =>
    have ne : j ≠ i := fun eq => off (List.mem_filterMap.mpr ⟨(some j,sign),used,congrArg some eq⟩)
    change p j + decide (j = i) = p j
    simp [ne,Bool.add_eq_xor]

theorem support_lt {r : Clause (OneName n)} (used : none ∈ r.map Prod.fst) :
    (support r).length < r.length := by
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp used
  exact List.length_filterMap_lt_length_iff_exists.mpr ⟨l,hl,eq⟩

theorem row_aux_independent {r : Clause (OneName n)} (off : none ∉ r.map Prod.fst)
    (p : Ports n) (b c : Bool) : rowMix (one p b) r ↔ rowMix (one p c) r := by
  apply row_congr
  rintro ⟨name,sign⟩ used
  cases name with
  | none => exact (off (List.mem_map_of_mem used)).elim
  | some _ => rfl

theorem forbidden_shift (p d : Ports n) (changed : nonconstant d) : nonconstant (p+d+p) := by
  have cancel : p+d+p = d := by
    funext i
    change p i + d i + p i = d i
    cases p i <;> cases d i <;> decide +kernel
  rwa [cancel]

end Boundary

section LowerBound

variable {n : Nat} {bad : Ports n}
variable {eqs : AffineSystem (OneName n)} {raw : CNF (OneName n)}

private theorem rejects_bad (exactly : RepresentsOne bad eqs raw) :
    ∀ bit, ¬ (eqs.Holds (one bad bit) ∧ raw.evalNAE (one bad bit) = true) := by
  intro bit good
  obtain ⟨i,j,distinct⟩ := (exactly bad).mp ⟨bit,good⟩
  change bad i + bad i ≠ bad j + bad j at distinct
  simp [BooleanRing.add_self] at distinct

private theorem no_forced_model (large : 5 ≤ n)
    (small : ∀ r ∈ raw, r.length ≤ 3) (exactly : RepresentsOne bad eqs raw)
    {pivot : AffineEquation (OneName n)} (used : pivot ∈ eqs) (active : auxiliaryParity pivot.vars = true) :
    False := by
  let a := one bad (forcedBit pivot bad)
  have reject : ¬ (eqs.Holds a ∧ raw.evalNAE a = true) := rejects_bad exactly (forcedBit pivot bad)
  by_cases validEq : eqs.Holds a
  · have rawBad : ¬ (raw.evalNAE a = true) := fun yes => reject ⟨validEq,yes⟩
    rw [models_iff] at rawBad
    push Not at rawBad
    obtain ⟨r,listed,failed⟩ := rawBad
    have additive (p q : Ports n) :
        observeRow r (liftDelta pivot (p+q)) =
          observeRow r (liftDelta pivot p) + observeRow r (liftDelta pivot q) := by
      rw [liftDelta_add,observe_add]
    obtain ⟨d,changed,zero⟩ := two_bit_kernel large (fun p => observeRow r (liftDelta pivot p)) additive
    obtain ⟨bit,holds,model⟩ := (exactly (bad+d)).mpr (forbidden_shift bad d changed)
    have fixed := (forces_bit active (bad+d) bit).mp (holds pivot used)
    have row := (models_iff ..).mp model r listed
    rw [fixed,forced_translate] at row
    exact failed ((row_translate (small r listed) a zero).mp row)
  · change ¬ ∀ e ∈ eqs, e.Holds a at validEq
    push Not at validEq
    obtain ⟨e,listed,failed⟩ := validEq
    have additive (p q : Ports n) :
        (parity e.vars (liftDelta pivot (p+q)),false) =
          (parity e.vars (liftDelta pivot p),false) + (parity e.vars (liftDelta pivot q),false) := by
      rw [liftDelta_add,parity_add]
      rfl
    obtain ⟨d,changed,zero⟩ :=
      two_bit_kernel large (fun p => (parity e.vars (liftDelta pivot p),false)) additive
    obtain ⟨bit,holds,_⟩ := (exactly (bad+d)).mpr (forbidden_shift bad d changed)
    have fixed := (forces_bit active (bad+d) bit).mp (holds pivot used)
    have tested := holds e listed
    rw [fixed,forced_translate] at tested
    change parity e.vars (a + liftDelta pivot d) = e.rhs at tested
    rw [parity_add,show parity e.vars (liftDelta pivot d) = (0 : Bool) from congrArg Prod.fst zero,
      add_zero] at tested
    exact failed tested

private theorem free_affine_at_bad (large : 5 ≤ n) (exactly : RepresentsOne bad eqs raw)
    (inactive : ∀ e ∈ eqs, auxiliaryParity e.vars = false) :
    ∀ bit, eqs.Holds (one bad bit) := by
  intro bit e listed
  rw [independent_aux (inactive e listed)]
  by_contra failed
  have additive (p q : Ports n) :
      (boundaryParity e.vars (p+q),false) =
        (boundaryParity e.vars p,false) + (boundaryParity e.vars q,false) := by
    rw [boundaryParity_add]
    rfl
  obtain ⟨d,changed,zero⟩ :=
    two_bit_kernel large (fun p => (boundaryParity e.vars p,false)) additive
  obtain ⟨w,held,_⟩ := (exactly (bad+d)).mpr (forbidden_shift bad d changed)
  have tested := (independent_aux (inactive e listed) _ w).mp (held e listed)
  rw [boundaryParity_add,show boundaryParity e.vars d = (0 : Bool) from congrArg Prod.fst zero,
    add_zero] at tested
  exact failed tested

private theorem no_free_model (large : 5 ≤ n)
    (small : ∀ r ∈ raw, r.length ≤ 3) (exactly : RepresentsOne bad eqs raw)
    (inactive : ∀ e ∈ eqs, auxiliaryParity e.vars = false) : False := by
  have failure (bit : Bool) : ∃ r ∈ raw, ¬ rowMix (one bad bit) r := by
    have failed : ¬ raw.evalNAE (one bad bit) = true :=
      fun yes => rejects_bad exactly bit ⟨free_affine_at_bad large exactly inactive bit,yes⟩
    rw [models_iff] at failed
    push Not at failed
    exact failed
  obtain ⟨r,listed,failed⟩ := failure false
  obtain ⟨t,listed',failed'⟩ := failure true
  have without (r : Clause (OneName n)) (seen : r ∈ raw) (bit : Bool)
      (off : none ∉ r.map Prod.fst) (failed : ¬ rowMix (one bad bit) r) : False := by
    obtain ⟨i,outside⟩ := spare (names := support r)
      (by have h1 := small r seen; have h2 := List.length_filterMap_le Prod.fst r; unfold support; omega)
    obtain ⟨w,_,model⟩ := (exactly (bad+unit i)).mpr (forbidden_shift bad _ (unit_nonconstant large i))
    have row := (models_iff ..).mp model r seen
    exact failed ((row_aux_independent off bad w bit).mp ((support_restrict outside bad w).mp row))
  by_cases live : none ∈ r.map Prod.fst
  · by_cases live' : none ∈ t.map Prod.fst
    · have a := (support_lt live).trans_le (small r listed)
      have b := (support_lt live').trans_le (small t listed')
      obtain ⟨i,outside⟩ := spare (names := support r ++ support t) (by rw [List.length_append]; omega)
      obtain ⟨w,_,model⟩ := (exactly (bad+unit i)).mpr (forbidden_shift bad _ (unit_nonconstant large i))
      cases w
      · exact failed ((support_restrict (fun hit => outside (List.mem_append_left _ hit)) bad false).mp
          ((models_iff ..).mp model r listed))
      · exact failed' ((support_restrict (fun hit => outside (List.mem_append_right _ hit)) bad true).mp
          ((models_iff ..).mp model t listed'))
    · exact without t listed' true live' failed'
  · exact without r listed false live failed

/-- A single excluded complementary pair on five or more terminals needs at least two
private variables, even with arbitrary affine equations on the same labels. -/
theorem one_aux_impossible (large : 5 ≤ n) (small : ∀ r ∈ raw, r.length ≤ 3) :
    ¬ RepresentsOne bad eqs raw := by
  classical
  intro exactly
  by_cases forced : ∃ e ∈ eqs, auxiliaryParity e.vars = true
  · obtain ⟨e,used,active⟩ := forced
    exact no_forced_model large small exactly used active
  · apply no_free_model large small exactly
    intro e used
    exact Bool.eq_false_of_not_eq_true (fun active => forced ⟨e,used,active⟩)

end LowerBound

#print axioms forces_bit
#print axioms row_translate
#print axioms two_bit_kernel
#print axioms one_aux_impossible

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
