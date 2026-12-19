import CoverageWorkPlan
import Mathlib.Analysis.SpecificLimits.Normed

/-! A concrete obstruction to a particular kind of transition state. Exact
boundary branching and a decreasing path rank do not bound the space of an
explicit frontier. Factored states, pruning and other decompositions are not
ruled out. The wires below are not asserted to be minimal outside instances. -/
namespace CanonicalResidual.Coverage.BoundaryFrontierBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM SemanticSupport
open ThreeGroupsOneException (Formula)

abbrev Word (n : Nat) := Fin n → Bool

def normalizedPin (f : Formula) (v : Nat) (b : Bool) : Formula :=
  ChoiceLearning.prepareThree 1 (f.restrict v b)

/-- At a minimum outside the frozen box, the actual two children are both
smaller and reached. The Boolean OR joins satisfiability, not arbitrary
boundary profiles or claims of membership for the parent. -/
theorem minimal_pin_step {maxCap : Nat} {f : Formula} {v : Nat}
    (m : CoverageBoxV2.MinimalOutside maxCap f) (live : v ∈ f.vars) :
    (∀ b, BoundaryPeel.Smaller (normalizedPin f v b) f ∧
      CoverageBoxV2.Reached maxCap (normalizedPin f v b)) ∧
    (f.Satisfiable ↔ (normalizedPin f v false).Satisfiable ∨ (normalizedPin f v true).Satisfiable) := by
  have exactPin (b : Bool) : (normalizedPin f v b).Satisfiable ↔ (f.restrict v b).Satisfiable := by
    have wide : ∀ r ∈ f.restrict v b, r.length ≤ 3 := by
      intro r seen
      obtain ⟨c,hc,_,_,len⟩ := CNF.exists_clause_subset_of_mem_restrict seen
      exact len.trans (m.1.1.1.1 c hc)
    apply (ChoiceLearning.prepareThree_exact 1 _).trans
    change ((∀ r ∈ f.restrict v b, r.length ≤ 3) ∧ (f.restrict v b).Satisfiable) ↔ _
    exact and_iff_right wide
  refine ⟨fun b => ⟨BoundaryPeel.pin_smaller f v b live,CoverageBoxV2.pin_reached m live b⟩,?_⟩
  rw [exactPin false,exactPin true]
  exact CNF.satisfiable_iff_restrict f v

/-- Left names are below `n`; right names start at `n`. -/
def portClause (n i : Nat) (b : Bool) : Clause Nat := [(i,b),(n+i,!b)]

def wires (n : Nat) : Formula :=
  (List.range n).map (fun i => portClause n i false) ++
  (List.range n).map (fun i => portClause n i true)

theorem wires_exact (n : Nat) (a : Nat → Bool) :
    (wires n).eval a = true ↔ ∀ i : Fin n, a i.val = a (n+i.val) := by
  rw [CNF.eval_eq_true_iff]
  simp only [wires,List.forall_mem_append,List.forall_mem_map,List.mem_range]
  constructor
  · intro h i
    have left := h.1 i.val i.isLt
    have right := h.2 i.val i.isLt
    cases hx : a i.val <;> cases hy : a (n+i.val) <;>
      simp_all [portClause,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  · intro h
    constructor <;> intro i hi <;>
      have eq := h ⟨i,hi⟩ <;>
      change a i = a (n+i) at eq <;>
      cases hx : a i <;> cases hy : a (n+i) <;>
      simp_all [portClause,Clause.eval_cons,Clause.eval_nil,Literal.eval]

def pins {k : Nat} (p : Word k) (v : Nat) : Option Bool :=
  if h : v < k then some (p ⟨v,h⟩) else none

def cofactor (n : Nat) {k : Nat} (p : Word k) : Formula := (wires n).restrictBy (pins p)

/-- Which full right-hand boundary assignments extend this actual cofactor? -/
def Extends (n : Nat) {k : Nat} (p : Word k) (q : Word n) : Prop :=
  ∃ a : Nat → Bool, (cofactor n p).eval a = true ∧ ∀ i : Fin n, a (n+i.val) = q i

private def realize {n : Nat} (q : Word n) (v : Nat) : Bool :=
  if h : v < n then q ⟨v,h⟩ else if h : v-n < n then q ⟨v-n,h⟩ else false

private theorem realize_left {n : Nat} (q : Word n) (i : Fin n) : realize q i.val = q i := by
  simp [realize,i.isLt]

private theorem realize_right {n : Nat} (q : Word n) (i : Fin n) : realize q (n+i.val) = q i := by
  simp [realize,show ¬ n+i.val < n by omega,i.isLt]

theorem cofactor_profile {n k : Nat} (hk : k ≤ n) (p : Word k) (q : Word n) :
    Extends n p q ↔ ∀ i : Fin k, q (Fin.castLE hk i) = p i := by
  constructor
  · rintro ⟨a,hit,right⟩ i
    let z (v : Nat) := (pins p v).getD (a v)
    have respects (v : Nat) (b : Bool) (h : pins p v = some b) : z v = b := by simp [z,h]
    have keep : (cofactor n p).eval z = true := by
      refine (CNF.eval_congr (fun v hv => ?_)).trans hit
      have free := (CNF.vars_restrictBy_subset (wires n) (pins p) v hv).2
      simp [z,free]
    have root : (wires n).eval z = true := by
      rw [← CNF.eval_restrictBy (φ := wires n) (ρ := pins p) respects]
      exact keep
    have l : z i.val = p i := respects _ _ (by simp [pins,i.isLt])
    have r : z (n+i.val) = q (Fin.castLE hk i) := by
      have free : pins p (n+i.val) = none := by simp [pins,show ¬ n+i.val < k by omega]
      simpa [z,free] using right (Fin.castLE hk i)
    exact r.symm.trans (((wires_exact n z).mp root (Fin.castLE hk i)).symm.trans l)
  · intro fit
    have respects (v : Nat) (b : Bool) (h : pins p v = some b) : realize q v = b := by
      by_cases live : v < k
      · have eq : p ⟨v,live⟩ = b := by simpa [pins,live] using h
        exact (realize_left q (Fin.castLE hk ⟨v,live⟩)).trans ((fit ⟨v,live⟩).trans eq)
      · simp [pins,live] at h
    refine ⟨realize q,?_,realize_right q⟩
    rw [show cofactor n p = (wires n).restrictBy (pins p) from rfl,CNF.eval_restrictBy respects]
    exact (wires_exact n _).mpr (fun i => (realize_left q i).trans (realize_right q i).symm)

def extend {k : Nat} (p : Word k) (b : Bool) : Word (k+1) :=
  fun i => if h : i.val < k then p ⟨i.val,h⟩ else b

def potential (n k : Nat) := n-k

/-- Each split is pointwise exact on the boundary, and both successors
strictly decrease the same natural rank. -/
theorem split_step {n k : Nat} (live : k < n) (p : Word k) (q : Word n) :
    (Extends n p q ↔ Extends n (extend p false) q ∨ Extends n (extend p true) q) ∧
    potential n (k+1) < potential n k := by
  refine ⟨?_,by unfold potential; omega⟩
  rw [cofactor_profile (by omega : k ≤ n),cofactor_profile (by omega : k+1 ≤ n),
    cofactor_profile (by omega : k+1 ≤ n)]
  constructor
  · intro old
    have next (b : Bool) (bit : q ⟨k,live⟩ = b) :
        ∀ i : Fin (k+1), q (Fin.castLE (show k+1 ≤ n by omega) i) = extend p b i := by
      intro i
      by_cases h : i.val < k
      · have eq : (Fin.castLE (show k+1 ≤ n by omega) i) =
            Fin.castLE (show k ≤ n by omega) (⟨i.val,h⟩ : Fin k) := Fin.ext rfl
        rw [eq]
        simpa only [extend,dite_eq_left h] using old ⟨i.val,h⟩
      · have last : i.val = k := by omega
        have eq : (Fin.castLE (show k+1 ≤ n by omega) i) = (⟨k,live⟩ : Fin n) := Fin.ext last
        simpa [extend,h,eq] using bit
    cases bit : q ⟨k,live⟩
    · exact Or.inl (next false bit)
    · exact Or.inr (next true bit)
  · rintro (branch | branch) i <;> simpa [extend,i.isLt] using branch i.castSucc

def pad {k n : Nat} (p : Word k) : Word n :=
  fun i => if h : i.val < k then p ⟨i.val,h⟩ else false

theorem all_prefixes_live {n k : Nat} (hk : k ≤ n) (p : Word k) : Extends n p (pad p) := by
  apply (cofactor_profile hk p _).mpr
  intro i
  simp [pad,i.isLt]

/-- A key consumed by an exact boundary test can merge only continuation-
equivalent histories. Here any two distinct histories are distinguishable. -/
theorem exact_keys_injective {n k : Nat} (hk : k ≤ n) {S : Type}
    (key : Word k → S) (accepts : S → Word n → Prop)
    (exact : ∀ p q, accepts (key p) q ↔ Extends n p q) : Function.Injective key := by
  intro p r same
  have seen : accepts (key r) (pad p) := same ▸ (exact p _).mpr (all_prefixes_live hk p)
  have fit := (cofactor_profile hk r _).mp ((exact r _).mp seen)
  funext i
  simpa [pad,i.isLt] using fit i

/-- Only an explicitly materialized frontier is charged once per key. This
does not claim an exponential lower bound on the size of one individual key. -/
theorem explicit_frontier_bits {n k : Nat} (hk : k ≤ n) {S : Type}
    (enc : S ↪ List Bool) (key : Word k → S) (accepts : S → Word n → Prop)
    (exact : ∀ p q, accepts (key p) q ↔ Extends n p q)
    (states : List S) (complete : ∀ p, key p ∈ states) :
    2^k ≤ (encList enc states).length := by
  classical
  let place (p : Word k) : ↥states.toFinset := ⟨key p,List.mem_toFinset.mpr (complete p)⟩
  have one : Function.Injective place := fun _ _ eq =>
    exact_keys_injective hk key accepts exact (congrArg Subtype.val eq)
  have count := Fintype.card_le_of_injective place one
  rw [Fintype.card_coe] at count
  have count' : 2^k ≤ states.toFinset.card := by simpa [Word,Fintype.card_pi] using count
  exact (count'.trans (List.toFinset_card_le states)).trans (length_le_length_encList enc states)

open BoundaryPeel (OnBoundary)

/-- A continuation requiring one full right assignment is a legal CNF test
that distinguishes the cofactor profiles. -/
def test {n : Nat} (q : Word n) : Formula :=
  (List.finRange n).map (fun i => [(n+i.val,q i)])

theorem test_exact {n : Nat} (q : Word n) (a : Nat → Bool) :
    (test q).eval a = true ↔ ∀ i : Fin n, a (n+i.val) = q i := by
  rw [CNF.eval_eq_true_iff]
  simp [test,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem continuation_exact {n k : Nat} (p : Word k) (q : Word n) :
    (cofactor n p ++ test q : Formula).Satisfiable ↔ Extends n p q := by
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,test_exact,Extends]

private theorem literal_bits {n v : Nat} (h : v ≤ 2*n) (b : Bool) :
    (encPair encNat encBool (v,b)).length ≤ 2*n+6 := by
  have len : (encNat v).length ≤ n+2 := by
    rw [encNat_apply,Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    rw [show n+2=(n+1)+1 from rfl,pow_succ,pow_succ]
    have t := Nat.lt_two_pow_self (n := n)
    omega
  rw [length_encPair]
  have bit : (encBool b).length = 1 := by cases b <;> rfl
  change 2 * (encNat v).length + 1 + (encBool b).length ≤ _
  omega

private theorem port_bits {n i : Nat} (hi : i < n) (b : Bool) :
    (encList (encPair encNat encBool) (portClause n i b)).length ≤ 8*n+26 := by
  have small := length_encList_le (encPair encNat encBool) (portClause n i b)
    (b := 2*n+6) (by
      rintro x hx
      simp only [portClause,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact literal_bits (by omega) _
      · exact literal_bits (by omega) _)
  simp only [portClause,List.length_cons,List.length_nil] at small
  unfold portClause
  omega

theorem source_bits (n : Nat) : (encCNF (wires n)).length ≤ 2*n*(16*n+53) := by
  unfold encCNF
  have small := length_encList_le (encList (encPair encNat encBool)) (wires n)
    (b := 8*n+26) (by
      intro r hr
      rcases List.mem_append.mp hr with h | h <;>
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h <;>
        exact port_bits (List.mem_range.mp hi) _)
  have rows : (wires n).length = 2*n := by simp [wires]; omega
  rw [rows] at small
  simpa only [show 2*(8*n+26)+1=16*n+53 by omega] using small

open Filter Topology in
private theorem eventual_pow (c d : Nat) : ∀ᶠ n : Nat in atTop, c*n^d < 2^n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)
  have lim' : Tendsto (fun n : Nat => (c : ℝ) * ((n : ℝ)^d / 2^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul (c : ℝ)
  have under := (tendsto_order.1 lim').2 (1 : ℝ) (by norm_num)
  filter_upwards [under] with n hn
  have h : ((c : ℝ) * (n : ℝ)^d) / 2^n < 1 := by simpa only [mul_div_assoc] using hn
  have grew := (div_lt_one (by positivity : (0 : ℝ) < 2^n)).mp h
  exact_mod_cast grew

/-- At residual rank one, an explicit complete frontier for arbitrary
continuation tests cannot meet the `Plan.storage_poly` kind of size bound. -/
theorem no_uniform_polynomial_frontier {S : Type} (enc : S ↪ List Bool)
    (key : ∀ n, Word n → S) (accepts : ∀ n, S → Word (n+1) → Prop)
    (exact : ∀ n p q, accepts n (key n p) q ↔ Extends (n+1) p q)
    (states : Nat → List S) (complete : ∀ n p, key n p ∈ states n) :
    ¬ PolyBounded (fun n => (encCNF (wires (n+1))).length)
      (fun n => (encList enc (states n)).length) := by
  intro poly
  obtain ⟨c,d,bound⟩ := poly.exists_le
  have lower (n : Nat) : 2^n ≤ (encList enc (states n)).length :=
    explicit_frontier_bits (Nat.le_succ n) enc (key n) (accepts n) (exact n) (states n) (complete n)
  have input (n : Nat) (hn : 1 ≤ n) : (encCNF (wires (n+1))).length + 1 ≤ 405*n^2 := by
    have a : 2*(n+1) ≤ 4*n := by omega
    have b : 16*(n+1)+53 ≤ 101*n := by omega
    have prod := Nat.mul_le_mul a b
    have square : 1 ≤ n*n := Nat.mul_le_mul hn hn
    have size := source_bits (n+1)
    nlinarith [pow_two n]
  obtain ⟨N,above⟩ := Filter.eventually_atTop.1 (eventual_pow (c*405^d) (2*d))
  let n := max N 1
  have bigger := above n (le_max_left ..)
  have limit := (bound n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (input n (le_max_right ..)) d))
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at limit
  exact (not_lt_of_ge ((lower n).trans limit)) bigger

end CanonicalResidual.Coverage.BoundaryFrontierBarrier

#print axioms CanonicalResidual.Coverage.BoundaryFrontierBarrier.split_step
#print axioms CanonicalResidual.Coverage.BoundaryFrontierBarrier.explicit_frontier_bits
#print axioms CanonicalResidual.Coverage.BoundaryFrontierBarrier.no_uniform_polynomial_frontier
#print axioms CanonicalResidual.Coverage.BoundaryFrontierBarrier.minimal_pin_step
