import ResidualFourChoiceTransport

/-! Keep one choice per permutation component, and collect all other rows on
    the component representatives before compiling any Boolean recoding. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport

open Cslib.Logic.PL

def members {n : Nat} (q : Layout n) (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => root q i == r

theorem mem_members {n : Nat} (q : Layout n) (r i : Fin n) :
    i ∈ members q r ↔ root q i = r := by simp [members]

private def localPairs {n : Nat} (edges : Edges n) (q : Layout n)
    (us vs : List (Fin n)) (a b : Choice) : Bool :=
  us.all fun i => vs.all fun j => edges i j (move q i a) (move q j b)

private theorem localPairs_exact {n : Nat} (edges : Edges n) (q : Layout n)
    (us vs : List (Fin n)) (a b : Choice) :
    localPairs edges q us vs a b = true ↔
      ∀ i ∈ us, ∀ j ∈ vs, edges i j (move q i a) (move q j b) = true := by
  simp only [localPairs,List.all_eq_true]

private def rootDomain {n : Nat} (edges : Edges n) (q : Layout n) (us : List (Fin n)) (a : Choice) : Bool :=
  if us.isEmpty then a == (false,false) else localPairs edges q us us a a

def domain {n : Nat} (edges : Edges n) (q : Layout n) (r : Fin n) (a : Choice) : Bool :=
  rootDomain edges q (members q r) a

def domainValues {n : Nat} (edges : Edges n) (q : Layout n) (r : Fin n) : List Choice :=
  choices.filter (domain edges q r)

theorem domain_mem {n : Nat} (edges : Edges n) (q : Layout n) (r : Fin n) (a : Choice) :
    a ∈ domainValues edges q r ↔ domain edges q r a = true := by
  simp only [domainValues,List.mem_filter,mem_choices,true_and]

private theorem domain_tests {n : Nat} {edges : Edges n} {q : Layout n} {r : Fin n} {a : Choice}
    (valid : domain edges q r a = true) (i : Fin n) (hi : i ∈ members q r)
    (j : Fin n) (hj : j ∈ members q r) :
    edges i j (move q i a) (move q j a) = true := by
  have h : (members q r).isEmpty = false := by
    cases e : members q r with
    | nil => simp [e] at hi
    | cons => rfl
  exact (localPairs_exact ..).mp (by simpa [domain,rootDomain,h] using valid) i hi j hj

@[local simp] private theorem get_vector {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

def prepareQuotient {n : Nat} (edges : Edges n) (q : Layout n) : Vector (Vector Bool 4) n × (Unit → Edges n) :=
  let buckets := Vector.ofFn (members q)
  let domains := Vector.ofFn (fun r => Vector.ofFn fun a : Fin 4 =>
    rootDomain edges q (buckets.get r) (fromIndex a))
  (domains,fun () =>
    let edges' := Vector.ofFn fun r => Vector.ofFn fun s =>
      Vector.ofFn fun a : Fin 4 => Vector.ofFn fun b : Fin 4 =>
        ((domains.get r).get a && (domains.get s).get b) &&
          ((r == s) || localPairs edges q (buckets.get r) (buckets.get s) (fromIndex a) (fromIndex b))
    fun r s a b => (((edges'.get r).get s).get (choiceIndex a)).get (choiceIndex b))

def quotient {n : Nat} (edges : Edges n) (q : Layout n) : Edges n := (prepareQuotient edges q).2 ()

def smallProfiles {n : Nat} (ds : Vector (Vector Bool 4) n) : Bool :=
  (List.finRange n).all (fun r => decide ((choices.filter fun a => (ds.get r).get (choiceIndex a)).length ≤ 2))

theorem smallProfiles_exact {n : Nat} (edges : Edges n) (q : Layout n) :
    smallProfiles (prepareQuotient edges q).1 = true ↔ ∀ r, (domainValues edges q r).length ≤ 2 := by
  simp [smallProfiles,prepareQuotient,domainValues,fromIndex_inverse,List.all_eq_true]
  rfl

def emptyProfiles {n : Nat} (ds : Vector (Vector Bool 4) n) : Bool :=
  (List.finRange n).any (fun r => choices.all fun a => !(ds.get r).get (choiceIndex a))

theorem emptyProfiles_exact {n : Nat} (edges : Edges n) (q : Layout n) :
    emptyProfiles (prepareQuotient edges q).1 = true ↔ ∃ r, ∀ a, domain edges q r a = false := by
  simp [emptyProfiles,prepareQuotient,mem_choices,fromIndex_inverse,List.any_eq_true,List.all_eq_true]
  rfl

theorem quotient_get {n : Nat} (edges : Edges n) (q : Layout n) (r s : Fin n) (a b : Choice) :
    quotient edges q r s a b = true ↔ domain edges q r a = true ∧ domain edges q s b = true ∧
      (r = s ∨ ∀ i ∈ members q r, ∀ j ∈ members q s, edges i j (move q i a) (move q j b) = true) := by
  simp [quotient,prepareQuotient,domain,fromIndex_inverse,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,localPairs_exact,and_assoc]

theorem quotient_lifts {n : Nat} {edges : Edges n} {q : Layout n} {w : Fin n → Choice}
    (valid : original (quotient edges q) w) : original edges (lift q w) := by
  intro i j
  have hi : i ∈ members q (root q i) := (mem_members ..).mpr rfl
  have hj : j ∈ members q (root q j) := (mem_members ..).mpr rfl
  obtain ⟨d,_,link⟩ := (quotient_get edges q (root q i) (root q j) _ _).mp (valid _ _)
  rcases link with same | real
  · rw [← same] at hj
    unfold lift
    rw [← same]
    exact domain_tests d i hi j hj
  · exact real i hi j hj

open scoped BigOperators

theorem members_total {n : Nat} (q : Layout n) :
    ∑ r : Fin n, (members q r).length = n := by
  let U : Finset (Fin n) := Finset.univ
  have split := Finset.card_eq_sum_card_fiberwise (f := root q) (s := U) (t := U)
    (fun _ _ => Finset.mem_univ _)
  have count (r : Fin n) : (U.filter (fun i => root q i = r)).card = (members q r).length := by
    have eq : U.filter (fun i => root q i = r) = (members q r).toFinset := by
      ext i
      simp [U,mem_members]
    exact eq ▸ List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)
  simpa only [U,count,Finset.card_univ,Fintype.card_fin] using split.symm

theorem members_pairs {n : Nat} (q : Layout n) :
    ∑ r : Fin n, ∑ s : Fin n, (members q r).length * (members q s).length = n*n := by
  simp only [← Finset.mul_sum,members_total,← Finset.sum_mul]

def tableProbes {n : Nat} (q : Layout n) : Nat :=
  4 * (∑ r : Fin n, (members q r).length * (members q r).length) +
    16 * (∑ r : Fin n, ∑ s : Fin n, (members q r).length * (members q s).length)

theorem tableProbes_bound {n : Nat} (q : Layout n) : tableProbes q ≤ 20 * (n*n) := by
  have diag : (∑ r : Fin n, (members q r).length * (members q r).length) ≤ n*n := by
    rw [← members_pairs q]
    exact Finset.sum_le_sum (fun r _ => Finset.single_le_sum (f := fun s =>
      (members q r).length * (members q s).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  unfold tableProbes
  rw [members_pairs q]
  calc
    _ ≤ 4*(n*n) + 16*(n*n) := Nat.add_le_add_right (Nat.mul_le_mul_left 4 diag) _
    _ = 20*(n*n) := by rw [← Nat.add_mul]

def normalize {n : Nat} (q : Layout n) (w : Fin n → Choice) (r : Fin n) : Choice :=
  if (members q r).isEmpty then (false,false) else w r

theorem normalize_lift {n : Nat} (q : Layout n) (w : Fin n → Choice) :
    lift q (normalize q w) = lift q w := by
  funext i
  have hi : i ∈ members q (root q i) := (mem_members ..).mpr rfl
  have active : (members q (root q i)).isEmpty = false := by
    cases h : members q (root q i) with
    | nil => simp [h] at hi
    | cons => rfl
  simp [lift,normalize,active]

theorem quotient_accepts_lift {n : Nat} {edges : Edges n} (q : Layout n) (w : Fin n → Choice)
    (good : original edges (lift q w)) : original (quotient edges q) (normalize q w) := by
  have model : original edges (lift q (normalize q w)) := (normalize_lift q w).symm ▸ good
  let nw := normalize q w
  have test (r s i j : Fin n) (hi : i ∈ members q r) (hj : j ∈ members q s) :
      edges i j (move q i (nw r)) (move q j (nw s)) = true := by
    rw [← (mem_members q r i).mp hi,← (mem_members q s j).mp hj]
    exact model i j
  have allowed (r : Fin n) : domain edges q r (nw r) = true := by
    by_cases empty : (members q r).isEmpty = true
    · simp [nw,normalize,domain,rootDomain,empty]
    · have tests : localPairs edges q (members q r) (members q r) (nw r) (nw r) = true :=
        (localPairs_exact ..).mpr (fun i hi j hj => test r r i j hi hj)
      simpa [domain,rootDomain,empty] using tests
  intro r s
  exact (quotient_get edges q r s _ _).mpr
    ⟨allowed r,allowed s,Or.inr (fun i hi j hj => test r s i j hi hj)⟩

theorem quotient_exact {n : Nat} (edges : Edges n) :
    (∃ w, original (quotient edges (discover edges)) w) ↔ ∃ w, original edges w := by
  constructor
  · rintro ⟨w,valid⟩
    exact ⟨lift (discover edges) w,quotient_lifts valid⟩
  · rintro ⟨w,valid⟩
    exact ⟨normalize (discover edges) w,quotient_accepts_lift _ _ ((discover_keeps valid).symm ▸ valid)⟩

theorem cycle_fixed {n : Nat} {edges : Edges n} {q : Layout n}
    (i j r : Fin n) (e : Choice ≃ Choice)
    (hi : root q i = r) (hj : root q j = r)
    (forced : ∀ a b, edges i j a b = true ↔ b = e a)
    (a : Choice) (allowed : domain edges q r a = true) :
    (((move q i).trans e).trans (move q j).symm) a = a := by
  have old := domain_tests allowed i ((mem_members ..).mpr hi) j ((mem_members ..).mpr hj)
  have eq := (forced _ _).mp old
  change (move q j).symm (e (move q i a)) = a
  rw [← eq,(move q j).symm_apply_apply]

theorem cycle_restricts_domain {n : Nat} {edges : Edges n} {q : Layout n}
    (i j r : Fin n) (e : Choice ≃ Choice)
    (hi : root q i = r) (hj : root q j = r)
    (forced : ∀ a b, edges i j a b = true ↔ b = e a)
    (twisted : ∃ a, (((move q i).trans e).trans (move q j).symm) a ≠ a) :
    (domainValues edges q r).length ≤ 2 := by
  let p := ((move q i).trans e).trans (move q j).symm
  have unique : choices.Nodup := by decide +kernel
  have uniqueDomain : (domainValues edges q r).Nodup := unique.filter _
  have sub : domainValues edges q r ⊆ choices.filter (fun a => p a == a) := by
    intro a ha
    exact List.mem_filter.mpr ⟨mem_choices a,beq_iff_eq.mpr
      (cycle_fixed i j r e hi hj forced a ((domain_mem ..).mp ha))⟩
  exact (uniqueDomain.length_le_of_subset sub).trans (fixed_support_bound p twisted)

private theorem collision {A : Type} (xs : List A) (few : xs.length ≤ 2)
    {a b c : A} (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) : a = b ∨ a = c ∨ b = c := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z,rest⟩⟩⟩
  · simp at ha
  · simp at ha hb hc
    grind
  · simp at ha hb hc
    grind
  · simp at few

private theorem small_compatible {R : Choice → Choice → Prop} {xs ys : List Choice}
    (shortX : xs.length ≤ 2) (shortY : ys.length ≤ 2)
    (sub : ∀ a b, R a b → a ∈ xs ∧ b ∈ ys) (p q : Mode) : Compatible R p q := by
  intro a b c x y z h₁ h₂ h₃
  have A := sub _ _ h₁
  have B := sub _ _ h₂
  have C := sub _ _ h₃
  have l := collision xs shortX A.1 B.1 C.1
  have r := collision ys shortY A.2 B.2 C.2
  rcases l with rfl | rfl | rfl <;> rcases r with rfl | rfl | rfl
  all_goals
    first
    | simpa only [(median_repeat _ _ _).1,(median_repeat _ _ _).2.1,(median_repeat _ _ _).2.2] using h₁
    | simpa only [(median_repeat _ _ _).1,(median_repeat _ _ _).2.1,(median_repeat _ _ _).2.2] using h₂
    | simpa only [(median_repeat _ _ _).1,(median_repeat _ _ _).2.1,(median_repeat _ _ _).2.2] using h₃

theorem quotient_recodes_small {n : Nat} {edges : Edges n} {q : Layout n}
    (small : ∀ r, (domainValues edges q r).length ≤ 2) (w : Fin n → Mode) :
    recoding (quotient edges q) w := by
  intro i j
  refine small_compatible (R := fun a b => quotient edges q i j a b = true)
    (small i) (small j) (fun a b good => ?_) (w i) (w j)
  have hits := (quotient_get edges q i j a b).mp good
  exact ⟨(domain_mem ..).mpr hits.1,(domain_mem ..).mpr hits.2.1⟩

private def direct {n : Nat} (edges : Edges n) : Bool :=
  solveNumberedBinary ((combined edges (fun _ => 0)).relabel bitName)

private theorem direct_exact {n : Nat} {edges : Edges n} (works : recoding edges (fun _ => 0)) :
    direct edges = true ↔ ∃ w, original edges w := by
  have width : ∀ r ∈ (combined edges (fun _ => 0)).relabel bitName, r.length ≤ 2 := by
    intro r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    simpa [Clause.relabel] using combined_width edges (fun _ => 0) s hs
  rw [direct,solveNumberedBinary_exact width,CNF.satisfiable_relabel (bitName_injective n)]
  exact combined_exact works

def reduceFirst {n : Nat} (edges : Edges n) : Option Bool :=
  let prepared := prepareQuotient edges (discover edges)
  if emptyProfiles prepared.1 then some false else
    let reduced := prepared.2 ()
    if smallProfiles prepared.1 then some (direct reduced)
    else (solveRecoded reduced).orElse fun _ => solveRecoded edges

theorem reduceFirst_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : reduceFirst edges = some b) : b = true ↔ ∃ w, original edges w := by
  by_cases empty : emptyProfiles (prepareQuotient edges (discover edges)).1 = true
  · have eq : false = b := by simpa [reduceFirst,empty] using answer
    have no : ¬ ∃ w, original edges w := by
      intro existsOld
      obtain ⟨w,model⟩ := (quotient_exact edges).mpr existsOld
      obtain ⟨r,off⟩ := (emptyProfiles_exact edges _).mp empty
      have yes := ((quotient_get edges (discover edges) r r (w r) (w r)).mp (model r r)).1
      exact Bool.false_ne_true ((off (w r)).symm.trans yes)
    exact iff_of_false (eq ▸ Bool.false_ne_true) no
  · by_cases pass : smallProfiles (prepareQuotient edges (discover edges)).1 = true
    · have eq : direct (quotient edges (discover edges)) = b := by
        simpa [reduceFirst,empty,pass,quotient] using answer
      have small := (smallProfiles_exact edges _).mp pass
      exact (eq ▸ direct_exact (quotient_recodes_small small _)).trans (quotient_exact edges)
    · have lowered :
          (solveRecoded (quotient edges (discover edges))).orElse (fun _ => solveRecoded edges) = some b := by
        simpa [reduceFirst,empty,pass,quotient] using answer
      cases h : solveRecoded (quotient edges (discover edges)) with
      | none =>
          rw [h] at lowered
          exact solveRecoded_exact lowered
      | some a =>
          rw [h] at lowered
          exact (solveRecoded_exact (h.trans lowered)).trans (quotient_exact edges)

theorem reduceFirst_total_small {n : Nat} {edges : Edges n}
    (small : ∀ r, (domainValues edges (discover edges) r).length ≤ 2) :
    (reduceFirst edges).isSome = true := by
  have pass := (smallProfiles_exact edges _).mpr small
  by_cases empty : emptyProfiles (prepareQuotient edges (discover edges)).1 = true <;>
    simp [reduceFirst,pass,empty]

theorem reduceFirst_split_exact {n : Nat} {edges : Edges n} {b : Bool}
    (answer : reduceFirst edges = some b) : b = true ↔ (splitWithEdges edges).Satisfiable :=
  (reduceFirst_exact answer).trans (splitWithEdges_exact edges).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport

