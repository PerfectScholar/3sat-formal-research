import ResidualBinaryBankHullBarrierDual

/-! Intersect binary candidates with a single unit bank before checking the other banks. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor

open Cslib.Logic.PL
open Barrier (UnitShape)
open PairProjectionSupport (alphabet mem_alphabet)
open SignedPropagationSubstitution (tautology)

theorem units_eval {g : CNF Nat} (units : ∀ c ∈ g,c.length = 1) (a : Nat → Bool) :
    g.eval a = true ↔ ∀ l ∈ g.flatten,a l.1 = l.2 := by
  rw [← Barrier.avoidBank_iff g units a]
  simp only [Barrier.avoidBank,Clause.eval_eq_false_iff,List.forall_mem_map]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  change a l.1 = !(!l.2) ↔ a l.1 = l.2
  rw [Bool.not_not]

def hits (g : CNF Nat) (r : Clause Nat) : Bool := g.flatten.any r.contains

theorem hits_iff (g : CNF Nat) (r : Clause Nat) :
    hits g r = true ↔ ∃ l ∈ g.flatten,l ∈ r := by
  simp only [hits,List.any_eq_true,List.contains_iff_mem]

theorem entails_iff_hit {g : CNF Nat} (units : ∀ c ∈ g,c.length = 1) (sat : g.Satisfiable)
    {r : Clause Nat} (ordinary : tautology r = false) :
    (∀ a : Nat → Bool,g.eval a = true → r.eval a = true) ↔ hits g r = true := by
  classical
  constructor
  · intro assumed
    apply (hits_iff g r).mpr
    by_contra disjoint
    obtain ⟨m,hm⟩ := sat
    have noAll : ¬ ∀ a : Nat → Bool,r.eval a = true := by
      intro all
      exact Bool.false_ne_true (ordinary.symm.trans ((SilentPivot.tautology_iff_eval r).mpr all))
    obtain ⟨b,miss⟩ := not_forall.mp noAll
    have off : r.eval b = false := Bool.eq_false_iff.mpr miss
    have pins := (units_eval units m).mp hm
    let a (v : Nat) := if v ∈ g.flatten.map Prod.fst then m v else b v
    have model : g.eval a = true := (units_eval units a).mpr fun l used => by
      have h : l.1 ∈ g.flatten.map Prod.fst := List.mem_map_of_mem used
      simp only [a,ite_eq_left h,pins l used]
    obtain ⟨l,used,trueHere⟩ := (Clause.eval_eq_true_iff ..).mp (assumed a model)
    by_cases forced : l.1 ∈ g.flatten.map Prod.fst
    · obtain ⟨k,hk,eq⟩ := List.mem_map.mp forced
      have lSign : m l.1 = l.2 := by simpa only [a,ite_eq_left forced] using trueHere
      have same : k = l := Prod.ext eq (by rw [← pins k hk,eq,lSign])
      exact disjoint ⟨l,same ▸ hk,used⟩
    · have earlier : b l.1 = l.2 := by simpa only [a,ite_eq_right forced] using trueHere
      exact Bool.false_ne_true (off.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,earlier⟩))
  · intro h a model
    obtain ⟨l,inBank,inRow⟩ := (hits_iff g r).mp h
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,(units_eval units a).mp model l inBank⟩

def around (symbols : Clause Nat) (l : Literal Nat) : CNF Nat :=
  [l] :: symbols.flatMap fun m => [[l,m],[m,l]]

def candidates (g : CNF Nat) (fs : Banks) : CNF Nat :=
  g.flatten.flatMap (around (PairProjectionSupport.alphabet (names fs)))

def good (fs : Banks) (r : Clause Nat) : Bool := !tautology r && fs.all (fun g => hits g r)

def fastHull : Banks → CNF Nat
  | [] => [[]]
  | g::rest => (candidates g (g::rest)).filter (good (g::rest))

private theorem mem_names_of_bank {fs : Banks} {g : CNF Nat} (used : g ∈ fs)
    {l : Literal Nat} (here : l ∈ g.flatten) : l.1 ∈ names fs := by
  obtain ⟨c,hc,lit⟩ := List.mem_flatten.mp here
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨c,List.mem_flatten.mpr ⟨g,used,hc⟩,l.2,by simpa only [Prod.eta] using lit⟩)

theorem candidates_in_catalogue {fs : Banks} {g : CNF Nat} (present : g ∈ fs) :
    candidates g fs ⊆ catalogue fs := by
  intro r seen
  obtain ⟨l,inBank,inOptions⟩ := List.mem_flatMap.mp seen
  have name := mem_names_of_bank present inBank
  rcases List.mem_cons.mp inOptions with rfl | h
  · exact mem_catalogue.mpr ⟨Nat.le_succ 1,fun k hk => (List.mem_singleton.mp hk).symm ▸ name⟩
  · obtain ⟨m,letter,perm⟩ := List.mem_flatMap.mp h
    have other := PairProjectionSupport.mem_alphabet.mp letter
    simp only [List.mem_cons,List.not_mem_nil,or_false] at perm
    rcases perm with rfl | rfl
    · exact mem_catalogue.mpr ⟨le_rfl,by simp [name,other]⟩
    · exact mem_catalogue.mpr ⟨le_rfl,by simp [name,other]⟩

theorem candidate_hit {g : CNF Nat} {fs : Banks} {r : Clause Nat}
    (fromCatalogue : r ∈ catalogue fs) (hit : hits g r = true) : r ∈ candidates g fs := by
  obtain ⟨l,inBank,inRow⟩ := (hits_iff g r).mp hit
  obtain ⟨short,scope⟩ := mem_catalogue.mp fromCatalogue
  apply List.mem_flatMap.mpr
  refine ⟨l,inBank,?_⟩
  rcases r with _ | ⟨c,_ | ⟨d,_ | ⟨_,_⟩⟩⟩
  · simp at inRow
  · have eq := List.mem_singleton.mp inRow
    subst l
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rcases List.mem_cons.mp inRow with rfl | h
    · exact List.mem_flatMap.mpr
        ⟨d,PairProjectionSupport.mem_alphabet.mpr (scope d (by simp)),by simp⟩
    · have eq := List.mem_singleton.mp h
      subst l
      exact List.mem_flatMap.mpr
        ⟨c,PairProjectionSupport.mem_alphabet.mpr (scope c (by simp)),by simp⟩
  · simp at short

theorem fastHull_eval {fs : Banks} (shape : UnitShape fs) (a : Nat → Bool) :
    (fastHull fs).eval a = (hull fs).eval a := by
  have thin : ∀ g ∈ fs,∀ c ∈ g,c.length ≤ 2 := fun g hg c hc => by rw [(shape g hg).2.1 c hc]; decide
  cases fs with
  | nil =>
    have empty : ([] : Clause Nat) ∈ hull [] :=
      List.mem_filter.mpr ⟨mem_catalogue.mpr (by simp),rfl⟩
    have bad : (hull []).eval a = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have impossible := (CNF.eval_eq_true_iff ..).mp h [] empty
      simp at impossible
    simpa [fastHull,CNF.eval_cons,Clause.eval_nil] using bad.symm
  | cons g rest =>
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro model
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      cases test : tautology r
      · have forward := (entails_iff thin r).mp (List.mem_filter.mp used).2
        have each (f : CNF Nat) (hf : f ∈ g::rest) : hits f r = true :=
          (entails_iff_hit (shape f hf).2.1 (shape f hf).2.2 test).mp fun b yes => forward b ⟨f,hf,yes⟩
        have accepts : good (g::rest) r = true := by
          rw [good,test,Bool.not_false,Bool.true_and]
          exact List.all_eq_true.mpr each
        exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr
          ⟨candidate_hit (List.mem_filter.mp used).1 (each g (by simp)),accepts⟩)
      · exact (SilentPivot.tautology_iff_eval r).mp test a
    · intro model
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      have inCatalogue := candidates_in_catalogue (List.mem_cons_self : g ∈ g::rest) (List.mem_filter.mp used).1
      have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2
      have ordinary : tautology r = false := by simpa using h.1
      have entailed := (entails_iff thin r).mpr fun b ⟨f,hf,goodModel⟩ =>
        ((entails_iff_hit (shape f hf).2.1 (shape f hf).2.2 ordinary).mpr (List.all_eq_true.mp h.2 f hf)) b goodModel
      exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨inCatalogue,entailed⟩)

private theorem length_flatMap_constant {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (size : ∀ x ∈ xs,(f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,size _ List.mem_cons_self]
    rw [ih (fun x hx => size x (List.mem_cons_of_mem _ hx))]
    simp [Nat.add_mul,Nat.add_comm]

theorem candidates_count (g : CNF Nat) (fs : Banks) :
    (candidates g fs).length = g.flatten.length * (1 + 4*(names fs).length) := by
  have size : (PairProjectionSupport.alphabet (names fs)).length = 2*(names fs).length := by
    rw [PairProjectionSupport.alphabet,length_flatMap_constant _ _ 2 (fun _ _ => rfl)]
    omega
  unfold candidates
  apply length_flatMap_constant
  intro l _
  rw [around,List.length_cons,length_flatMap_constant _ _ 2 (fun _ _ => rfl),size]
  omega

theorem linear_candidates {fs : Banks} {g : CNF Nat} (shape : UnitShape (g::fs)) :
    (candidates g (g::fs)).length ≤ 3*(1 + 4*(names (g::fs)).length) := by
  rw [candidates_count,Barrier.bank_flatten_count g (shape g (by simp)).2.1]
  exact Nat.mul_le_mul_right _ (shape g (by simp)).1

end CanonicalResidual.BinaryBankHull.UnitAnchor
