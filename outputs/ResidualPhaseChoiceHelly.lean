import ResidualPhaseChoicePairInput

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed joint support others options)

def commonThree (rel : Relation) (r : Domain) (a b c : Choice) : Bool :=
  r.1.any fun z => (allowed rel (offer r z) a && allowed rel (offer r z) b) && allowed rel (offer r z) c

def constrain (rel : Relation) (r : Domain) : Relation :=
  rel.filter fun e => joint rel r e.1 e.2

def project (s : State) (r : Domain) : State :=
  ((others s.1 r).map (ChoicePair.restrict s.2 r),constrain s.2 r)

def coherent (rel : Relation) (a b : Choice) : Bool :=
  if a.1 == b.1 then a.2 == b.2 else allowed rel a b

def bad (before : Relation) (r : Domain) (after : State) : Bool :=
  let pool := options after.1
  pool.any fun a => pool.any fun b =>
    coherent after.2 a b && pool.any (fun c =>
      (coherent after.2 a c && coherent after.2 b c) && !commonThree before r a b c)

def eligible (s : State) (r : Domain) : Bool :=
  decide (r.1.length ≤ 3) && !bad s.2 r (project s r)

def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def run (table : CNF Nat) (rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true
  else ChoicePair.decideResidual (sweep (ChoicePair.start table rows))
def attempt (f : CNF Nat) : Option Bool :=
  run (BinaryAffine.setup f).2 (ChoicePath.remaining f)
def refute (f : CNF Nat) : Option Bool := (attempt f).orElse (fun _ => ChoicePair.refute f)

theorem constrain_sublist (rel : Relation) (r : Domain) : (constrain rel r).Sublist rel :=
  List.filter_sublist

theorem project_length {s : State} {r : Domain} (live : r ∈ s.1) : (project s r).1.length < s.1.length := by
  change ((others s.1 r).map (ChoicePair.restrict s.2 r)).length < s.1.length
  rw [List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,live,by simp⟩

theorem allowed_constrain (rel : Relation) (r : Domain) (a b : Choice) :
    allowed (constrain rel r) a b = true ↔ allowed rel a b = true ∧ joint rel r a b = true := by
  have swapped : joint rel r a b = joint rel r b a :=
    List.any_congr rfl (fun z => Bool.and_comm ..)
  simp only [constrain,allowed,Bool.and_eq_true,List.contains_iff_mem,List.mem_filter,← swapped]
  tauto

theorem bad_false_iff (before : Relation) (r : Domain) (after : State) :
    bad before r after = false ↔
      ∀ a ∈ options after.1, ∀ b ∈ options after.1, ∀ c ∈ options after.1,
        coherent after.2 a b = true → coherent after.2 a c = true →
        coherent after.2 b c = true → commonThree before r a b c = true := by
  constructor
  · intro no a ha b hb c hc ab ac bc
    apply Bool.eq_true_of_not_eq_false
    intro miss
    have found : bad before r after = true := List.any_eq_true.mpr
      ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨ab,List.any_eq_true.mpr
        ⟨c,hc,by simp [ac,bc,miss]⟩⟩⟩⟩
    exact Bool.false_ne_true (no.symm.trans found)
  · intro good
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨a,ha,as_⟩ := List.any_eq_true.mp found
    obtain ⟨b,hb,both⟩ := List.any_eq_true.mp as_
    obtain ⟨ab,rest⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨c,hc,final⟩ := List.any_eq_true.mp rest
    have bits := Bool.and_eq_true_iff.mp final
    have earlier := Bool.and_eq_true_iff.mp bits.1
    have yes := good a ha b hb c hc ab earlier.1 earlier.2
    simp [yes] at bits

theorem advance_decreases {s : State} (progress : ¬ (ChoicePair.emptyDomain s = true ∨ pick s = none)) :
    (advance s).1.length < s.1.length := by
  have noEmpty : ChoicePair.emptyDomain s ≠ true := fun h => progress (Or.inl h)
  cases found : pick s with
  | none => exact (progress (Or.inr found)).elim
  | some r =>
    rw [advance,ite_eq_right noEmpty,found]
    exact project_length (List.mem_of_find?_eq_some found)

theorem sweep_terminal (s : State) : ChoicePair.emptyDomain (sweep s) = true ∨ pick (sweep s) = none := by
  have stable {t : State} (h : ChoicePair.emptyDomain t = true ∨ pick t = none) (n : Nat) :
      advance^[n] t = t := by
    have one : advance t = t := by
      rcases h with empty | none
      · simp only [advance,empty,ite_true]
      · simp [advance,none]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,one]
  have limit (n : Nat) (t : State) (enough : t.1.length ≤ n) :
      ChoicePair.emptyDomain (advance^[n] t) = true ∨ pick (advance^[n] t) = none := by
    induction n generalizing t with
    | zero =>
      have nil : t.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      exact Or.inr (by simp [pick,nil])
    | succ n ih =>
      by_cases fixed : ChoicePair.emptyDomain t = true ∨ pick t = none
      · rwa [stable fixed]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have small := advance_decreases fixed; omega)
  exact limit _ _ le_rfl

end CanonicalResidual.ProjectionWidth.ChoiceHelly

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.bad_false_iff
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.sweep_terminal
