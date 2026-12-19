import PvsNPNativeBridge
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.GuardSupport

def Covers {α : Type} (rows : List (List α)) (seeds : Finset α) : Prop :=
  ∀ r ∈ rows, ∃ p ∈ r, p ∈ seeds

def scan {α : Type} [DecidableEq α] (q : List (List α) × List α) : Bool :=
  q.1.all (fun r => r.any (fun p => decide (p ∈ q.2)))

theorem scan_exact {α : Type} [DecidableEq α] (rows : List (List α)) (seeds : List α) :
    scan (rows, seeds) = true ↔ Covers rows seeds.toFinset := by
  simp [scan, Covers, List.all_eq_true, List.any_eq_true]

def FamilyExact {α : Type} (rows : List (List α)) (tests : List (Finset α)) : Prop :=
  ∀ seeds : Finset α, Covers rows seeds ↔ ∃ t ∈ tests, t ⊆ seeds

abbrev Choice (n : Nat) := Fin n × Bool

def disjointPairs (n : Nat) : List (List (Choice n)) :=
  (List.finRange n).map (fun i => [(i, false), (i, true)])

def onePerPair {n : Nat} (bits : Fin n → Bool) : Finset (Choice n) :=
  Finset.univ.image (fun i => (i, bits i))

theorem mem_onePerPair {n : Nat} (bits : Fin n → Bool) (i : Fin n) (b : Bool) :
    (i, b) ∈ onePerPair bits ↔ bits i = b := by
  simp [onePerPair, Finset.mem_image]

theorem onePerPair_covers {n : Nat} (bits : Fin n → Bool) : Covers (disjointPairs n) (onePerPair bits) := by
  intro r used
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp used
  exact ⟨(i, bits i), by cases bits i <;> simp, (mem_onePerPair ..).mpr rfl⟩

theorem onePerPair_card {n : Nat} (bits : Fin n → Bool) : (onePerPair bits).card = n := by
  rw [onePerPair, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem onePerPair_minimal {n : Nat} (bits : Fin n → Bool) {seeds : Finset (Choice n)}
    (covers : Covers (disjointPairs n) seeds) (sub : seeds ⊆ onePerPair bits) : seeds = onePerPair bits := by
  apply Finset.Subset.antisymm sub
  rintro ⟨i, b⟩ seen
  obtain ⟨⟨j, sign⟩, inPair, picked⟩ := covers [(i, false), (i, true)]
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have eq : j = i := by
    rcases List.mem_cons.mp inPair with h | h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst (List.mem_singleton.mp h)
  subst j
  have same : sign = b := ((mem_onePerPair bits i sign).mp (sub picked)).symm.trans
    ((mem_onePerPair bits i b).mp seen)
  exact same ▸ picked

theorem onePerPair_injective (n : Nat) : Function.Injective (@onePerPair n) := by
  intro a b eq
  funext i
  exact ((mem_onePerPair b i (a i)).mp (eq ▸ (mem_onePerPair a i (a i)).mpr rfl)).symm

theorem explicit_family_lower {n : Nat} {tests : List (Finset (Choice n))}
    (exactOn : FamilyExact (disjointPairs n) tests) : 2 ^ n ≤ tests.length := by
  have repeats (bits : Fin n → Bool) : onePerPair bits ∈ tests := by
    obtain ⟨test, used, sub⟩ := (exactOn _).mp (onePerPair_covers bits)
    have yes := (exactOn test).mpr ⟨test, used, Finset.Subset.refl _⟩
    rwa [onePerPair_minimal bits yes sub] at used
  let mapBits : (Fin n → Bool) → ↑tests.toFinset :=
    fun b => ⟨onePerPair b, List.mem_toFinset.mpr (repeats b)⟩
  have bound := Fintype.card_le_of_injective mapBits (fun _ _ eq => onePerPair_injective n (congrArg Subtype.val eq))
  have cardBound : 2 ^ n ≤ tests.toFinset.card := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] using bound
  exact cardBound.trans (List.toFinset_card_le _)

theorem disjointPairs_card_minimum {n : Nat} {seeds : Finset (Choice n)}
    (ok : Covers (disjointPairs n) seeds) : n ≤ seeds.card := by
  let bits : Fin n → Bool := fun i => decide ((i, true) ∈ seeds)
  have sub : onePerPair bits ⊆ seeds := by
    rintro ⟨i,b⟩ marked
    have chosen := (mem_onePerPair bits ..).mp marked
    obtain ⟨p, located, picked⟩ := ok _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    cases b
    · have no : (i,true) ∉ seeds := by simpa [bits] using chosen
      rcases List.mem_cons.mp located with eq | eq
      · exact eq ▸ picked
      · exact (no (List.mem_singleton.mp eq ▸ picked)).elim
    · simpa [bits] using chosen
  simpa [onePerPair_card] using Finset.card_le_card sub

end CanonicalResidual.GuardSupport

#print axioms CanonicalResidual.GuardSupport.explicit_family_lower
