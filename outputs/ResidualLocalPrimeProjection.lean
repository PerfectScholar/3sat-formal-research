import ResidualLocalHornProjectionNative

namespace CanonicalResidual.LocalClauseRepair.PrimeProjection

open Cslib.Logic.PL Cslib.Complexity
open BinaryProjection (Allowed WidthThree family learned learned_exact)
open HornProjection (Plan prepare rawWith raw_exact raw_width)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000
attribute [local irreducible] family BinaryProjection.phaseTables learned PinSummary.ExteriorScope.GuardImplicationTable.build

def Entails (models : (Nat → Bool) → Prop) (r : Clause Nat) : Prop :=
  ∀ a, models a → r.eval a = true

def Prime (models : (Nat → Bool) → Prop) (r : Clause Nat) : Prop :=
  r.Nodup ∧ Entails models r ∧ ∀ c : Clause Nat, c ⊆ r → Entails models c → r ⊆ c

def erase (r : Clause Nat) (l : Literal Nat) : Clause Nat := r.filter (· != l)

def removeIf (tables : List Oracle) (r : Clause Nat) (l : Literal Nat) : Clause Nat :=
  let h := erase r l
  if learned tables h then h else r

def sweep (tables : List Oracle) (names r : Clause Nat) : Clause Nat :=
  names.foldl (removeIf tables) r

def shrink (tables : List Oracle) (r : Clause Nat) : Clause Nat :=
  let unique := r.dedup
  sweep tables unique unique

theorem entails_mono {models : (Nat → Bool) → Prop} {r s : Clause Nat}
    (contained : r ⊆ s) (forced : Entails models r) : Entails models s := by
  intro a valid
  obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp (forced a valid)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,contained used,yes⟩

theorem erase_mem {r : Clause Nat} {l t : Literal Nat} :
    t ∈ erase r l ↔ t ∈ r ∧ t ≠ l := by
  simp [erase,List.mem_filter]

theorem removeIf_sublist (tables : List Oracle) (r : Clause Nat) (l : Literal Nat) :
    (removeIf tables r l).Sublist r := by
  dsimp only [removeIf]
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem sweep_sublist (tables : List Oracle) (names r : Clause Nat) : (sweep tables names r).Sublist r := by
  induction names generalizing r with
  | nil => exact List.Sublist.refl _
  | cons l rest ih =>
    exact (ih (removeIf tables r l)).trans (removeIf_sublist ..)

theorem shrink_sublist (tables : List Oracle) (r : Clause Nat) : (shrink tables r).Sublist r :=
  (sweep_sublist tables r.dedup r.dedup).trans (List.dedup_sublist r)

private theorem removeIf_spec {tables : List Oracle} {models : (Nat → Bool) → Prop}
    (test : ∀ c, learned tables c = true ↔ Entails models c)
    {r : Clause Nat} (forced : Entails models r) (l : Literal Nat) :
    Entails models (removeIf tables r l) ∧
      (l ∈ removeIf tables r l → ¬ Entails models (erase (removeIf tables r l) l)) := by
  by_cases allowed : learned tables (erase r l) = true
  · have exactRow : removeIf tables r l = erase r l := by simp [removeIf,allowed]
    rw [exactRow]
    exact ⟨(test _).mp allowed,fun kept => ((erase_mem.mp kept).2 rfl).elim⟩
  · have unchanged : removeIf tables r l = r := by simp [removeIf,allowed]
    rw [unchanged]
    exact ⟨forced,fun _ proof => allowed ((test _).mpr proof)⟩

theorem sweep_exact {tables : List Oracle} {models : (Nat → Bool) → Prop}
    (test : ∀ c, learned tables c = true ↔ Entails models c)
    (names : Clause Nat) {r : Clause Nat} (forced : Entails models r) :
    Entails models (sweep tables names r) ∧
      ∀ l ∈ names, l ∈ sweep tables names r → ¬ Entails models (erase (sweep tables names r) l) := by
  induction names generalizing r with
  | nil =>
    exact ⟨forced,fun _ h => (List.not_mem_nil h).elim⟩
  | cons l names ih =>
    let next := removeIf tables r l
    have exactStep := removeIf_spec test forced l
    have exactTail := ih exactStep.1
    have sub := (sweep_sublist tables names next).subset
    change Entails models (sweep tables names next) ∧
      ∀ t ∈ l :: names, t ∈ sweep tables names next → ¬ Entails models (erase (sweep tables names next) t)
    refine ⟨exactTail.1,fun t scanned remains => ?_⟩
    rcases List.mem_cons.mp scanned with rfl | later
    · intro implied
      apply exactStep.2 (sub remains)
      exact entails_mono (fun _ hs => erase_mem.mpr ⟨sub (erase_mem.mp hs).1,(erase_mem.mp hs).2⟩) implied
    · exact exactTail.2 t later remains

theorem shrink_prime {tables : List Oracle} {models : (Nat → Bool) → Prop}
    (test : ∀ c, learned tables c = true ↔ Entails models c)
    {r : Clause Nat} (forced : Entails models r) : Prime models (shrink tables r) := by
  have start : Entails models r.dedup :=
    entails_mono (fun _ used => List.mem_dedup.mpr used) forced
  have validated := sweep_exact test r.dedup start
  have unique := (sweep_sublist tables r.dedup r.dedup).nodup (List.nodup_dedup r)
  refine ⟨unique,validated.1,fun c contained proof l seen => ?_⟩
  by_contra missing
  have source := (sweep_sublist tables r.dedup r.dedup).subset seen
  exact validated.2 l source seen (entails_mono
    (fun t ht => erase_mem.mpr ⟨contained ht,fun eq => missing (eq ▸ ht)⟩) proof)

def basisWith (p : Plan) : CNF Nat := (p.2.map (shrink p.1)).dedup

def basis (q : Job) : CNF Nat := basisWith (prepare q)

theorem basis_row {q : Job} {r : Clause Nat} (used : r ∈ basis q) :
    ∃ original ∈ rawWith q (family q), shrink (BinaryProjection.phaseTables q (family q)) original = r :=
  List.mem_map.mp (List.mem_dedup.mp used)

theorem basis_each_prime {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {r : Clause Nat} (used : r ∈ basis q) : Prime (Allowed q) r := by
  obtain ⟨original,listed,rfl⟩ := basis_row used
  have implied : Entails (Allowed q) original :=
    fun a model => (CNF.eval_eq_true_iff ..).mp ((raw_exact q a).mpr model) original listed
  exact shrink_prime (fun c => learned_exact (q := q) three short c) implied

theorem basis_width {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {r : Clause Nat} (used : r ∈ basis q) : r.length ≤ 16 := by
  obtain ⟨original,listed,rfl⟩ := basis_row used
  exact (shrink_sublist ..).length_le.trans (raw_width three short original listed)

theorem basis_names {q : Job} (three : q.2.length = 3) {r : Clause Nat} (hr : r ∈ basis q)
    {l : Literal Nat} (used : l ∈ r) : l.1 ∈ q.1.vars := by
  obtain ⟨original,listed,rfl⟩ := basis_row hr
  exact HornProjection.raw_names three listed ((shrink_sublist ..).subset used)

theorem basis_exact {q : Job} (three : q.2.length = 3) (short : WidthThree q) (a : Nat → Bool) :
    (basis q).eval a = true ↔ Allowed q a := by
  constructor
  · intro valid
    apply (raw_exact q a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r listed
    have selected : shrink (BinaryProjection.phaseTables q (family q)) r ∈ basis q :=
      List.mem_dedup.mpr (List.mem_map_of_mem listed)
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid _ selected)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(shrink_sublist ..).subset hl,yes⟩
  · intro allowed
    exact (CNF.eval_eq_true_iff ..).mpr (fun r used => (basis_each_prime three short used).2.1 a allowed)

end CanonicalResidual.LocalClauseRepair.PrimeProjection
