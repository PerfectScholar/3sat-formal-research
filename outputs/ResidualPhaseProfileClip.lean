import ResidualPhaseProfiles
import ResidualTernaryTableNative

/-! Executable preprocessing for explicit component-table types. -/
namespace CanonicalResidual.PhaseProfiles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def occurrences {T : Type} [DecidableEq T] (xs : List T) (t : T) : List T :=
  xs.filter fun x => decide (x = t)

def clipTypes {T : Type} [DecidableEq T] (limit : Nat) (xs : List T) : List T :=
  xs.dedup.flatMap fun t => (occurrences xs t).take limit

private theorem clipOccurrences {T : Type} [DecidableEq T] (xs : List T) (limit : Nat) (t : T) :
    (occurrences (clipTypes limit xs) t).length = min limit (occurrences xs t).length := by
  have line (u : T) : occurrences ((occurrences xs u).take limit) t =
      if u = t then (occurrences xs t).take limit else [] := by
    by_cases eq : u = t
    · subst u
      rw [ite_eq_left rfl,occurrences]
      apply List.filter_eq_self.mpr
      intro x hx
      exact (List.mem_filter.mp (List.take_subset _ _ hx)).2
    · rw [ite_eq_right eq,occurrences]
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have xu := of_decide_eq_true (List.mem_filter.mp (List.take_subset _ _ hx)).2
      have bad : x ≠ t := fun xt => eq (xu.symm.trans xt)
      simp [bad]
  have count (ts : List T) (unique : ts.Nodup) :
      (occurrences (ts.flatMap fun u => (occurrences xs u).take limit) t).length =
      if t ∈ ts then min limit (occurrences xs t).length else 0 := by
    induction ts with
    | nil => simp [occurrences]
    | cons u rest ih =>
      obtain ⟨notRest,distinct⟩ := List.nodup_cons.mp unique
      change (occurrences (((occurrences xs u).take limit) ++
        (rest.flatMap fun v => (occurrences xs v).take limit)) t).length = _
      have split : occurrences (((occurrences xs u).take limit) ++
          (rest.flatMap fun v => (occurrences xs v).take limit)) t =
          occurrences ((occurrences xs u).take limit) t ++
          occurrences (rest.flatMap fun v => (occurrences xs v).take limit) t :=
        List.filter_append _ _
      rw [split,List.length_append,line,ih distinct]
      by_cases eq : u = t
      · subst u; simp [notRest]
      · simp [eq,Ne.symm eq]
  unfold clipTypes
  rw [count _ (List.nodup_dedup _)]
  simp only [List.mem_dedup]
  by_cases yes : t ∈ xs
  · simp [yes]
  · have empty : occurrences xs t = [] := List.filter_eq_nil_iff.mpr fun x hx => by
        have notSame : x ≠ t := fun h => yes (h ▸ hx)
        simp [notSame]
    simp [yes,empty]

private theorem fiberLength {T : Type} [DecidableEq T] (xs : List T) (t : T) :
    (typeBlocks (fun i : Fin xs.length => xs[i]) t).card = (occurrences xs t).length := by
  have all : (List.finRange xs.length).toFinset = (Finset.univ : Finset (Fin xs.length)) := by
    ext i
    simp
  let p (i : Fin xs.length) := decide (xs[i] = t)
  have unique : ((List.finRange xs.length).filter p).Nodup := (List.nodup_finRange _).filter _
  have count : (typeBlocks (fun i : Fin xs.length => xs[i]) t).card =
      ((List.finRange xs.length).filter p).length := by
    rw [typeBlocks,← all,← List.toFinset_card_of_nodup unique]
    simp [p]
  rw [count]
  have ordered : (List.finRange xs.length).map (fun i : Fin xs.length => xs[i]) = xs :=
    List.map_get_finRange xs
  have filtered : occurrences xs t =
      ((List.finRange xs.length).filter p).map (fun i : Fin xs.length => xs[i]) := by
    calc
      occurrences xs t = ((List.finRange xs.length).map (fun i : Fin xs.length => xs[i])).filter
          (fun v => decide (v = t)) :=
        congrArg (List.filter fun v => decide (v = t)) ordered.symm
      _ = _ := by rw [List.filter_map]; rfl
  rw [filtered,List.length_map]

theorem clipTypes_size {T : Type} [DecidableEq T] (xs : List T) (limit : Nat) :
    (clipTypes limit xs).length ≤ xs.dedup.length * limit := by
  unfold clipTypes
  induction xs.dedup with
  | nil => simp
  | cons t ts rest =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have bound : ((occurrences xs t).take limit).length ≤ limit := by simp
    omega

theorem clipTypes_constant_size {T : Type} [DecidableEq T] [Fintype T] (xs : List T) (limit : Nat) :
    (clipTypes limit xs).length ≤ Fintype.card T * limit :=
  (clipTypes_size xs limit).trans (Nat.mul_le_mul_right _ (List.Nodup.length_le_card (List.nodup_dedup _)))

abbrev WidthRepresentable {X : Type} (w : Nat) (relation : (X → Bool) → Prop) : Prop :=
  ∃ g : CNF X, (∀ r ∈ g, r.length ≤ w) ∧ ∀ a, g.eval a = true ↔ relation a

theorem clipTypes_exact {T J P : Type} [DecidableEq T] [Fintype J] (xs : List T)
    (accept : T → P → (J → Bool) → Prop) (w : Nat) :
    let reduced := clipTypes (2 ^ Fintype.card J) xs
    WidthRepresentable w (Models (fun i : Fin xs.length => xs[i]) accept) ↔
      WidthRepresentable w (Models (fun i : Fin reduced.length => reduced[i]) accept) := by
  dsimp only
  apply width_iff_clipped_types
  intro t
  rw [fiberLength,fiberLength,clipOccurrences,← min_assoc,min_self]

theorem clipTypes_exact_phase {T J P : Type} [DecidableEq T] [Fintype J] [Fintype P] [Nonempty P]
    (xs : List T) (accept : T → P → (J → Bool) → Prop) (w : Nat) :
    let reduced := clipTypes (Fintype.card P) xs
    WidthRepresentable w (Models (fun i : Fin xs.length => xs[i]) accept) ↔
      WidthRepresentable w (Models (fun i : Fin reduced.length => reduced[i]) accept) := by
  dsimp only
  apply width_iff_clipped_phases
  intro t
  rw [fiberLength,fiberLength,clipOccurrences,← min_assoc,min_self]

abbrev FourPhaseTable (k : Nat) := Fin 4 → (Fin k → Bool) → Bool

theorem fourPhaseTable_count (k : Nat) : Fintype.card (FourPhaseTable k) = 2 ^ (4 * 2 ^ k) := by
  simp [FourPhaseTable,pow_mul,Nat.mul_comm]

theorem clipTypes_poly (limit : Nat) :
    ComputableInPolyTime (clipTypes (T := Nat) limit) (encList encNat) (encList encNat) := by
  let xs := encList encNat
  let ctx := encPair xs encNat
  have equality : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => decide (p.2 = p.1.2))
      (encPair ctx encNat) encBool := decide_eq' (snd ctx encNat) (fst ctx encNat).snd'
  have members : ComputableInPolyTime (fun p : List Nat × Nat => occurrences p.1 p.2) ctx xs := by
    unfold occurrences
    exact filterWithInput (encIn := ctx) (encA := encNat)
      (test := fun (p : List Nat × Nat) (x : Nat) => decide (x = p.2)) (fst xs encNat) equality
  have keep := (takeUnary encNat).comp (members.prod (const (encOut := encUnary) limit))
  exact flatMapWithInput (f := fun names t => (occurrences names t).take limit)
    (AutarkyProfile.dedup_poly encNat) keep

end CanonicalResidual.PhaseProfiles

#print axioms CanonicalResidual.PhaseProfiles.clipTypes_exact
#print axioms CanonicalResidual.PhaseProfiles.clipTypes_exact_phase
#print axioms CanonicalResidual.PhaseProfiles.clipTypes_poly
