import ResidualSplitPathCatalogFamily
import ResidualWidthThreeProjection

/-! Canonical minimal clause supports expose split links before the occurrence scan. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.Subsumption

open Cslib.Logic.PL
open WidthThreeProjection (subsumes subsumes_exact)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat

def key (l : Lit) : Nat := 2 * l.1 + (if l.2 then 1 else 0)

def precedes (l r : Lit) : Prop := key l ≤ key r

instance (l r : Lit) : Decidable (precedes l r) := inferInstanceAs (Decidable (key l ≤ key r))
local instance : Std.Total precedes := ⟨fun _ _ => Nat.le_total ..⟩
local instance : IsTrans Lit precedes := ⟨fun _ _ _ => Nat.le_trans⟩

theorem key_injective : Function.Injective key := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  cases b <;> cases c <;> simp [key] at h ⊢ <;> omega

def canonical (r : Row) : Row := List.insertionSort precedes r.dedup

theorem canonical_perm_dedup (r : Row) : (canonical r).Perm r.dedup :=
  List.perm_insertionSort _ _

@[simp] theorem mem_canonical {l : Lit} {r : Row} : l ∈ canonical r ↔ l ∈ r :=
  (canonical_perm_dedup r).mem_iff.trans List.mem_dedup

theorem canonical_perm {r : Row} (simple : r.Nodup) : (canonical r).Perm r := by
  simpa only [List.dedup_eq_self.mpr simple] using canonical_perm_dedup r

theorem canonical_eq_iff {r s : Row} : canonical r = canonical s ↔ r ⊆ s ∧ s ⊆ r := by
  constructor
  · intro h
    exact ⟨fun _ hl => mem_canonical.mp (h ▸ mem_canonical.mpr hl),
      fun _ hl => mem_canonical.mp (h.symm ▸ mem_canonical.mpr hl)⟩
  · rintro ⟨rs,sr⟩
    have nodup (t : Row) := (canonical_perm_dedup t).nodup_iff.mpr (List.nodup_dedup t)
    have tie (a b : Lit) (_ : a ∈ canonical r) (_ : b ∈ canonical s)
        (ab : precedes a b) (ba : precedes b a) : a = b :=
      key_injective (Nat.le_antisymm ab ba)
    have same := (List.perm_ext_iff_of_nodup (nodup r) (nodup s)).mpr
      (fun x => mem_canonical.trans (Iff.trans ⟨fun h => rs h,fun h => sr h⟩ mem_canonical.symm))
    exact same.eq_of_pairwise tie (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)

def board (f : CNF Nat) : CNF Nat := (f.map canonical).dedup

def strict (p : Row × Row) : Bool := subsumes p && !subsumes (p.2,p.1)

theorem strict_iff {r s : Row} : strict (r,s) = true ↔ r ⊆ s ∧ ¬s ⊆ r := by
  rw [strict,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr (subsumes_exact (r := r) (s := s)) (not_congr (subsumes_exact (r := s) (s := r)))

def kept (f : CNF Nat) (r : Row) : Bool := !(f.any fun s => strict (s,r))

def clean (f : CNF Nat) : CNF Nat := (board f).filter (kept (board f))

theorem clean_nodup (f : CNF Nat) : (clean f).Nodup :=
  (List.nodup_dedup _).sublist List.filter_sublist

theorem mem_clean {f : CNF Nat} {r : Row} : canonical r ∈ clean f ↔
    (∃ s ∈ f, canonical s = canonical r) ∧ (∀ s ∈ f, s ⊆ r → r ⊆ s) := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [clean,List.mem_filter,board,List.mem_dedup,List.mem_map,kept,neg,List.any_eq_true]
  constructor
  · rintro ⟨copy,minimal⟩
    refine ⟨copy,fun s hs sub => ?_⟩
    by_contra absent
    apply minimal
    refine ⟨canonical s,⟨s,hs,rfl⟩,strict_iff.mpr ⟨?_,?_⟩⟩
    · exact fun _ h => mem_canonical.mpr (sub (mem_canonical.mp h))
    · exact fun h => absent (fun _ hl => mem_canonical.mp (h (mem_canonical.mpr hl)))
  · rintro ⟨copy,minimal⟩
    refine ⟨copy,?_⟩
    rintro ⟨_,⟨s,hs,rfl⟩,bad⟩
    obtain ⟨sub,proper⟩ := strict_iff.mp bad
    apply proper
    have cover := minimal s hs (fun _ hl => mem_canonical.mp (sub (mem_canonical.mpr hl)))
    exact fun _ hl => mem_canonical.mpr (cover (mem_canonical.mp hl))

theorem clean_representative {f : CNF Nat} {q : Row} (hq : q ∈ clean f) :
    ∃ r ∈ f, canonical r = q :=
  List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp hq).1)

private theorem kept_below {f : CNF Nat} {r : Row} (hr : r ∈ board f) :
    ∃ s ∈ clean f, s ⊆ r := by
  have sortedNodup (q : Row) (hq : q ∈ board f) : q.Nodup := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hq)
    exact (canonical_perm_dedup p).nodup_iff.mpr (List.nodup_dedup _)
  suffices all : ∀ n, ∀ q ∈ board f, q.length = n → ∃ s ∈ clean f, s ⊆ q from
    all r.length r hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq size
    cases h : kept (board f) q with
    | true => exact ⟨q,List.mem_filter.mpr ⟨hq,h⟩,fun _ hx => hx⟩
    | false =>
      have witness : ((board f).any fun p => strict (p,q)) = true := by simpa [kept] using h
      obtain ⟨p,hp,check⟩ := List.any_eq_true.mp witness
      obtain ⟨sub,proper⟩ := strict_iff.mp check
      have smaller : p.length < q.length := by
        by_contra! ge
        apply proper
        have same : p.toFinset = q.toFinset := by
          apply Finset.eq_of_subset_of_card_le
          · intro v hv
            exact List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hv))
          · rwa [List.toFinset_card_of_nodup (sortedNodup p hp),
              List.toFinset_card_of_nodup (sortedNodup q hq)]
        exact fun v hv => List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr hv)
      obtain ⟨s,hs,inside⟩ := ih p.length (size ▸ smaller) p hp rfl
      exact ⟨s,hs,fun _ hl => sub (inside hl)⟩

theorem clean_eval (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    have onBoard : canonical r ∈ board f := List.mem_dedup.mpr (List.mem_map_of_mem hr)
    obtain ⟨s,hs,below⟩ := kept_below onBoard
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (model s hs)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,mem_canonical.mp (below hl),yes⟩
  · intro model s hs
    obtain ⟨r,hr,rfl⟩ := clean_representative hs
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (model r hr)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,mem_canonical.mpr hl,yes⟩

/-- Preserve every verdict of the direct entry and retry only an unresolved input. -/
def attempt (f : CNF Nat) : Option Bool :=
  (SplitPath.attempt f).elim (SplitPath.attempt (clean f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (h : SplitPath.attempt f = some b) :
    attempt f = some b := by simp [attempt,h]

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases original : SplitPath.attempt f with
  | some value => exact SplitPath.attempt_sound (by simpa [attempt,original] using h)
  | none =>
    have next : SplitPath.attempt (clean f) = some b := by simpa [attempt,original] using h
    exact (SplitPath.attempt_sound next).trans (exists_congr fun a => by rw [clean_eval])

theorem attempt_of_clean_reject {f : CNF Nat} (h : SplitPath.attempt (clean f) = some false) :
    attempt f = some false := by
  cases original : SplitPath.attempt f with
  | none => simpa [attempt,original] using h
  | some b =>
    cases b with
    | false => exact attempt_extends original
    | true =>
      have originalSat := (SplitPath.attempt_sound original).mp rfl
      have cleanSat : (clean f).Satisfiable := (exists_congr fun a => by rw [clean_eval]).mpr originalSat
      exact Bool.noConfusion ((SplitPath.attempt_sound h).mpr cleanSat)

end CanonicalResidual.SemanticSupport.SplitPath.Subsumption
