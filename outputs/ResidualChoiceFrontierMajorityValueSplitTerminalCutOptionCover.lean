import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionPreparation

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options

open Merge (Edges)

def Covers (cs : Clauses) (cover : Edges) : Prop :=
  ∀ c ∈ cs, c.1 ∈ cover ∨ c.2 ∈ cover

def without (e : Link) (cs : Clauses) : Clauses :=
  cs.filter fun c => c.1 != e && c.2 != e

theorem without_exact {e : Link} {cs : Clauses} {c : Clause} :
    c ∈ without e cs ↔ c ∈ cs ∧ c.1 ≠ e ∧ c.2 ≠ e := by
  simp only [without,List.mem_filter,Bool.and_eq_true,bne_iff_ne]

def fallback : Clause := ((0,0),(0,0))

/-- A nonempty residual forces at least one option of its first row into a cover. -/
def findCover : Nat → Clauses → Option Edges
  | 0, cs => if cs.isEmpty then some [] else none
  | cap+1, cs =>
    if cs.isEmpty then some [] else
      let c := cs.headD fallback
      ((findCover cap (without c.1 cs)).map (c.1 :: ·)).or
        ((findCover cap (without c.2 cs)).map (c.2 :: ·))

private theorem cover_add {cs : Clauses} {e : Link} {xs : Edges} (safe : Covers (without e cs) xs) :
    Covers cs (e :: xs) := by
  intro c used
  by_cases hi : c.1 = e
  · exact .inl (List.mem_cons.mpr (.inl hi))
  · by_cases lo : c.2 = e
    · exact .inr (List.mem_cons.mpr (.inl lo))
    · exact (safe c (without_exact.mpr ⟨used,hi,lo⟩)).imp
        (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem findCover_sound {cap : Nat} {cs : Clauses} {cover : Edges}
    (hit : findCover cap cs = some cover) : Covers cs cover ∧ cover.length ≤ cap := by
  induction cap generalizing cs cover with
  | zero =>
    cases cs with
    | nil =>
      have eq : [] = cover := Option.some.inj hit
      subst cover
      exact ⟨fun _ h => (List.not_mem_nil h).elim,Nat.le_refl 0⟩
    | cons c tail => simp [findCover] at hit
  | succ cap ih =>
    cases cs with
    | nil =>
      have eq : [] = cover := Option.some.inj hit
      subst cover
      exact ⟨fun _ h => (List.not_mem_nil h).elim,Nat.zero_le _⟩
    | cons c tail =>
      cases left : findCover cap (without c.1 (c :: tail)) with
      | none =>
        cases right : findCover cap (without c.2 (c :: tail)) with
        | none => simp [findCover,left,right] at hit
        | some xs =>
          have eq : c.2 :: xs = cover := by simpa [findCover,left,right] using hit
          subst cover
          obtain ⟨known,small⟩ := ih right
          exact ⟨cover_add known,Nat.succ_le_succ small⟩
      | some xs =>
        have eq : c.1 :: xs = cover := by
          simpa [findCover,left,Option.or] using hit
        subst cover
        obtain ⟨known,small⟩ := ih left
        exact ⟨cover_add known,Nat.succ_le_succ small⟩

private theorem cover_without {cs : Clauses} {e : Link} {cover : Edges}
    (known : Covers cs cover) : Covers (without e cs) (cover.erase e) := by
  intro r used
  obtain ⟨hc,hi,lo⟩ := without_exact.mp used
  exact (known r hc).imp (List.mem_erase_of_ne hi).mpr (List.mem_erase_of_ne lo).mpr

theorem findCover_complete {cap : Nat} {cs : Clauses} {cover : Edges}
    (known : Covers cs cover) (small : cover.length ≤ cap) : ∃ found,findCover cap cs = some found := by
  induction cap generalizing cs cover with
  | zero =>
    cases cs with
    | nil => exact ⟨[],rfl⟩
    | cons c tail =>
      have empty : cover = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
      rw [empty] at known
      exact ((known c List.mem_cons_self).elim List.not_mem_nil List.not_mem_nil).elim
  | succ cap ih =>
    cases cs with
    | nil => exact ⟨[],rfl⟩
    | cons c tail =>
      have showBranch (e : Link) (used : e ∈ cover) : ∃ rest,findCover cap (without e (c::tail)) = some rest := by
        have shrunk := List.length_erase_of_mem used
        exact ih (cover_without known) (by omega)
      rcases known c List.mem_cons_self with left | right
      · obtain ⟨xs,good⟩ := showBranch c.1 left
        exact ⟨c.1 :: xs,by simp [findCover,good,Option.or]⟩
      · obtain ⟨xs,good⟩ := showBranch c.2 right
        cases first : findCover cap (without c.1 (c::tail)) with
        | none => exact ⟨c.2 :: xs,by simp [findCover,first,good]⟩
        | some ys => exact ⟨c.1 :: ys,by simp [findCover,first,Option.or]⟩

theorem findCover_exact (cap : Nat) (cs : Clauses) :
    (∃ cover,findCover cap cs = some cover) ↔ ∃ cover,Covers cs cover ∧ cover.length ≤ cap := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,findCover_sound h⟩
  · rintro ⟨c,sound,n⟩
    exact findCover_complete sound n

/-- An upper bound counter for the two recursive searches, including the current call. -/
def coverCalls : Nat → Clauses → Nat
  | 0, _ => 1
  | cap+1, cs =>
    if cs.isEmpty then 1 else
      let c := cs.headD fallback
      1 + coverCalls cap (without c.1 cs) + coverCalls cap (without c.2 cs)

theorem coverCalls_bound (cap : Nat) (cs : Clauses) :
    coverCalls cap cs + 1 ≤ 2^(cap+1) := by
  induction cap generalizing cs with
  | zero => simp [coverCalls]
  | succ cap ih =>
    cases cs with
    | nil =>
      simp only [coverCalls,List.isEmpty_nil,ite_true,Nat.pow_succ]
      have growing : 0 < (2 : Nat)^cap := by positivity
      omega
    | cons c tail =>
      have l := ih (without c.1 (c::tail))
      have r := ih (without c.2 (c::tail))
      simp only [coverCalls,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons]
      rw [show cap+1+1 = (cap+1)+1 from rfl,Nat.pow_succ]
      omega

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
