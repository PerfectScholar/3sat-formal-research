import ResidualLinearPacketSyndromeWedgeReadoutPin

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

abbrev Pair := Nat × Nat

set_option maxHeartbeats 2900000
set_option maxRecDepth 14000

def coefficient (v : Nat) (vs : List Nat) : Bool :=
  (vs.map (· == v)).sum

def outside (p : Pair) (vs : List Nat) : List Nat :=
  vs.filter (fun w => w != p.1 && w != p.2)

def names (p : Pair) (vs : List Nat) : List Nat :=
  if coefficient p.1 vs + coefficient p.2 vs then p.2 :: outside p vs else outside p vs

def merge (p : Pair) (b : Bool) (e : Eqn) : Eqn :=
  ⟨names p e.vars, e.rhs + coefficient p.1 e.vars * b⟩

private theorem split_sum (p : Pair) (distinct : p.1 ≠ p.2) (vs : List Nat) (a : Nat → Bool) :
    (vs.map a).sum = ((outside p vs).map a).sum +
      (coefficient p.1 vs * a p.1 + coefficient p.2 vs * a p.2) := by
  rcases p with ⟨x,y⟩
  change x ≠ y at distinct
  induction vs with
  | nil => simp [outside,coefficient]
  | cons w ws ih =>
    by_cases hx : w = x
    · subst w
      simp [outside,coefficient,beq_eq_false_iff_ne.mpr distinct, add_mul] at ih ⊢
      rw [ih]
      ac_rfl
    · by_cases hy : w = y
      · subst w
        simp [outside,coefficient,beq_eq_false_iff_ne.mpr (Ne.symm distinct), add_mul] at ih ⊢
        rw [ih]
        ac_rfl
      · simp [outside,coefficient,hx,hy,beq_eq_false_iff_ne.mpr hx,beq_eq_false_iff_ne.mpr hy, ← Bool.zero_eq_false] at ih ⊢
        rw [ih]
        ac_rfl

private theorem names_sum (p : Pair) (vs : List Nat) (a : Nat → Bool) :
    ((names p vs).map a).sum = ((outside p vs).map a).sum +
      (coefficient p.1 vs + coefficient p.2 vs) * a p.2 := by
  unfold names
  cases coefficient p.1 vs + coefficient p.2 vs <;> simp [add_comm,Bool.zero_eq_false] <;> cases a p.2 <;> rfl

theorem merge_exact (p : Pair) (distinct : p.1 ≠ p.2) (b : Bool) (e : Eqn)
    (a : Nat → Bool) (related : a p.1 + a p.2 = b) :
    (merge p b e).Holds a ↔ e.Holds a := by
  change ((names p e.vars).map a).sum = e.rhs + coefficient p.1 e.vars * b ↔
    (e.vars.map a).sum = e.rhs
  rw [split_sum p distinct e.vars a, names_sum]
  have rearrange (s cx cy ax ay rhs b : Bool) (h : ax + ay = b) :
      s + (cx + cy) * ay = rhs + cx * b ↔ s + (cx * ax + cy * ay) = rhs := by
    subst b
    cases s <;> cases cx <;> cases cy <;> cases ax <;> cases ay <;> cases rhs <;> decide
  exact rearrange _ _ _ _ _ _ _ related

def Safe (F : Equations) (p : Pair) : Prop :=
  p.1 ≠ p.2 ∧ ∀ e ∈ F, (names p e.vars).length ≤ 2

def ready (fp : Equations × Pair) : Bool :=
  (fp.2.1 != fp.2.2) && fp.1.all (fun e => decide ((names fp.2 e.vars).length ≤ 2))

theorem ready_exact (F : Equations) (p : Pair) : ready (F,p) = true ↔ Safe F p := by
  simp [ready,Safe,List.all_eq_true]

private theorem coefficient_mem (v : Nat) (vs : List Nat) (h : vs.Nodup) :
    coefficient v vs = decide (v ∈ vs) := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    rw [List.nodup_cons] at h
    change (w == v) + coefficient v ws = decide (v ∈ w :: ws)
    rw [ih h.2]
    by_cases eq : w = v
    · subst w
      simp [h.1]
      decide
    · simp [beq_eq_false_iff_ne.mpr eq,Ne.symm eq,Bool.zero_eq_false]

private theorem outside_erases (x y : Nat) (vs : List Nat) (h : vs.Nodup) :
    outside (x,y) vs = (vs.erase x).erase y := by
  rw [(h.erase x).erase_eq_filter,h.erase_eq_filter,List.filter_filter]
  simp [outside,Bool.and_comm]

private theorem narrow_wide {x y : Nat} {vs : List Nat} (distinct : x ≠ y) (h : vs.Nodup)
    (wide : 2 < vs.length) (narrow : (names (x,y) vs).length ≤ 2) :
    x ∈ vs ∧ y ∈ vs ∧ vs.length ≤ 4 := by
  have erase_mem : y ∈ vs.erase x ↔ y ∈ vs := by
    rw [h.erase_eq_filter, List.mem_filter]
    simp [distinct.symm]
  unfold names at narrow
  simp only [coefficient_mem _ _ h, outside_erases _ _ _ h] at narrow
  by_cases hx : x ∈ vs <;> by_cases hy : y ∈ vs
  · have hy' := erase_mem.mpr hy
    simp [hx,hy,Bool.zero_eq_false,List.length_erase_of_mem hx,List.length_erase_of_mem hy'] at narrow
    exact ⟨hx,hy,by omega⟩
  · have hy' : y ∉ vs.erase x := fun hm => hy (erase_mem.mp hm)
    simp [hx,hy,Bool.zero_eq_false,List.erase_of_not_mem hy',List.length_erase_of_mem hx] at narrow
    omega
  · simp [hx,hy,Bool.zero_eq_false,List.erase_of_not_mem hx,List.length_erase_of_mem hy] at narrow
    omega
  · simp [hx,hy,show (false : Bool) + false = false by rfl,List.erase_of_not_mem hx,List.erase_of_not_mem hy] at narrow
    omega

theorem safe_swap {F : Equations} {x y : Nat} (h : Safe F (x,y)) : Safe F (y,x) := by
  refine ⟨h.1.symm,fun e he => ?_⟩
  have same : outside (y,x) e.vars = outside (x,y) e.vars := by simp [outside,Bool.and_comm]
  have width := h.2 e he
  dsimp only [names,Prod.snd,Prod.fst] at width ⊢
  rw [same,add_comm (coefficient y e.vars) (coefficient x e.vars)]
  split <;> simp_all

def localPairs (vs : List Nat) : List Pair :=
  if vs.length = 3 then
    let x := vs[0]?.getD 0
    let y := vs[1]?.getD 0
    let z := vs[2]?.getD 0
    [(x,y),(x,z),(y,z)]
  else if vs.length = 4 then
    let x := vs[0]?.getD 0
    let y := vs[1]?.getD 0
    let z := vs[2]?.getD 0
    let w := vs[3]?.getD 0
    [(x,y),(x,z),(x,w),(y,z),(y,w),(z,w)]
  else []

def candidates (F : Equations) : List Pair :=
  ((ReadoutPin.firstWide F).map (fun e => localPairs e.vars)).getD []

theorem candidates_length (F : Equations) : (candidates F).length ≤ 6 := by
  unfold candidates
  cases ReadoutPin.firstWide F <;> simp [localPairs,apply_ite List.length]
  split <;> first | omega | (split <;> omega)

private theorem pair_mem {x y : Nat} {vs : List Nat} (d : x ≠ y)
    (hx : x ∈ vs) (hy : y ∈ vs) (low : 2 < vs.length) (high : vs.length ≤ 4) :
    (x,y) ∈ localPairs vs ∨ (y,x) ∈ localPairs vs := by
  rcases vs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨e,_ | ⟨f,rest⟩⟩⟩⟩⟩
  all_goals simp_all [localPairs, List.mem_cons, Prod.mk.injEq]
  · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | contradiction | simp
  · rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> first | contradiction | simp
  · omega

def choose (F : Equations) : Option Pair :=
  (candidates F).find? (fun p => ready (F,p))

theorem choose_sound {F : Equations} {p : Pair} (seen : choose F = some p) : Safe F p :=
  (ready_exact F p).mp (List.find?_some (p := fun w => ready (F,w)) seen)

theorem choose_complete {F : Equations}
    (simple : ∀ e ∈ F, 2 < e.vars.length → e.vars.Nodup) (wide : ¬ AffineWidthTwo.Narrow F) :
    (choose F).isSome = true ↔ ∃ p, Safe F p := by
  constructor
  · cases selected : choose F with
    | none => simp
    | some p => exact fun _ => ⟨p,choose_sound selected⟩
  · rintro ⟨⟨x,y⟩,safe⟩
    have seen : ReadoutPin.firstWide F ≠ none := by
      intro absent
      apply wide
      intro e he
      have off := List.find?_eq_none.mp absent e he
      simpa using off
    cases hw : ReadoutPin.firstWide F with
    | none => contradiction
    | some e =>
      have w : 2 < e.vars.length :=
        of_decide_eq_true (List.find?_some (p := fun r : Eqn => decide (2 < r.vars.length)) hw)
      have he : e ∈ F := List.mem_of_find?_eq_some hw
      obtain ⟨hx,hy,hi⟩ := narrow_wide safe.1 (simple e he w) w (safe.2 e he)
      have existsCandidate : ∃ p ∈ candidates F, Safe F p := by
        rcases pair_mem safe.1 hx hy w hi with h | h
        · exact ⟨(x,y),by simpa [candidates,hw] using h,safe⟩
        · exact ⟨(y,x),by simpa [candidates,hw] using h,safe_swap safe⟩
      obtain ⟨p,hp,ok⟩ := existsCandidate
      cases h : choose F with
      | none => exact False.elim ((List.find?_eq_none.mp h p hp) ((ready_exact _ _).mpr ok))
      | some a => rfl

theorem packet_choose_complete {q p : AffineClauseVolume.Query} (hp : p ∈ Joint.packets q)
    (wide : ¬ AffineWidthTwo.Narrow p.1) :
    (choose p.1).isSome = true ↔ ∃ pair, Safe p.1 pair :=
  choose_complete (fun _ he h => ReadoutPin.reduced_wide_nodup
    (BinaryReadout.packet_affine_subboard hp he) h) wide

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair
