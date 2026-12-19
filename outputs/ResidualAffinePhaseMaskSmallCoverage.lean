import ResidualAffinePhaseMaskQuartetScan

/-! Count surviving assignments relative to an affine background using only ranks of intersections. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered deny deny_exact extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open DenialRank (Entails covered_append covered_prepend rank_volume read_world)
open PairHalf (holds_cons)

def scale (budget rank : Nat) : Nat := 2^(budget-rank)

def mass (budget : Nat) (p : Equations × Equations) : Nat :=
  if XORSAT.solve (p.2 ++ p.1) then scale budget (AffineRelativeBasis.select p.1 p.2).length else 0

theorem mass_exact {s : Finset Nat} {F D : Equations} {budget : Nat}
    (base : Covered s F) (denials : Covered s D) (fits : D.length ≤ budget) :
    mass budget (F,D) * (worlds s F).card = 2^budget * (worlds s (D ++ F)).card := by
  by_cases live : XORSAT.Satisfiable (D ++ F)
  · have yes := (XORSAT.solve_eq_true_iff _).mpr live
    have bound := (AffineRelativeBasis.select_length F D).trans fits
    simp only [mass,yes,ite_true,scale]
    nth_rw 1 [← rank_volume base denials live]
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel bound]
  · have no : XORSAT.solve (D ++ F) ≠ true := fun yes => live ((XORSAT.solve_eq_true_iff _).mp yes)
    have none : worlds s (D ++ F) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      exact fun any => live ((nonempty_worlds (covered_append denials base)).mp any)
    simp [mass,no,none]

abbrev State := (Equations × Equations) × CNF Nat

def remaining (budget : Nat) : Nat → State → Nat
  | 0, (p,_) => mass budget p
  | _+1, (p,[]) => mass budget p
  | fuel+1, (p,c::cs) =>
    if XORSAT.solve (p.2 ++ p.1) then
      remaining budget fuel (p,cs) - remaining budget fuel ((p.1,deny c ++ p.2),cs)
    else 0

noncomputable def survivors (s : Finset Nat) (F D : Equations) (f : CNF Nat) : Finset (Bits s) := by
  classical exact (worlds s (D ++ F)).filter fun a => f.eval (extend s a) = true

theorem remaining_exact {s : Finset Nat} {F D : Equations} {f : CNF Nat} {budget fuel : Nat}
    (base : Covered s F) (used : Covered s D) (rows : ∀ c ∈ f, Covered s (deny c))
    (fits : f.length ≤ fuel) (rankBound : D.length + (f.map List.length).sum ≤ budget) :
    remaining budget fuel ((F,D),f) * (worlds s F).card = 2^budget * (survivors s F D f).card := by
  classical
  induction fuel generalizing D f with
  | zero =>
    have none := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst f
    simpa [remaining,survivors,CNF.eval_nil] using mass_exact base used (by simpa using rankBound)
  | succ fuel ih =>
    cases f with
    | nil =>
      simpa [remaining,survivors,CNF.eval_nil] using mass_exact base used (by simpa using rankBound)
    | cons c cs =>
      have fitsTail : cs.length ≤ fuel := Nat.le_of_succ_le_succ fits
      have rest (d : Row) (hd : d ∈ cs) := rows d (List.mem_cons_of_mem _ hd)
      have first := rows c List.mem_cons_self
      by_cases live : XORSAT.Satisfiable (D ++ F)
      · have yes := (XORSAT.solve_eq_true_iff _).mpr live
        have lower : D.length + (cs.map List.length).sum ≤ budget := by
          simp only [List.map_cons,List.sum_cons] at rankBound
          omega
        have joined : (deny c ++ D).length + (cs.map List.length).sum ≤ budget := by
          simpa [deny,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rankBound
        have split :
            survivors s F D (c::cs) = survivors s F D cs \ survivors s F (deny c ++ D) cs := by
          ext a
          simp only [survivors,Finset.mem_filter,Finset.mem_sdiff,mem_worlds,holds_append,deny_exact,
            CNF.eval_cons,Bool.and_eq_true,Bool.eq_false_iff]
          tauto
        have part : survivors s F (deny c ++ D) cs ⊆ survivors s F D cs := by
          intro a ha
          simp only [survivors,Finset.mem_filter,mem_worlds,holds_append] at ha ⊢
          exact ⟨⟨ha.1.1.2,ha.1.2⟩,ha.2⟩
        simp only [remaining,yes,ite_true,Nat.sub_mul]
        rw [ih used rest fitsTail lower,ih (covered_append first used) rest fitsTail joined,
          split,Finset.card_sdiff_of_subset part,Nat.mul_sub]
      · have no : XORSAT.solve (D ++ F) ≠ true := fun yes => live ((XORSAT.solve_eq_true_iff _).mp yes)
        have none : survivors s F D (c::cs) = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          intro h
          obtain ⟨a,ha⟩ := h
          exact live ⟨_,mem_worlds.mp (Finset.mem_filter.mp ha).1⟩
        simp [remaining,no,none]

theorem scope_eval {s : Finset Nat} {f : CNF Nat} (uses : ∀ c ∈ f, Covered s (deny c)) (a : Assignment) :
    f.eval (extend s (fun v : ↥s => a v)) = f.eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hv
  have named := uses c hc _ (List.mem_map_of_mem hl) v (by simp [AffineClauseLearning.pin,AffineClauseVolume.opposite])
  simp [extend,named]

def violationMass (cap : Nat) (p : Query × Eqn) : Nat :=
  remaining (3*cap) cap ((AffineWidthTwo.negate p.2 :: p.1.1,[]),p.1.2)

theorem violationMass_zero {F : Equations} {f : CNF Nat} {e : Eqn} {cap : Nat}
    (fits : f.length ≤ cap) (small : ∀ c ∈ f, c.length ≤ 3)
    (live : XORSAT.Satisfiable (AffineWidthTwo.negate e::F)) :
    violationMass cap ((F,f),e) = 0 ↔ Entails F f e := by
  classical
  let s := (XORSAT.labels (e::F ++ f.flatMap deny)).toFinset
  let G := AffineWidthTwo.negate e::F
  obtain ⟨base,names,rows⟩ := DenialRank.scope F f e
  have scope : Covered s G := covered_prepend (e := AffineWidthTwo.negate e) base names
  have capRows (g : CNF Nat) (widths : ∀ c ∈ g, c.length ≤ 3) : (g.map List.length).sum ≤ 3 * g.length := by
    induction g with
    | nil => simp
    | cons c cs ih =>
      have width := widths c List.mem_cons_self
      have tail := ih (fun d hd => widths d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have sizes := capRows f small
  have rankBound : ([] : Equations).length + (f.map List.length).sum ≤ 3*cap :=
    by simpa using sizes.trans (Nat.mul_le_mul_left 3 fits)
  have count := remaining_exact (D := []) scope (by simp [Covered]) rows fits rankBound
  change violationMass cap ((F,f),e) * (worlds s G).card = 2^(3*cap) * (survivors s G [] f).card at count
  have boardPositive := Finset.card_pos.mpr ((nonempty_worlds scope).mpr live)
  have scaledPositive : 2^(3*cap) > 0 := by positivity
  have zero : violationMass cap ((F,f),e) = 0 ↔ (survivors s G [] f).card = 0 := by
    constructor
    · intro h
      rw [h,Nat.zero_mul] at count
      exact (Nat.mul_eq_zero.mp count.symm).resolve_left scaledPositive.ne'
    · intro h
      rw [h,Nat.mul_zero] at count
      exact (Nat.mul_eq_zero.mp count).resolve_right boardPositive.ne'
  rw [zero,Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
  constructor
  · intro empty a on sat
    by_contra missing
    have region : AffineSystem.Holds G a := (holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr missing,on⟩
    have visible : (fun v : ↥s => a v) ∈ survivors s G [] f := by
      refine Finset.mem_filter.mpr ⟨?_,?_⟩
      · simpa only [List.nil_append] using (read_world scope a).mpr region
      · rw [scope_eval (s := s) rows a]
        exact sat
    exact empty ⟨_,visible⟩
  · intro implies any
    obtain ⟨a,ha⟩ := any
    obtain ⟨board,sat⟩ := Finset.mem_filter.mp ha
    have ⟨no,on⟩ := (holds_cons ..).mp (mem_worlds.mp board)
    exact (AffineWidthTwo.negate_exact ..).mp no (implies _ on sat)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage
