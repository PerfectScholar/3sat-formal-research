import ResidualAffinePhaseMaskGramSupport

/-! Adding an exterior witness drops a violated equation and adjusts the
other equations by it. The resulting system is the affine hull of the old
system and the witness, and has strictly fewer equations. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn Board)
open Cofactor (Assignment)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear linear_add)

def residual (p : Eqn × Pins) : Bool := linear p.1.vars (read p.2) + p.1.rhs

private def err (e : Eqn) (a : Assignment) : Bool := linear e.vars a + e.rhs

private theorem err_zero (e : Eqn) (a : Assignment) : err e a = false ↔ e.Holds a := by
  change linear e.vars a + e.rhs = false ↔ linear e.vars a = e.rhs
  generalize linear e.vars a = b
  cases b <;> cases e.rhs <;> decide

private theorem err_one (e : Eqn) (a : Assignment) : err e a = true ↔ ¬ e.Holds a := by
  rw [← err_zero]
  cases err e a <;> decide

def mix (p : Eqn × Eqn) : Eqn := ⟨p.1.vars ++ p.2.vars,p.1.rhs+p.2.rhs⟩

def patch (p : (Pins × Eqn) × Eqn) : Eqn :=
  if residual (p.2,p.1.1) then mix (p.2,p.1.2) else p.2

abbrev Grow := (Names × Equations) × (Pins × Eqn)

def adjoin (p : Grow) : Equations :=
  AffineRows.normalize p.1.1 ((p.1.2.filter (fun e => decide (e ≠ p.2.2))).map (fun e => patch (p.2,e)))

private theorem patch_names {ns : Names} {w : Pins} {pivot e : Eqn}
    (h₁ : e.vars ⊆ ns) (h₂ : pivot.vars ⊆ ns) :
    (patch ((w,pivot),e)).vars ⊆ ns := by
  unfold patch
  split
  · exact List.append_subset.mpr ⟨h₁,h₂⟩
  · exact h₁

theorem adjoin_board (p : Grow) : Board p.1.1 (adjoin p) :=
  fun e he => AffineRows.normalize_board _ _ e he

theorem adjoin_shrinks {p : Grow} (used : p.2.2 ∈ p.1.2) : (adjoin p).length < p.1.2.length := by
  have fewer : (p.1.2.filter (fun e => decide (e ≠ p.2.2))).length < p.1.2.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p.2.2,used,by simp⟩
  exact (AffineRows.normalize_length ..).trans_lt (by simpa only [List.length_map] using fewer)

private theorem mix_err (e f : Eqn) (a : Assignment) : err (mix (e,f)) a = err e a + err f a := by
  simp only [err,mix,linear,List.map_append,List.sum_append]
  ac_rfl

private theorem patch_exact (w : Pins) (pivot e : Eqn) (a : Assignment) :
    (patch ((w,pivot),e)).Holds a ↔ err e a = (err pivot a && err e (read w)) := by
  have rule (x y : Bool) : (x+y = false ↔ x=y) := by cases x <;> cases y <;> decide
  unfold patch residual
  change (if err e (read w) then mix (e,pivot) else e).Holds a ↔ _
  cases h : err e (read w) with
  | false => simp only [Bool.false_eq_true,ite_false,Bool.and_false,err_zero]
  | true => simp only [ite_true,← err_zero,mix_err,rule,Bool.and_true]

private theorem normalize_exact {ns : Names} {F : Equations} (nd : ns.Nodup) (scope : Local ns F)
    (a : Assignment) : (AffineRows.normalize ns F).Holds a ↔ F.Holds a := by
  unfold AffineRows.normalize
  rw [AffineRows.trim_eval]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  exact forall₂_congr (fun e he => AffineRows.canonical_eval e nd (scope e he) a)

private theorem adjoin_exact {ns : Names} {F : Equations} {w : Pins} {pivot : Eqn}
    (distinct : ns.Nodup) (scope : Board ns F) (used : pivot ∈ F) (miss : ¬ pivot.Holds (read w))
    (a : Assignment) :
    (adjoin ((ns,F),(w,pivot))).Holds a ↔ ∀ e ∈ F, err e a = (err pivot a && err e (read w)) := by
  have upstream : Local ns ((F.filter (fun e => decide (e ≠ pivot))).map (fun e => patch ((w,pivot),e))) := by
    intro e he
    obtain ⟨r,kept,rfl⟩ := List.mem_map.mp he
    exact patch_names (scope r (List.mem_filter.mp kept).1).subset (scope pivot used).subset
  unfold adjoin
  rw [normalize_exact distinct upstream]
  simp only [AffineSystem.Holds,List.forall_mem_map,List.forall_mem_filter,decide_eq_true_eq,patch_exact]
  refine ⟨fun h e he => ?_,fun h e he _ => h e he⟩
  by_cases eq : e = pivot
  · subst e
    rw [(err_one ..).mpr miss]
    simp
  · exact h e he eq

def twist (a r b : Assignment) : Assignment := fun i => a i+r i+b i

private theorem twist_err (e : Eqn) (a r b : Assignment) :
    err e (twist a r b) = err e a + err e r + err e b := by
  change linear e.vars (fun i => (a i+r i)+b i) + e.rhs = _
  rw [linear_add e.vars (fun i => a i+r i) b,linear_add e.vars a r]
  simp only [err]
  generalize linear e.vars a = x
  generalize linear e.vars r = y
  generalize linear e.vars b = z
  cases x <;> cases y <;> cases z <;> cases e.rhs <;> decide

theorem twist_holds {G : Equations} {a r b : Assignment} (ha : G.Holds a) (hr : G.Holds r) (hb : G.Holds b) :
    G.Holds (twist a r b) := by
  intro e he
  apply (err_zero ..).mp
  rw [twist_err,(err_zero ..).mpr (ha e he),(err_zero ..).mpr (hr e he),(err_zero ..).mpr (hb e he)]
  rfl

private theorem twist_twice (a r b : Assignment) : twist (twist a r b) r b = a := by
  funext v
  unfold twist
  cases a v <;> cases r v <;> cases b v <;> decide

theorem adjoin_keeps {ns : Names} {F : Equations} {w : Pins} {pivot : Eqn}
    (distinct : ns.Nodup) (scope : Board ns F) (used : pivot ∈ F) (miss : ¬ pivot.Holds (read w))
    {a : Assignment} (on : F.Holds a) : (adjoin ((ns,F),(w,pivot))).Holds a := by
  apply (adjoin_exact distinct scope used miss a).mpr
  intro e he
  rw [(err_zero ..).mpr (on e he),(err_zero ..).mpr (on pivot used)]
  simp

theorem adjoin_least {ns : Names} {F G : Equations} {w : Pins} {pivot : Eqn}
    (distinct : ns.Nodup) (scope : Board ns F) (used : pivot ∈ F) (miss : ¬ pivot.Holds (read w))
    {r : Assignment} (ref : F.Holds r) (old : ∀ a, F.Holds a → G.Holds a)
    (point : G.Holds (read w)) {a : Assignment} (on : (adjoin ((ns,F),(w,pivot))).Holds a) :
    G.Holds a := by
  have law := (adjoin_exact distinct scope used miss a).mp on
  cases h : err pivot a with
  | false =>
    apply old a
    intro e he
    exact (err_zero ..).mp (by simpa only [h,Bool.false_and] using law e he)
  | true =>
    have a' : F.Holds (twist a r (read w)) := by
      intro e he
      apply (err_zero ..).mp
      have z := law e he
      rw [twist_err,(err_zero ..).mpr (ref e he),z,h]
      cases err e (read w) <;> decide
    have joined := twist_holds (old _ a') (old _ ref) point
    rwa [twist_twice] at joined

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
