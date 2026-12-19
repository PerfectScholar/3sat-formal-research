import ResidualTernaryAffineFanoOnePinNative

/-! The inherited closure stays fixed under one pin. The sharp blocks give a native XOR check. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE (fano)
open PhaseJoin.AffineRows (encEqn encSystem)

theorem trace_stays_on_slice {p : Nat} (hp : p ∈ activeNames) (b : Bool) {cap : Nat}
    (small : cap ≤ 6) (states : Nat → Equations)
    (seedSlice : ∀ a : Assignment, a p = b → (states 0).Holds a)
    (steps : ∀ k, BlockStep cap (states k) (states (k + 1))) (k : Nat) (a : Assignment)
    (pinned : a p = b) : (states k).Holds a := by
  induction k generalizing a with
  | zero => exact seedSlice a pinned
  | succ j ih =>
    intro e used
    rcases steps j e used with old | ⟨t,subset,width,law⟩
    · exact ih a pinned e old
    · exact no_gain_through_six hp b subset (width.trans small)
        (fun x guard => law x (ih x guard)) a pinned

def pinBoard (p : Nat) (b : Bool) : Equations := [⟨[p],b⟩]

theorem pinBoard_exact (p : Nat) (b : Bool) (a : Assignment) :
    (pinBoard p b).Holds a ↔ a p = b := by
  simp [pinBoard,AffineSystem.Holds,AffineEquation.Holds]

theorem pair_close_fixed {p : Nat} (hp : p ∈ activeNames) (b : Bool) :
    close (pinBoard p b,fano) = initial (pinBoard p b) := by
  let g := initial (pinBoard p b)
  let q : Context := (pinBoard p b,fano)
  have exactPin (a : Assignment) : g.Holds a ↔ a p = b :=
    (initial_exact _ a).trans (pinBoard_exact _ _ a)
  have stable : Stable (plan q) g := by
    intro a frame e heard
    obtain ⟨⟨r,s⟩,inPairs,inSummary⟩ := List.mem_flatMap.mp heard
    obtain ⟨hr,hs⟩ := pairs_mem.mp inPairs
    have source : ([r,s] : Form) ⊆ fano := by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact hr
      · exact hs
    apply no_gain_through_six hp b source (show 2 ≤ 6 from by decide) _ a ((exactPin a).mp frame)
    intro x guard fits
    exact pairSummary_preserves (plan q).1 (g,(r,s)) ((exactPin x).mpr guard)
      ((CNF.eval_eq_true_iff ..).mp fits r (by simp))
      ((CNF.eval_eq_true_iff ..).mp fits s (by simp)) e inSummary
  change (advance (plan q))^[_] g = g
  exact Function.iterate_fixed ((advance_fixed_iff _ _).mpr stable) _

private abbrev N := encNat
private abbrev B := encBool
private abbrev NS := encList N
private abbrev Q := encPair (encPair N B) N

def sharpBoard (q : (Nat × Bool) × Nat) : Equations :=
  let ((p,b),v) := q
  let w := mate p v
  [⟨[v],!b⟩,⟨[w],!b⟩,⟨[v,w],true⟩]

theorem sharpBoard_sound {p v : Nat} (hp : p ∈ activeNames) (b : Bool)
    (hv : v ∈ activeNames) (different : p ≠ v) (a : Assignment) (guard : a p = b)
    (left : (forceBlock p b v).eval a = true) (right : (forceBlock p b (mate p v)).eval a = true)
    (balanced : (balancedBlock p b).eval a = true) : (sharpBoard ((p,b),v)).Holds a := by
  obtain ⟨hm,differentMate⟩ := mate_is_free hp hv different
  have bitV := forceBlock_unit hp b hv different a guard left
  have bitM := forceBlock_unit hp b hm differentMate a guard right
  have diff := balancedBlock_opposite hp b hv different a guard balanced
  have trueIffNotEqual (x y : Bool) : x + y = true ↔ x ≠ y := by cases x <;> cases y <;> decide
  simp only [sharpBoard,AffineSystem.Holds,List.forall_mem_cons,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact ⟨bitV,bitM,(trueIffNotEqual _ _).mpr diff,List.forall_mem_nil _⟩

theorem sharpBoard_reject (q : (Nat × Bool) × Nat) : XORSAT.solve (sharpBoard q) = false := by
  rcases q with ⟨⟨p,b⟩,v⟩
  apply Bool.eq_false_iff.mpr
  rintro accepted
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp accepted
  have hv := model ⟨[v],!b⟩ (by simp [sharpBoard])
  have hw := model ⟨[mate p v],!b⟩ (by simp [sharpBoard])
  have diff := model ⟨[v,mate p v],true⟩ (by simp [sharpBoard])
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hv hw diff
  rw [hv,hw] at diff
  cases b <;> contradiction

theorem sharpBoard_poly : ComputableInPolyTime sharpBoard Q encSystem := by
  let guard := fst (encPair N B) N
  let v := snd (encPair N B) N
  let w := mate_poly.comp (guard.fst'.prod v)
  let opposite := bool_not.comp guard.snd'
  have mk : ComputableInPolyTime (fun q : Names × Bool => AffineEquation.mk q.1 q.2)
      (encPair NS B) encEqn := by fun_prop
  let single := fun {f : (Nat × Bool) × Nat → Nat} (input : ComputableInPolyTime f Q N) =>
    cons' input (const ([] : Names))
  let unitV := mk.comp ((single v).prod opposite)
  let unitW := mk.comp ((single w).prod opposite)
  let line := mk.comp ((cons' v (single w)).prod (const true))
  exact cons' unitV (cons' unitW (cons' line (const ([] : Equations))))

theorem checkSharpBoard_poly :
    ComputableInPolyTime (fun q => XORSAT.solve (sharpBoard q)) Q B :=
  XORSAT.computableInPolyTime_solve.comp sharpBoard_poly

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin
