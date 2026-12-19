import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotCore

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

open SignedSharing (Form Source)
open Cslib.Logic.PL

set_option maxHeartbeats 1750000

/-- A finite replay used for controls whose names are all below the given bound. -/
def scope (size : Nat) (q : Query) : Bool :=
  Decidable.decide (q.2.1 < size) && Decidable.decide (q.2.2 < size) &&
    (Pivot.names q.1).all (fun v => Decidable.decide (v < size))

theorem scope_exact {size : Nat} {q : Query} (inScope : scope size q = true) :
    q.2.1 < size ∧ q.2.2 < size ∧ ∀ r ∈ q.1,∀ v ∈ Pivot.rowNames r,v < size := by
  simp only [scope,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at inScope
  exact ⟨inScope.1.1,inScope.1.2,fun _ hr _ hv =>
    inScope.2 _ (List.mem_flatMap.mpr ⟨_,hr,hv⟩)⟩

private theorem seed_change_unchanged_on_names {q : Query} {a b : Nat → Bool}
    (hi : a q.2.1 = b q.2.1) (lo : a q.2.2 = b q.2.2)
    (same : ∀ r ∈ q.1,∀ v ∈ Pivot.rowNames r,a v = b v) :
    (seed q).eval a = (seed q).eval b := by
  have direction {a b : Nat → Bool} (hi : a q.2.1 = b q.2.1) (lo : a q.2.2 = b q.2.2)
      (same : ∀ r ∈ q.1,∀ v ∈ Pivot.rowNames r,a v = b v) (h : (seed q).eval a = true) :
      (seed q).eval b = true := by
    obtain ⟨h0,h1,checked⟩ := seed_reads h
    exact seed_admits (hi.symm.trans h0) (lo.symm.trans h1) (fun r hr _ row =>
      (Ports.row_congr (same r hr)).mp (checked r hr _ row))
  exact Bool.eq_iff_iff.mpr ⟨direction hi lo same,direction hi.symm lo.symm
    (fun r hr x hx => (same r hr x hx).symm)⟩

def replayBit (w : List Bool) (x : Nat) : Bool := w.getD x false

private theorem replayBit_word {n : Nat} (a : Nat → Bool) {x : Nat} (within : x < n) :
    replayBit (List.ofFn (fun i : Fin n => a i)) x = a x := by
  rw [replayBit,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using within)]
  simp

def replayGuard (q : Query) (p : Nat) : List Bool → Bool :=
  let base := seed (exterior q p)
  let rows := Pivot.incident q.1 p
  fun w =>
    let a := replayBit w
    !(base.eval a) || ((rows.all (fun r => Ports.rowEval r (Pivot.setBit a p false))) ||
      (rows.all (fun r => Ports.rowEval r (Pivot.setBit a p true))))

def replayEligible (size : Nat) (q : Query) (p : Nat) : Bool :=
  (p != q.2.1 && p != q.2.2) && (words size).all (replayGuard q p)

theorem replay_guard_exact {q : Query} {p : Nat} {w : List Bool} :
    replayGuard q p w = true ↔
      (seed (exterior q p)).eval (replayBit w) = true →
      ∃ v, Source (Pivot.incident q.1 p) (Pivot.setBit (replayBit w) p v) := by
  have rows (b : Bool) :
      ((Pivot.incident q.1 p).all (fun t => Ports.rowEval t (Pivot.setBit (replayBit w) p b))) = true ↔
      Source (Pivot.incident q.1 p) (Pivot.setBit (replayBit w) p b) := by
    rw [List.all_eq_true]
    exact forall_congr' (fun t => forall_congr' (fun _ => Ports.rowEval_exact ..))
  simp only [replayGuard,Bool.or_eq_true,Bool.not_eq_true',rows]
  cases h : (seed (exterior q p)).eval (replayBit w) <;> simp [Bool.exists_bool]

theorem replay_eligible_exact {n : Nat} {q : Query} (inScope : scope n q = true) (p : Nat) :
    replayEligible n q p = eligible q p := by
  apply Bool.eq_iff_iff.mpr
  simp only [replayEligible,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,eligible_exact]
  constructor
  · rintro ⟨⟨other0,other1⟩,passes⟩
    refine ⟨other0,other1,fun a frame => ?_⟩
    obtain ⟨hi,lo,bound⟩ := scope_exact inScope
    let w := List.ofFn (fun x : Fin n => a x)
    have wordIn : w ∈ words n := words_exact.mpr List.length_ofFn
    have same {v : Nat} (inside : v < n) : replayBit w v = a v := replayBit_word a inside
    have seedsEqual : (seed (exterior q p)).eval (replayBit w) = (seed (exterior q p)).eval a :=
      seed_change_unchanged_on_names (same hi) (same lo)
        (fun _ hr _ hx => same (bound _ (List.mem_filter.mp hr).1 _ hx))
    obtain ⟨v,valid⟩ := replay_guard_exact.mp (passes w wordIn) (seedsEqual.trans frame)
    refine ⟨v,fun t ht => (Ports.row_congr ?_).mp (valid t ht)⟩
    intro x hx
    by_cases samePivot : x = p
    · simp [Pivot.setBit,samePivot]
    · simpa [Pivot.setBit,samePivot] using (same (bound t (List.mem_filter.mp ht).1 x hx))
  · rintro ⟨other0,other1,passes⟩
    exact ⟨⟨other0,other1⟩,fun w _ => replay_guard_exact.mpr (passes (replayBit w))⟩

theorem replay_pick_exact {n : Nat} {q : Query} (inScope : scope n q = true) :
    pick q = (candidates q).find? (replayEligible n q) := by
  unfold pick
  have eq : replayEligible n q = eligible q := funext (replay_eligible_exact inScope)
  rw [eq]

def replayKeep (n : Nat) (q : Query) (t : SignedSharing.Triple) : Bool :=
  match Separator.GroundRows.rowReport q.2 t with
  | some _ => true
  | none => (words n).any fun w => (seed q).eval (replayBit w) && !Ports.rowEval t (replayBit w)

theorem replay_keep_exact {n : Nat} {q : Query} (inScope : scope n q = true)
    {t : SignedSharing.Triple} (used : t ∈ q.1) :
    replayKeep n q t = keep q.2 (seed q) t := by
  cases report : Separator.GroundRows.rowReport q.2 t with
  | some f => simp [replayKeep,keep,report]
  | none =>
    apply Bool.eq_iff_iff.mpr
    simp only [replayKeep,keep,report,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,canFail_exact (seed_width q)]
    constructor
    · rintro ⟨w,_,base,failure⟩
      exact ⟨replayBit w,base,fun h => failure ((Ports.rowEval_exact ..).mpr h)⟩
    · rintro ⟨a,model,doesNotHold⟩
      let w := List.ofFn (fun i : Fin n => a i)
      obtain ⟨hi,lo,bound⟩ := scope_exact inScope
      have agree {v : Nat} (within : v < n) : replayBit w v = a v := replayBit_word a within
      have sameFrame := seed_change_unchanged_on_names (q := q) (agree hi) (agree lo)
        (fun r hr v hv => agree (bound r hr v hv))
      exact ⟨w,words_exact.mpr List.length_ofFn,sameFrame.trans model,
        fun h => doesNotHold ((Ports.row_congr (fun v hv => agree (bound t used v hv))).mp
          ((Ports.rowEval_exact ..).mp h))⟩

theorem replay_trim_exact {n : Nat} {q : Query} (inScope : scope n q = true) :
    trim q = (q.1.filter (replayKeep n q),q.2) := by
  apply Prod.ext
  · apply List.filter_congr
    exact fun _ ht => (replay_keep_exact inScope ht).symm
  · rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
