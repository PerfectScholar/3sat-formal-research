import ResidualUnitBankAdaptiveSharedGateBinaryRelaxationRun

/-! Close the pooled binary refutation rule before checking local extensions.
The original formula and the cut records stay fixed throughout closure. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names outsideRows mem_outside bits bits_complete forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Profile valueAt value_tabulate)
open SharedDenials (rebuild)
open BinaryRelaxation (Record Snapshot records select record_case selected_iff grow additions learned reply)

set_option maxHeartbeats 750000

def catalogue (rs : List Record) : CNF Nat := rs.flatMap fun r => bits.map (forbidden r.1)

theorem catalogue_length (rs : List Record) : (catalogue rs).length = 4 * rs.length := by
  simp [catalogue,List.length_flatMap,List.map_const',List.sum_replicate,bits,Nat.mul_comm]

def rowPool (s : Snapshot) : CNF Nat := s.1 ++ catalogue s.2

def fuel (s : Snapshot) : Nat := 4 * s.2.length

def expand (f : CNF Nat) (s : Snapshot) : Snapshot := ((additions f s ++ s.1).dedup,s.2)

theorem expand_grow_rows (f : CNF Nat) (s : Snapshot) (c : Clause Nat) :
    c ∈ (expand f s).1 ↔ c ∈ (grow f s).1 := by
  simp only [expand,grow,List.mem_dedup,List.mem_append,or_comm]

def close (f : CNF Nat) (s : Snapshot) : Snapshot := (expand f)^[fuel s] s

def snapshot (f : CNF Nat) : Snapshot := close f (BinaryCells.snapshot f)

theorem expand_extensive (f : CNF Nat) (s : Snapshot) : s.1 ⊆ (expand f s).1 :=
  fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h)

theorem grow_monotone (f : CNF Nat) {s t : Snapshot} (same : s.2 = t.2) (included : s.1 ⊆ t.1) :
    (grow f s).1 ⊆ (grow f t).1 := by
  intro c hc
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with old | new
  · exact List.mem_append_left _ (included old)
  · obtain ⟨r,hr,learnt⟩ := List.mem_flatMap.mp new
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp learnt
    have no : reply (f ++ s.1,r.1) b = some false := by
      have denied := beq_iff_eq.mp (List.mem_filter.mp hb).2
      rwa [value_tabulate] at denied
    have joint : f ++ s.1 ⊆ f ++ t.1 := by
      intro row seen
      exact (List.mem_append.mp seen).elim (List.mem_append_left _) (fun old => List.mem_append_right _ (included old))
    have stays := BinaryRelaxation.reply_monotone joint r.1 b no
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,same ▸ hr,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr
        ((value_tabulate _ _).trans stays)⟩)⟩)

private theorem additions_in_catalogue (f : CNF Nat) (s : Snapshot) : additions f s ⊆ catalogue s.2 := by
  intro c hc
  obtain ⟨r,stored,learnt⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp learnt
  exact List.mem_flatMap.mpr ⟨r,stored,List.mem_map_of_mem (List.mem_filter.mp hb).1⟩

private theorem expand_within {seed s : Snapshot} (same : s.2 = seed.2) (bounded : s.1 ⊆ rowPool seed)
    (f : CNF Nat) : (expand f s).1 ⊆ rowPool seed := by
  intro c hc
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with new | old
  · exact List.mem_append_right _ (same ▸ additions_in_catalogue f s new)
  · exact bounded old

theorem rounds_scope (f : CNF Nat) (s : Snapshot) (unique : s.1.Nodup) (k : Nat) :
    let t := (expand f)^[k] s
    t.2 = s.2 ∧ t.1.Nodup ∧ t.1 ⊆ rowPool s := by
  induction k with
  | zero => exact ⟨rfl,unique,fun _ h => List.mem_append_left _ h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1,List.nodup_dedup _,expand_within ih.1 ih.2.2 f⟩

theorem rounds_extensive (f : CNF Nat) (s : Snapshot) (k : Nat) : s.1 ⊆ ((expand f)^[k] s).1 := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hc => expand_extensive f _ (ih hc)

private theorem expand_strict {f : CNF Nat} {s : Snapshot} (unique : s.1.Nodup) (changed : expand f s ≠ s) :
    s.1.length < (expand f s).1.length := by
  have missing : ¬ additions f s ⊆ s.1 := by
    intro covered
    apply changed
    change ((additions f s ++ s.1).dedup,s.2) = s
    rw [covered.dedup_append_right,List.dedup_eq_self.mpr unique]
  change ¬ ∀ c ∈ additions f s,c ∈ s.1 at missing
  push Not at missing
  obtain ⟨c,hc,new⟩ := missing
  have distinct : (c :: s.1).Nodup := List.nodup_cons.mpr ⟨new,unique⟩
  have included : c :: s.1 ⊆ (expand f s).1 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · exact List.mem_dedup.mpr (List.mem_append_left _ hc)
    · exact expand_extensive f s old
  exact distinct.length_le_of_subset included

private theorem fixed_after (f : CNF Nat) (seed : Snapshot) (n : Nat) (s : Snapshot)
    (same : s.2 = seed.2) (unique : s.1.Nodup) (bounded : s.1 ⊆ rowPool seed)
    (room : (rowPool seed).length ≤ s.1.length + n) :
    expand f ((expand f)^[n] s) = (expand f)^[n] s := by
  induction n generalizing s with
  | zero =>
    change expand f s = s
    by_contra differing
    have growth := expand_strict unique differing
    have inside := expand_within same bounded f
    have limit : (expand f s).1.length ≤ (rowPool seed).length :=
      (List.nodup_dedup (additions f s ++ s.1)).length_le_of_subset inside
    omega
  | succ n ih =>
    by_cases settled : expand f s = s
    · rw [Function.iterate_fixed settled]
      exact settled
    · have growth := expand_strict unique settled
      rw [Function.iterate_succ_apply]
      exact ih _ same (List.nodup_dedup _) (expand_within same bounded f) (by omega)

theorem close_fixed (f : CNF Nat) (s : Snapshot) (unique : s.1.Nodup) : expand f (close f s) = close f s := by
  apply fixed_after f s (fuel s) s rfl unique (fun _ h => List.mem_append_left _ h)
  simp [rowPool,catalogue_length,fuel]

theorem close_least (f : CNF Nat) {s t : Snapshot} (same : s.2 = t.2) (included : s.1 ⊆ t.1)
    (fixed : expand f t = t) : (close f s).1 ⊆ t.1 := by
  have each (k : Nat) : ((expand f)^[k] s).2 = t.2 ∧ ((expand f)^[k] s).1 ⊆ t.1 := by
    induction k with
    | zero => exact ⟨same,included⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1,fun c h => fixed ▸ (expand_grow_rows f t c).mpr
        (grow_monotone f ih.1 ih.2 ((expand_grow_rows f _ c).mp h))⟩
  exact (each (fuel s)).2

private theorem grow_sound {f : CNF Nat} {s : Snapshot} {a : Nat → Bool}
    (model : f.eval a = true) (previous : s.1.eval a = true) : (grow f s).1.eval a = true := by
  have joint : (f ++ s.1).eval a = true := by
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨model,previous⟩
  change CNF.eval a (s.1 ++ additions f s).dedup = true
  rw [WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  refine ⟨previous,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  obtain ⟨r,_,learnedThere⟩ := List.mem_flatMap.mp hc
  exact (CNF.eval_eq_true_iff ..).mp (BinaryRelaxation.learned_sound (q := (f ++ s.1,r.1)) joint) c learnedThere

theorem background_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (snapshot f).1.eval a = true := by
  have each (k : Nat) : ((expand f)^[k] (BinaryCells.snapshot f)).1.eval a = true := by
    induction k with
    | zero => exact BinaryCells.background_entails model
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have sound := grow_sound model ih
      exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp sound c ((expand_grow_rows f _ c).mp hc)
  exact each (fuel (BinaryCells.snapshot f))

private theorem seed_unique (f : CNF Nat) : (BinaryCells.snapshot f).1.Nodup :=
  List.nodup_dedup _

theorem snapshot_fixed (f : CNF Nat) : expand f (snapshot f) = snapshot f := close_fixed f _ (seed_unique f)

theorem rounds_shape (f : CNF Nat) (k : Nat) : let b := ((expand f)^[k] (BinaryCells.snapshot f)).1
    b.Nodup ∧ (∀ c ∈ b,c.length ≤ 2) ∧ b.distinctVars ⊆ f.distinctVars := by
  have limits := rounds_scope f (BinaryCells.snapshot f) (seed_unique f) k
  refine ⟨limits.2.1,?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp (limits.2.2 hc) with seed | learnt
    · exact BinaryCells.background_width f _ c seed
    · obtain ⟨r,_,fromCut⟩ := List.mem_flatMap.mp learnt
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp fromCut
      exact le_rfl
  · intro v hv
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    have located {r : Record} (stored : r ∈ records f) {phase : Bits} (used : (v,b) ∈ forbidden r.1 phase) :
        v ∈ f.distinctVars := by
      have pair := CrossDenials.pairs_spec (BinaryCells.record_case stored).1
      simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
      exact used.elim (fun eq => eq.1.symm ▸ pair.1) (fun eq => eq.1.symm ▸ pair.2.1)
    rcases List.mem_append.mp (limits.2.2 hc) with seed | newer
    · rcases List.mem_append.mp (List.mem_dedup.mp seed) with old | learnt
      · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp old).1,b,hl⟩)
      · obtain ⟨r,stored,fromCut⟩ := List.mem_flatMap.mp learnt
        obtain ⟨phase,_,rfl⟩ := List.mem_map.mp fromCut
        exact located stored (phase := phase) hl
    · obtain ⟨r,stored,fromCut⟩ := List.mem_flatMap.mp newer
      obtain ⟨phase,_,rfl⟩ := List.mem_map.mp fromCut
      exact located stored (phase := phase) hl

theorem background_width (f : CNF Nat) : ∀ c ∈ (snapshot f).1,c.length ≤ 2 :=
  (rounds_shape f (fuel (BinaryCells.snapshot f))).2.1

theorem snapshot_excludes_reply {f : CNF Nat} {r : Record} (stored : r ∈ records f) (b : Bits)
    (rejected : reply (f ++ (snapshot f).1,r.1) b = some false) :
    forbidden r.1 b ∈ (snapshot f).1 := by
  have keep : (snapshot f).2 = records f :=
    (rounds_scope f (BinaryCells.snapshot f) (seed_unique f) _).1
  rw [← snapshot_fixed f]
  apply (expand_grow_rows f (snapshot f) _).mpr
  exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,keep.symm ▸ stored,
    List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr
      ((value_tabulate _ _).trans rejected)⟩)⟩))

theorem snapshot_second (f : CNF Nat) : (snapshot f).2 = records f :=
  (rounds_scope f (BinaryCells.snapshot f) (seed_unique f) _).1

private theorem retained_boundary {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat) :
    ∀ v ∈ (PairPart.emit r.1 (select base r).1).vars,v ∉ (select base r).2.flatten := by
  intro v visible gone
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp visible
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp gone
  obtain ⟨offL,offR,_,_,_⟩ := PairPart.region_geometry ((BinaryCells.selected_iff listed base s).mp hs).1
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  exact hb.elim (fun eq => offL (eq.1 ▸ hv)) (fun eq => offR (eq.1 ▸ hv))

theorem rebuild_exact {f : CNF Nat} {r : Record} (stored : r ∈ records f) (a : Nat → Bool) :
    (rebuild (f,r.1) (select (snapshot f).1 r)).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (select (snapshot f).1 r).2.flatten,b v = a v) ∧ f.eval b = true := by
  let base := (snapshot f).1
  let chosen := select base r
  let gate := PairPart.emit r.1 chosen.1
  have entailed {w : Nat → Bool} (model : f.eval w = true) : gate.eval w = true :=
    (CrossDenials.mask_exact (q := (base,r.1)) (background_width f) w).mpr ⟨w,background_entails model,rfl,rfl⟩
  have keep : ∀ v ∈ gate.vars,v ∉ chosen.2.flatten := retained_boundary stored base
  rw [rebuild,WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  change ((outsideRows f chosen.2.flatten).eval a = true ∧ gate.eval a = true) ↔ _
  constructor
  · rintro ⟨frame,allowed⟩
    exact SharedDenials.conditional_batch (fun _ used => BinaryCells.selected_extends stored base used) keep allowed frame
  · rintro ⟨b,agree,works⟩
    have agreeOutside (v : Nat) (hv : v ∈ (outsideRows f chosen.2.flatten).vars) : b v = a v := by
      obtain ⟨c,hc,p,hl⟩ := CNF.mem_vars.mp hv
      exact agree v ((mem_outside.mp hc).2 (v,p) hl)
    have frame : (outsideRows f chosen.2.flatten).eval b = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp works c (mem_outside.mp hc).1
    exact ⟨(CNF.eval_congr agreeOutside).symm.trans frame,
      (CNF.eval_congr (fun v hv => agree v (keep v hv))).symm.trans (entailed works)⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure
