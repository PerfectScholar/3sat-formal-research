import ResidualUnitBankAdaptiveSharedGateBinaryCellsRun

/-! After pinning a cut, pool all binary rows from the original formula and the
previous background. A refutation yields a new binary clause on the cut. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryRelaxation

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_outside bits_complete forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile regions tabulate valueAt value_tabulate)
open SharedDenials (Report restrictAt rebuild)

set_option maxHeartbeats 750000

abbrev Record := BinaryCells.Record
abbrev Snapshot := BinaryCells.Snapshot
abbrev records := BinaryCells.records
abbrev select := BinaryCells.select
abbrev record_case := @BinaryCells.record_case
abbrev selected_iff := @BinaryCells.selected_iff

def core (q : Query) (b : Bits) : CNF Nat := CrossDenials.smallRows (restrictAt q b)

theorem core_width (q : Query) (b : Bits) : ∀ c ∈ core q b,c.length ≤ 2 :=
  fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2

private theorem restrict_subset {f g : CNF Nat} (included : f ⊆ g) (v : Nat) (b : Bool) :
    f.restrict v b ⊆ g.restrict v b := by
  intro c hc
  obtain ⟨src,listed,absent,eq⟩ := CNF.mem_restrict.mp hc
  exact CNF.mem_restrict.mpr ⟨src,included listed,absent,eq⟩

theorem core_subset {f g : CNF Nat} (included : f ⊆ g) (p : Pins) (b : Bits) :
    core (f,p) b ⊆ core (g,p) b := by
  intro c hc
  obtain ⟨kept,small⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨restrict_subset (restrict_subset included p.1 b.1) p.2 b.2 kept,small⟩

def reply (q : Query) (b : Bits) : Option Bool :=
  if TwoSAT.solve (core q b) then none else some false

def learned (q : Query) : CNF Nat := PairPart.emit q.2 (tabulate (reply q))

theorem reply_refutes (q : Query) (b : Bits) :
    reply q b = some false ↔ ¬ (core q b).Satisfiable := by
  have exactSolve := (TwoSAT.solve_eq_true_iff (core q b)).trans (and_iff_right (core_width q b))
  rw [← exactSolve,reply]
  cases TwoSAT.solve (core q b) <;> decide

theorem reply_monotone {f g : CNF Nat} (included : f ⊆ g) (p : Pins) (b : Bits)
    (no : reply (f,p) b = some false) : reply (g,p) b = some false := by
  apply (reply_refutes ..).mpr
  rintro ⟨a,model⟩
  apply (reply_refutes ..).mp no
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  exact (CNF.eval_eq_true_iff ..).mp model c (core_subset included p b hc)

theorem learned_sound {q : Query} {a : Nat → Bool} (model : q.1.eval a = true) : (learned q).eval a = true := by
  apply (PairPart.emit_eval ..).mpr
  rw [value_tabulate]
  intro conflict
  apply (reply_refutes ..).mp conflict
  have restricted : (restrictAt q (a q.2.1,a q.2.2)).eval a = true := by
    rw [restrictAt,CNF.eval_restrict,CNF.eval_restrict,Function.update_eq_self,Function.update_eq_self]
    exact model
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
    (CNF.eval_eq_true_iff ..).mp restricted c (List.mem_filter.mp hc).1⟩

def additions (f : CNF Nat) (s : Snapshot) : CNF Nat :=
  let pooled := f ++ s.1
  s.2.flatMap fun r => learned (pooled,r.1)

def grow (f : CNF Nat) (s : Snapshot) : Snapshot := ((s.1 ++ additions f s).dedup,s.2)

def snapshot (f : CNF Nat) : Snapshot := grow f (BinaryCells.snapshot f)

theorem background_includes (f : CNF Nat) : (BinaryCells.snapshot f).1 ⊆ (snapshot f).1 :=
  fun _ hc => List.mem_dedup.mpr (List.mem_append_left _ hc)

theorem background_width (f : CNF Nat) : ∀ c ∈ (snapshot f).1,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with previous | extra
  · exact BinaryCells.background_width f _ c previous
  · obtain ⟨item,_,fromCut⟩ := List.mem_flatMap.mp extra
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp fromCut
    exact le_rfl

theorem background_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (snapshot f).1.eval a = true := by
  have prior := BinaryCells.background_entails model
  have joint : (f ++ (BinaryCells.snapshot f).1).eval a = true := by
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨model,prior⟩
  change CNF.eval a (((BinaryCells.snapshot f).1 ++ additions f (BinaryCells.snapshot f)).dedup) = true
  rw [WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  refine ⟨prior,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  obtain ⟨r,_,learnedThere⟩ := List.mem_flatMap.mp hc
  exact (CNF.eval_eq_true_iff ..).mp (learned_sound (q := (f ++ (BinaryCells.snapshot f).1,r.1)) joint) c learnedThere

theorem mask_admits {q : Query} (width : ∀ c ∈ q.1,c.length ≤ 2) (b : Bits) :
    valueAt b (CrossDenials.mask q) ≠ some false ↔ BinaryTorsoPath.TwoCut.admits q b := by
  have bounded : ∀ c ∈ BinaryTorsoPath.TwoCut.withBits q b,c.length ≤ 2 := by
    intro c hc
    simp only [BinaryTorsoPath.TwoCut.withBits,List.mem_cons] at hc
    rcases hc with rfl | rfl | rest
    · exact Nat.le_succ 1
    · exact Nat.le_succ 1
    · exact width c rest
  have exactSolve := ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right bounded)).trans
    (BinaryTorsoPath.TwoCut.withBits_exact q b)
  rw [CrossDenials.mask_cell,CrossDenials.binaryCell,← exactSolve]
  cases TwoSAT.solve (BinaryTorsoPath.TwoCut.withBits q b) <;> decide

theorem mask_allows_prior (f : CNF Nat) (p : Pins) (b : Bits)
    (allowed : valueAt b (CrossDenials.mask ((snapshot f).1,p)) ≠ some false) :
    valueAt b (CrossDenials.mask ((BinaryCells.snapshot f).1,p)) ≠ some false := by
  obtain ⟨a,works,left,right⟩ := (mask_admits (background_width f) b).mp allowed
  apply (mask_admits (BinaryCells.background_width f _) b).mpr
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,left,right⟩
  intro c hc
  exact (CNF.eval_eq_true_iff ..).mp works c (background_includes f hc)

theorem mask_respects_reply {f : CNF Nat} {r : Record} (listed : r ∈ records f) (b : Bits)
    (no : reply (f ++ (BinaryCells.snapshot f).1,r.1) b = some false) :
    valueAt b (CrossDenials.mask ((snapshot f).1,r.1)) = some false := by
  apply not_ne_iff.mp
  intro allowed
  obtain ⟨a,works,left,right⟩ := (mask_admits (background_width f) b).mp allowed
  have learnt : (learned (f ++ (BinaryCells.snapshot f).1,r.1)).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have seen : c ∈ (snapshot f).1 := List.mem_dedup.mpr
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,listed,hc⟩))
    exact (CNF.eval_eq_true_iff ..).mp works c seen
  have permits := (PairPart.emit_eval ..).mp learnt
  change a r.1.1 = b.1 at left
  change a r.1.2 = b.2 at right
  rw [left,right,Prod.eta,value_tabulate] at permits
  exact permits no

theorem retains_selection {f : CNF Nat} {r : Record} (listed : r ∈ records f) {s : Names}
    (before : s ∈ (select (BinaryCells.snapshot f).1 r).2) : s ∈ (select (snapshot f).1 r).2 := by
  obtain ⟨area,earlier⟩ := (BinaryCells.selected_iff listed _ s).mp before
  refine (BinaryCells.selected_iff listed _ s).mpr ⟨area,List.all_eq_true.mpr ?_⟩
  intro b hb
  by_cases denied : valueAt b (CrossDenials.mask ((snapshot f).1,r.1)) = some false
  · simp [denied]
  · have oldAllowed := mask_allows_prior f r.1 b denied
    have chosen := List.all_eq_true.mp earlier b hb
    change (if valueAt b (CrossDenials.mask ((BinaryCells.snapshot f).1,r.1)) == some false then true else _) = true at chosen
    simpa only [beq_iff_eq,denied,oldAllowed,ite_false] using chosen

private theorem retained_boundary {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat) :
    ∀ v ∈ (PairPart.emit r.1 (select base r).1).vars,v ∉ (select base r).2.flatten := by
  intro v visible gone
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp visible
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp gone
  obtain ⟨offL,offR,_,_,_⟩ := PairPart.region_geometry ((BinaryCells.selected_iff listed base s).mp hs).1
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  exact hb.elim (fun eq => offL (eq.1 ▸ hv)) (fun eq => offR (eq.1 ▸ hv))

theorem rebuild_exact {f : CNF Nat} {r : Record} (listed : r ∈ records f) (a : Nat → Bool) :
    (rebuild (f,r.1) (select (snapshot f).1 r)).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (select (snapshot f).1 r).2.flatten,b v = a v) ∧ f.eval b = true := by
  let base := (snapshot f).1
  let chosen := select base r
  let gate := PairPart.emit r.1 chosen.1
  have entailed {w : Nat → Bool} (model : f.eval w = true) : gate.eval w = true :=
    (CrossDenials.mask_exact (q := (base,r.1)) (background_width f) w).mpr ⟨w,background_entails model,rfl,rfl⟩
  have keep : ∀ v ∈ gate.vars,v ∉ chosen.2.flatten := retained_boundary listed base
  rw [rebuild,WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  change ((outsideRows f chosen.2.flatten).eval a = true ∧ gate.eval a = true) ↔ _
  constructor
  · rintro ⟨frame,allowed⟩
    exact SharedDenials.conditional_batch (fun _ used => BinaryCells.selected_extends listed base used) keep allowed frame
  · rintro ⟨b,agree,works⟩
    have agreeOutside (v : Nat) (hv : v ∈ (outsideRows f chosen.2.flatten).vars) : b v = a v := by
      obtain ⟨c,hc,p,hl⟩ := CNF.mem_vars.mp hv
      exact agree v ((mem_outside.mp hc).2 (v,p) hl)
    have frame : (outsideRows f chosen.2.flatten).eval b = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp works c (mem_outside.mp hc).1
    exact ⟨(CNF.eval_congr agreeOutside).symm.trans frame,
      (CNF.eval_congr (fun v hv => agree v (keep v hv))).symm.trans (entailed works)⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryRelaxation
