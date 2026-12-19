import ResidualUnitBankAdaptiveSharedGateSharedDenialsRun

/-! Combine sound binary clauses learned at different cuts, then project
that common background back to each candidate pair of boundary names. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_outside bits bits_complete specification forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile regions tabulate valueAt value_tabulate withBits)
open SharedDenials (Entry Report prepareEntry entries exclusions passes rebuild)

set_option maxHeartbeats 1900000

abbrev Record := Pins × List Entry × Profile
abbrev Snapshot := CNF Nat × List Record

def pairs (f : CNF Nat) : List Pins :=
  (BinaryTorsoPath.TwoCut.candidates f).filter (fun p => decide (p.1 < p.2))

def record (f : CNF Nat) (p : Pins) : Record :=
  let es := entries (f,p)
  (p,es,exclusions es)

def records (f : CNF Nat) : List Record := (pairs f).map (record f)

def learned (r : Record) : CNF Nat := PairPart.emit r.1 r.2.2

def smallRows (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length ≤ 2)

def background (f : CNF Nat) (rs : List Record) : CNF Nat := (smallRows f ++ rs.flatMap learned).dedup

def snapshot (f : CNF Nat) : Snapshot :=
  let rs := records f
  (background f rs,rs)

theorem record_case {f : CNF Nat} {r : Record} (h : r ∈ records f) :
    r.1 ∈ pairs f ∧ r = record f r.1 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨hp,rfl⟩

theorem pairs_spec {f : CNF Nat} {p : Pins} (h : p ∈ pairs f) :
    p.1 ∈ f.distinctVars ∧ p.2 ∈ f.distinctVars ∧ p.1 < p.2 := by
  obtain ⟨listed,ordered⟩ := List.mem_filter.mp h
  obtain ⟨l,r⟩ := BinaryTorsoPath.TwoCut.mem_candidates.mp listed
  exact ⟨l,r,of_decide_eq_true ordered⟩

theorem background_width (f : CNF Nat) (rs : List Record) : ∀ r ∈ background f rs,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with small | learnt
  · exact of_decide_eq_true (List.mem_filter.mp small).2
  · obtain ⟨item,_,present⟩ := List.mem_flatMap.mp learnt
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp present
    exact le_rfl

theorem background_entails {f : CNF Nat} {rs : List Record} (valid : rs ⊆ records f)
    {a : Nat → Bool} (model : f.eval a = true) : (background f rs).eval a = true := by
  rw [background,WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  constructor
  · exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨item,listed,fromItem⟩ := List.mem_flatMap.mp hr
    obtain ⟨_,eq⟩ := record_case (valid listed)
    have fromCut : (learned item).eval a = true := by
      rw [eq]
      exact SharedDenials.model_passes_guard (q := (f,item.1)) model
    exact (CNF.eval_eq_true_iff ..).mp fromCut r fromItem

def binaryCell (q : Query) (b : Bits) : Option Bool :=
  if TwoSAT.solve (withBits q b) then none else some false

def mask (q : Query) : Profile := tabulate (binaryCell q)

theorem mask_cell (q : Query) (b : Bits) : valueAt b (mask q) = binaryCell q b := by
  rw [mask,value_tabulate]

theorem mask_exact {q : Query} (width : ∀ r ∈ q.1,r.length ≤ 2) (a : Nat → Bool) :
    (PairPart.emit q.2 (mask q)).eval a = true ↔
      ∃ b : Nat → Bool,q.1.eval b = true ∧ b q.2.1 = a q.2.1 ∧ b q.2.2 = a q.2.2 := by
  rw [PairPart.emit_eval,mask_cell,binaryCell]
  have pinned : ∀ r ∈ withBits q (a q.2.1,a q.2.2),r.length ≤ 2 := by
    intro r hr
    simp only [withBits,List.mem_cons] at hr
    rcases hr with rfl | rfl | rest
    · exact Nat.le_succ 1
    · exact Nat.le_succ 1
    · exact width r rest
  have feasible := ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right pinned)).trans
    (BinaryTorsoPath.TwoCut.withBits_exact q (a q.2.1,a q.2.2))
  change _ ↔ BinaryTorsoPath.TwoCut.admits q (a q.2.1,a q.2.2)
  rw [← feasible]
  cases TwoSAT.solve (withBits q (a q.2.1,a q.2.2)) <;> decide

theorem mask_excludes_local (f : CNF Nat) {r : Record} (listed : r ∈ records f) (b : Bits)
    (localNo : valueAt b r.2.2 = some false) : valueAt b (mask ((snapshot f).1,r.1)) = some false := by
  rw [mask_cell,binaryCell]
  cases sat : TwoSAT.solve (withBits ((snapshot f).1,r.1) b) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨a,works,left,right⟩ := (BinaryTorsoPath.TwoCut.withBits_exact ((snapshot f).1,r.1) b).mp
      ((TwoSAT.solve_eq_true_iff _).mp sat).2
    have has : (learned r).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      have atBase : c ∈ (snapshot f).1 := List.mem_dedup.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r,listed,hc⟩))
      exact (CNF.eval_eq_true_iff ..).mp works c atBase
    have allowed := (PairPart.emit_eval ..).mp has
    change a r.1.1 = b.1 at left
    change a r.1.2 = b.2 at right
    rw [left,right,Prod.eta] at allowed
    exact allowed localNo

def select (base : CNF Nat) (r : Record) : Report :=
  let p := mask (base,r.1)
  (p,(r.2.1.filter (passes p)).map Prod.fst)

theorem selected_iff {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat) (s : Names) :
    s ∈ (select base r).2 ↔ s ∈ regions (f,r.1) ∧
      passes (mask (base,r.1)) (prepareEntry (f,r.1) s) = true := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
  constructor
  · intro used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨recorded,ok⟩ := List.mem_filter.mp he
    obtain ⟨inRegion,same⟩ := SharedDenials.entry_case recorded
    exact ⟨inRegion,same ▸ ok⟩
  · rintro ⟨inRegion,ok⟩
    exact List.mem_map.mpr ⟨prepareEntry (f,p) s,List.mem_filter.mpr ⟨List.mem_map_of_mem inRegion,ok⟩,rfl⟩

theorem selected_extends {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat)
    {s : Names} (used : s ∈ (select base r).2) (a : Nat → Bool)
    (allowed : (PairPart.emit r.1 (select base r).1).eval a = true) :
    ∃ b : Nat → Bool,(∀ v ∉ s,b v = a v) ∧ (localRows f s).eval b = true := by
  obtain ⟨inRegion,checked⟩ := (selected_iff listed base s).mp used
  obtain ⟨offL,offR,_,_,scope⟩ := PairPart.region_geometry inRegion
  have apart := (pairs_spec (record_case listed).1).2.2.ne
  have remains : valueAt (a r.1.1,a r.1.2) (mask (base,r.1)) ≠ some false := (PairPart.emit_eval ..).mp allowed
  have cell := List.all_eq_true.mp checked (a r.1.1,a r.1.2) (bits_complete _ _)
  have witness : PairPart.witnesses (SharedDenials.read (prepareEntry (f,r.1) s).2.2 (a r.1.1,a r.1.2))
      (PairPart.sampleBank (prepareEntry (f,r.1) s).2.1 (prepareEntry (f,r.1) s).1) = true := by
    change (if valueAt (a r.1.1,a r.1.2) (mask (base,r.1)) == some false then true else _) = true at cell
    simpa only [beq_iff_eq,remains,ite_false] using cell
  rw [SharedDenials.read_entry] at witness
  exact (TwoTerminal.specification_extends apart offL offR scope a).mp (PairPart.witnesses_sat witness)

private theorem retained_boundary {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat) :
    ∀ v ∈ (PairPart.emit r.1 (select base r).1).vars,v ∉ (select base r).2.flatten := by
  intro v visible gone
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp visible
  obtain ⟨bits,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp gone
  obtain ⟨offL,offR,_,_,_⟩ := PairPart.region_geometry ((selected_iff listed base s).mp hs).1
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  exact hb.elim (fun eq => offL (eq.1 ▸ hv)) (fun eq => offR (eq.1 ▸ hv))

theorem rebuild_exact {f : CNF Nat} {r : Record} (listed : r ∈ records f) (a : Nat → Bool) :
    (rebuild (f,r.1) (select (snapshot f).1 r)).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (select (snapshot f).1 r).2.flatten,b v = a v) ∧ f.eval b = true := by
  let base := (snapshot f).1
  let chosen := select base r
  let gate := PairPart.emit r.1 chosen.1
  have gWidth : ∀ c ∈ base,c.length ≤ 2 := background_width f (records f)
  have entailed {w : Nat → Bool} (model : f.eval w = true) : gate.eval w = true :=
    (mask_exact (q := (base,r.1)) gWidth w).mpr ⟨w,background_entails (fun _ h => h) model,rfl,rfl⟩
  have keep : ∀ v ∈ gate.vars,v ∉ chosen.2.flatten := retained_boundary listed base
  rw [rebuild,WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  change ((outsideRows f chosen.2.flatten).eval a = true ∧ gate.eval a = true) ↔ _
  constructor
  · rintro ⟨frame,allowed⟩
    exact SharedDenials.conditional_batch (fun _ used => selected_extends listed base used) keep allowed frame
  · rintro ⟨b,agree,works⟩
    have agreeOutside (v : Nat) (hv : v ∈ (outsideRows f chosen.2.flatten).vars) : b v = a v := by
      obtain ⟨c,hc,p,hl⟩ := CNF.mem_vars.mp hv
      exact agree v ((mem_outside.mp hc).2 (v,p) hl)
    have frame : (outsideRows f chosen.2.flatten).eval b = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp works c (mem_outside.mp hc).1
    exact ⟨(CNF.eval_congr agreeOutside).symm.trans frame,
      (CNF.eval_congr (fun v hv => agree v (keep v hv))).symm.trans (entailed works)⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials
