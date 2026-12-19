import ResidualUnitBankAdaptiveSharedGateCrossDenialsRun

/-! Cache exact binary-cofactor answers alongside unit refutations.
A negative answer is available to every cut, and a positive answer
discharges the originating component's local extension obligation. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryCells

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside bits bits_complete specification forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile regions tabulate valueAt value_tabulate)
open SharedDenials (Entry Report prepareEntry entries read rebuild)

set_option maxHeartbeats 750000

abbrev Screened := Entry × Profile
abbrev Record := Pins × List Screened × Profile
abbrev Snapshot := CNF Nat × List Record

def binary (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 2)

theorem binary_iff (f : CNF Nat) : binary f = true ↔ ∀ c ∈ f,c.length ≤ 2 := by
  simp [binary,List.all_eq_true]

def outcome (f : CNF Nat) : Option Bool :=
  if binary f then some (TwoSAT.solve f) else if Probe.scan 0 f then some false else none

theorem binary_outcome {f : CNF Nat} (width : binary f = true) :
    outcome f = some (TwoSAT.solve f) := by simp [outcome,width]

theorem outcome_positive {f : CNF Nat} (hit : outcome f = some true) : f.Satisfiable := by
  by_cases width : binary f = true
  · rw [binary_outcome width] at hit
    exact ((TwoSAT.solve_eq_true_iff f).mp (Option.some.inj hit)).2
  · cases conflict : Probe.scan 0 f <;> simp [outcome,width,conflict] at hit

theorem outcome_negative {f : CNF Nat} (hit : outcome f = some false) : ¬ f.Satisfiable := by
  by_cases width : binary f = true
  · rw [binary_outcome width] at hit
    intro model
    have yes := (TwoSAT.solve_eq_true_iff f).mpr ⟨(binary_iff f).mp width,model⟩
    rw [yes] at hit
    contradiction
  · cases conflict : Probe.scan 0 f
    · simp [outcome,width,conflict] at hit
    · exact Probe.scan_sound conflict

theorem outcome_keeps_unit {f : CNF Nat} (conflict : Probe.scan 0 f = true) : outcome f = some false := by
  by_cases width : binary f = true
  · rw [binary_outcome width]
    cases h : TwoSAT.solve f with
    | false => rfl
    | true => exact (Probe.scan_sound conflict ((TwoSAT.solve_eq_true_iff f).mp h).2).elim
  · simp [outcome,width,conflict]

def screen (e : Entry) : Screened := (e,tabulate fun b => outcome (read e.2.2 b))

theorem screen_cell (e : Entry) (b : Bits) : valueAt b (screen e).2 = outcome (read e.2.2 b) := by
  rw [screen,value_tabulate]

def seen (q : Query) : List Screened := (entries q).map screen

def denied (es : List Screened) (b : Bits) : Bool := es.any fun e => valueAt b e.2 == some false

def fuse (es : List Screened) : Profile :=
  tabulate fun b => if denied es b then some false else none

theorem fused_cell (es : List Screened) (b : Bits) :
    valueAt b (fuse es) = some false ↔ denied es b = true := by
  rw [fuse,value_tabulate]
  cases denied es b <;> simp

theorem denied_iff (q : Query) (b : Bits) : denied (seen q) b = true ↔
    ∃ s ∈ regions q,outcome (specification q.1 q.2 s b.1 b.2) = some false := by
  rw [denied,List.any_eq_true]
  constructor
  · rintro ⟨e,there,hit⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp there
    obtain ⟨hs,eq⟩ := SharedDenials.entry_case ha
    rw [beq_iff_eq,screen_cell,eq,SharedDenials.read_entry] at hit
    exact ⟨a.1,hs,hit⟩
  · rintro ⟨s,hs,hit⟩
    refine ⟨screen (prepareEntry q s),List.mem_map_of_mem (List.mem_map_of_mem hs),?_⟩
    simpa only [beq_iff_eq,screen_cell,SharedDenials.read_entry] using hit

def record (f : CNF Nat) (p : Pins) : Record :=
  let es := seen (f,p)
  (p,es,fuse es)

def records (f : CNF Nat) : List Record := (CrossDenials.pairs f).map (record f)

def learned (r : Record) : CNF Nat := PairPart.emit r.1 r.2.2

def background (f : CNF Nat) (rs : List Record) : CNF Nat :=
  (CrossDenials.smallRows f ++ rs.flatMap learned).dedup

def snapshot (f : CNF Nat) : Snapshot :=
  let rs := records f
  (background f rs,rs)

theorem record_case {f : CNF Nat} {r : Record} (h : r ∈ records f) :
    r.1 ∈ CrossDenials.pairs f ∧ r = record f r.1 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨hp,rfl⟩

theorem background_width (f : CNF Nat) (rs : List Record) : ∀ r ∈ background f rs,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with small | learnt
  · exact of_decide_eq_true (List.mem_filter.mp small).2
  · obtain ⟨item,_,present⟩ := List.mem_flatMap.mp learnt
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp present
    exact le_rfl

theorem learned_entailed {f : CNF Nat} {p : Pins} {a : Nat → Bool} (model : f.eval a = true) :
    (learned (record f p)).eval a = true := by
  apply (PairPart.emit_eval p _ a).mpr
  intro rejected
  obtain ⟨s,_,hit⟩ := (denied_iff (f,p) (a p.1,a p.2)).mp ((fused_cell ..).mp rejected)
  apply outcome_negative hit
  refine ⟨a,?_⟩
  rw [specification,CNF.eval_restrict,CNF.eval_restrict,Function.update_eq_self,Function.update_eq_self]
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1

theorem background_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (snapshot f).1.eval a = true := by
  change (background f (records f)).eval a = true
  rw [background,WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  constructor
  · exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨item,listed,fromItem⟩ := List.mem_flatMap.mp hr
    obtain ⟨_,eq⟩ := record_case listed
    exact (CNF.eval_eq_true_iff ..).mp (eq.symm ▸ learned_entailed (p := item.1) model) r fromItem

theorem keeps_local_denials {q : Query} {b : Bits}
    (prior : SharedDenials.deniedAt (entries q) b = true) : denied (seen q) b = true := by
  obtain ⟨e,listed,conflict⟩ := List.any_eq_true.mp prior
  obtain ⟨hs,eq⟩ := SharedDenials.entry_case listed
  apply (denied_iff q b).mpr
  rw [eq,SharedDenials.read_entry] at conflict
  exact ⟨e.1,hs,outcome_keeps_unit conflict⟩

theorem background_includes (f : CNF Nat) : (CrossDenials.snapshot f).1 ⊆ (snapshot f).1 := by
  intro c hc
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with old | derived
  · exact List.mem_append_left _ old
  · obtain ⟨r,hr,inRow⟩ := List.mem_flatMap.mp derived
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp inRow
    have old : valueAt b (CrossDenials.record f p).2.2 = some false :=
      beq_iff_eq.mp (List.mem_filter.mp hb).2
    have more := keeps_local_denials ((SharedDenials.excluded_iff ..).mp old)
    have new : valueAt b (fuse (seen (f,p))) = some false := (fused_cell ..).mpr more
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨record f p,List.mem_map_of_mem hp,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr new⟩)⟩)

def accepts (p : Profile) (e : Screened) : Bool :=
  let bank := PairPart.sampleBank e.1.2.1 e.1.1
  bits.all fun b =>
    if valueAt b p == some false then true
    else if valueAt b e.2 == some true then true
    else PairPart.witnesses (read e.1.2.2 b) bank

def select (base : CNF Nat) (r : Record) : Report :=
  let p := CrossDenials.mask (base,r.1)
  (p,(r.2.1.filter (accepts p)).map fun e => e.1.1)

theorem selected_iff {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat) (s : Names) :
    s ∈ (select base r).2 ↔ s ∈ regions (f,r.1) ∧
      accepts (CrossDenials.mask (base,r.1)) (screen (prepareEntry (f,r.1) s)) = true := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp listed
  constructor
  · intro used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨cached,ok⟩ := List.mem_filter.mp he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp cached
    obtain ⟨area,eq⟩ := SharedDenials.entry_case ha
    exact ⟨area,(congrArg screen eq) ▸ ok⟩
  · rintro ⟨area,ok⟩
    exact List.mem_map.mpr ⟨screen (prepareEntry (f,p) s),
      List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_map_of_mem area),ok⟩,rfl⟩

theorem mask_respects_learned {f : CNF Nat} {r : Record} (listed : r ∈ records f) (b : Bits)
    (rejected : valueAt b r.2.2 = some false) :
    valueAt b (CrossDenials.mask ((snapshot f).1,r.1)) = some false := by
  rw [CrossDenials.mask_cell,CrossDenials.binaryCell]
  cases ok : TwoSAT.solve (BinaryTorsoPath.TwoCut.withBits ((snapshot f).1,r.1) b) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨a,works,left,right⟩ := (BinaryTorsoPath.TwoCut.withBits_exact ((snapshot f).1,r.1) b).mp
      ((TwoSAT.solve_eq_true_iff _).mp ok).2
    have has : (learned r).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      have present : c ∈ (snapshot f).1 := List.mem_dedup.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r,listed,hc⟩))
      exact (CNF.eval_eq_true_iff ..).mp works c present
    have allowed := (PairPart.emit_eval ..).mp has
    change a r.1.1 = b.1 at left
    change a r.1.2 = b.2 at right
    rw [left,right,Prod.eta] at allowed
    exact allowed rejected

theorem selects_binary_region {f : CNF Nat} {p : Pins} (cut : p ∈ CrossDenials.pairs f) {s : Names}
    (area : s ∈ regions (f,p))
    (allBinary : ∀ b : Bits,binary (specification f p s b.1 b.2) = true) :
    s ∈ (select (snapshot f).1 (record f p)).2 := by
  have listed : record f p ∈ records f := List.mem_map_of_mem cut
  refine (selected_iff listed _ s).mpr ⟨area,List.all_eq_true.mpr ?_⟩
  intro b _
  change (if valueAt b (CrossDenials.mask ((snapshot f).1,p)) == some false then true
    else if valueAt b (screen (prepareEntry (f,p) s)).2 == some true then true else _) = true
  by_cases no : valueAt b (CrossDenials.mask ((snapshot f).1,p)) = some false
  · simp [no]
  · have sat : TwoSAT.solve (specification f p s b.1 b.2) = true := by
      cases answer : TwoSAT.solve (specification f p s b.1 b.2) with
      | true => rfl
      | false =>
        exfalso
        have bad : outcome (specification f p s b.1 b.2) = some false :=
          (binary_outcome (allBinary b)).trans (congrArg some answer)
        have fused : valueAt b (record f p).2.2 = some false :=
          (fused_cell ..).mpr ((denied_iff (f,p) b).mpr ⟨s,area,bad⟩)
        exact no (mask_respects_learned listed b fused)
    have yes : outcome (specification f p s b.1 b.2) = some true :=
      (binary_outcome (allBinary b)).trans (congrArg some sat)
    rw [screen_cell,SharedDenials.read_entry,yes]
    simp [no]

private theorem accepted_cell {p : Profile} {q : Query} {s : Names} {b : Bits}
    (yes : accepts p (screen (prepareEntry q s)) = true) (allowed : valueAt b p ≠ some false) :
    (specification q.1 q.2 s b.1 b.2).Satisfiable := by
  have visit := List.all_eq_true.mp yes b (bits_complete _ _)
  change (if valueAt b p == some false then true else if valueAt b (screen (prepareEntry q s)).2 == some true
    then true else PairPart.witnesses (read (prepareEntry q s).2.2 b)
      (PairPart.sampleBank (prepareEntry q s).2.1 (prepareEntry q s).1)) = true at visit
  rw [screen_cell,SharedDenials.read_entry] at visit
  by_cases found : outcome (specification q.1 q.2 s b.1 b.2) = some true
  · exact outcome_positive found
  · apply PairPart.witnesses_sat
    simpa only [beq_iff_eq,allowed,found,ite_false] using visit

theorem selected_extends {f : CNF Nat} {r : Record} (listed : r ∈ records f) (base : CNF Nat)
    {s : Names} (used : s ∈ (select base r).2) (a : Nat → Bool)
    (allowed : (PairPart.emit r.1 (select base r).1).eval a = true) :
    ∃ b : Nat → Bool,(∀ v ∉ s,b v = a v) ∧ (localRows f s).eval b = true := by
  obtain ⟨inRegion,checked⟩ := (selected_iff listed base s).mp used
  obtain ⟨offL,offR,_,_,scope⟩ := PairPart.region_geometry inRegion
  have apart := (CrossDenials.pairs_spec (record_case listed).1).2.2.ne
  exact (TwoTerminal.specification_extends apart offL offR scope a).mp
    (accepted_cell checked ((PairPart.emit_eval ..).mp allowed))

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
    (CrossDenials.mask_exact (q := (base,r.1)) gWidth w).mpr ⟨w,background_entails model,rfl,rfl⟩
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

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.BinaryCells
