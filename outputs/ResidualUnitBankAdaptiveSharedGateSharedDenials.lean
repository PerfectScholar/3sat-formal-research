import ResidualUnitBankAdaptiveSharedGatePairPartRun
import ResidualSemanticSupportNeutralFlood

/-! Regions at the same pair of boundary names share unit refutations
before constructing private assignments for the remaining cells. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside bits bits_complete specification forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile regions tabulate valueAt value_tabulate)

set_option maxHeartbeats 1950000

abbrev Cells := (CNF Nat × CNF Nat) × (CNF Nat × CNF Nat)
abbrev Entry := Names × CNF Nat × Cells
abbrev Report := Profile × List Names

def restrictAt (q : Query) (b : Bits) : CNF Nat := (q.1.restrict q.2.1 b.1).restrict q.2.2 b.2

def makeCells (q : Query) : Cells :=
  ((restrictAt q (false,false),restrictAt q (false,true)),(restrictAt q (true,false),restrictAt q (true,true)))

def read (c : Cells) (b : Bits) : CNF Nat :=
  let pair := if b.1 then c.2 else c.1
  if b.2 then pair.2 else pair.1

theorem read_cells (q : Query) (b : Bits) : read (makeCells q) b = restrictAt q b := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> rfl

def prepareEntry (q : Query) (s : Names) : Entry :=
  let body := localRows q.1 s
  (s,body,makeCells (body,q.2))

def entries (q : Query) : List Entry := (regions q).map (prepareEntry q)

theorem entry_case {q : Query} {e : Entry} (seen : e ∈ entries q) :
    e.1 ∈ regions q ∧ e = prepareEntry q e.1 := by
  obtain ⟨s,listed,rfl⟩ := List.mem_map.mp seen
  exact ⟨listed,rfl⟩

theorem read_entry (q : Query) (s : Names) (b : Bits) :
    read (prepareEntry q s).2.2 b = specification q.1 q.2 s b.1 b.2 := by
  change read (makeCells (localRows q.1 s,q.2)) b = _
  rw [read_cells]
  rfl

def deniedAt (es : List Entry) (b : Bits) : Bool := es.any fun e => Probe.scan 0 (read e.2.2 b)

def exclusions (es : List Entry) : Profile :=
  tabulate fun b => if deniedAt es b then some false else none

theorem excluded_iff (es : List Entry) (b : Bits) : valueAt b (exclusions es) = some false ↔ deniedAt es b = true := by
  rw [exclusions,value_tabulate]
  split <;> simp_all

def passes (p : Profile) (e : Entry) : Bool :=
  let bank := PairPart.sampleBank e.2.1 e.1
  bits.all fun b => if valueAt b p == some false then true else PairPart.witnesses (read e.2.2 b) bank

def share (es : List Entry) : Report :=
  let p := exclusions es
  (p,(es.filter (passes p)).map Prod.fst)

def report (q : Query) : Report := share (entries q)

def guard (q : Query) : CNF Nat := PairPart.emit q.2 (report q).1

def rebuild (q : Query) (p : Report) : CNF Nat :=
  (outsideRows q.1 p.2.flatten ++ PairPart.emit q.2 p.1).dedup

theorem selected_iff (q : Query) (s : Names) : s ∈ (report q).2 ↔
    s ∈ regions q ∧ passes (report q).1 (prepareEntry q s) = true := by
  constructor
  · intro used
    obtain ⟨entry,selected,rfl⟩ := List.mem_map.mp used
    obtain ⟨included,answers⟩ := List.mem_filter.mp selected
    obtain ⟨listed,eq⟩ := entry_case included
    exact ⟨listed,eq ▸ answers⟩
  · rintro ⟨listed,answers⟩
    exact List.mem_map.mpr ⟨prepareEntry q s,List.mem_filter.mpr ⟨List.mem_map_of_mem listed,answers⟩,rfl⟩

theorem model_passes_guard {q : Query} {a : Nat → Bool} (model : q.1.eval a = true) : (guard q).eval a = true := by
  apply (PairPart.emit_eval ..).mpr
  intro rejected
  obtain ⟨e,listed,conflict⟩ := List.any_eq_true.mp ((excluded_iff ..).mp rejected)
  obtain ⟨region,eq⟩ := entry_case listed
  rw [show read e.2.2 (a q.2.1,a q.2.2) = specification q.1 q.2 e.1 (a q.2.1) (a q.2.2) by
    have caseEq := read_entry q e.1 (a q.2.1,a q.2.2)
    exact (congrArg (fun entry : Entry => read entry.2.2 (a q.2.1,a q.2.2)) eq).trans caseEq] at conflict
  apply Probe.scan_sound conflict
  refine ⟨a,?_⟩
  rw [specification,CNF.eval_restrict,CNF.eval_restrict,Function.update_eq_self,Function.update_eq_self]
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1

private theorem guard_names (q : Query) {v : Nat} (present : v ∈ (guard q).vars) :
    v = q.2.1 ∨ v = q.2.2 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp present
  obtain ⟨phase,_,rfl⟩ := List.mem_map.mp hr
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
  exact hl.elim (fun h => .inl h.1) (fun h => .inr h.1)

theorem guard_outside (q : Query) {v : Nat} (present : v ∈ (guard q).vars) : v ∉ (report q).2.flatten := by
  intro hidden
  obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp hidden
  obtain ⟨offL,offR,_,_,_⟩ := PairPart.region_geometry ((selected_iff q s).mp hs).1
  exact (guard_names q present).elim (fun eq => offL (eq ▸ hv)) (fun eq => offR (eq ▸ hv))

theorem selected_extends {q : Query} (apart : q.2.1 ≠ q.2.2) {s : Names} (selected : s ∈ (report q).2)
    (a : Nat → Bool) (okay : (guard q).eval a = true) :
    ∃ b : Nat → Bool,(∀ v ∉ s,b v = a v) ∧ (localRows q.1 s).eval b = true := by
  obtain ⟨listed,yes⟩ := (selected_iff q s).mp selected
  obtain ⟨offL,offR,_,_,scope⟩ := PairPart.region_geometry listed
  have permits := (PairPart.emit_eval ..).mp okay
  have checkCell := List.all_eq_true.mp yes (a q.2.1,a q.2.2) (bits_complete _ _)
  have witness : PairPart.witnesses (read (prepareEntry q s).2.2 (a q.2.1,a q.2.2))
      (PairPart.sampleBank (prepareEntry q s).2.1 (prepareEntry q s).1) = true := by
    change (if valueAt (a q.2.1,a q.2.2) (report q).1 == some false then true else _) = true at checkCell
    simpa only [beq_iff_eq,permits,ite_false] using checkCell
  rw [read_entry] at witness
  exact (TwoTerminal.specification_extends apart offL offR scope a).mp (PairPart.witnesses_sat witness)

private theorem outside_eval_eq {f : CNF Nat} {s : Names} {a b : Nat → Bool} (agree : ∀ v ∉ s,b v = a v) :
    (outsideRows f s).eval b = (outsideRows f s).eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,c,hl⟩ := CNF.mem_vars.mp hv
  exact agree _ ((mem_outside.mp hr).2 (v,c) hl)

theorem conditional_batch {f guard : CNF Nat} {ss : List Names} {a : Nat → Bool}
    (safe : ∀ s ∈ ss, ∀ a : Nat → Bool, guard.eval a = true →
      ∃ b : Nat → Bool,(∀ v ∉ s,b v = a v) ∧ (localRows f s).eval b = true)
    (boundary : ∀ v ∈ guard.vars,v ∉ ss.flatten) (allowed : guard.eval a = true)
    (kept : (outsideRows f ss.flatten).eval a = true) :
    ∃ b : Nat → Bool,(∀ v ∉ ss.flatten,b v = a v) ∧ f.eval b = true := by
  induction ss generalizing f a with
  | nil =>
    refine ⟨a,fun _ _ => rfl,?_⟩
    have empty : outsideRows f [] = f := by simp [outsideRows,TwoTerminal.touches]
    simpa only [List.flatten_nil,empty] using kept
  | cons s tail ih =>
    rw [List.flatten_cons,← SemanticSupport.NeutralFlood.outside_append] at kept
    have tailSafe (t : Names) (ht : t ∈ tail) (c : Nat → Bool) (good : guard.eval c = true) :
        ∃ d : Nat → Bool,(∀ v ∉ t,d v = c v) ∧ (localRows (outsideRows f s) t).eval d = true := by
      obtain ⟨d,agree,model⟩ := safe t (List.mem_cons_of_mem _ ht) c good
      refine ⟨d,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      obtain ⟨listed,l,hl,near⟩ := mem_local.mp hr
      exact (CNF.eval_eq_true_iff ..).mp model r (mem_local.mpr ⟨(mem_outside.mp listed).1,l,hl,near⟩)
    have tailBoundary (v : Nat) (used : v ∈ guard.vars) : v ∉ tail.flatten :=
      fun removed => boundary v used (List.mem_append_right _ removed)
    obtain ⟨b,offTail,remains⟩ := ih tailSafe tailBoundary allowed kept
    have okay : guard.eval b = true := (CNF.eval_congr fun v used => offTail v (tailBoundary v used)).trans allowed
    obtain ⟨w,offHead,localModel⟩ := safe s List.mem_cons_self b okay
    have outer : (outsideRows f s).eval w = true := (outside_eval_eq offHead).trans remains
    refine ⟨w,?_ ,(PairProjection.eval_filter_split f (TwoTerminal.touches s) w).mpr ⟨localModel,outer⟩⟩
    intro v untouched
    exact (offHead v (fun h => untouched (List.mem_append_left _ h))).trans
      (offTail v (fun h => untouched (List.mem_append_right _ h)))

theorem rebuild_exact {q : Query} (apart : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    (rebuild q (report q)).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (report q).2.flatten,b v = a v) ∧ q.1.eval b = true := by
  rw [rebuild,WidthThreeProjection.dedup_eval,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨kept,allowed⟩
    exact conditional_batch (fun _ selected => selected_extends apart selected)
      (fun _ live => guard_outside q live) allowed kept
  · rintro ⟨b,agree,model⟩
    have body : (outsideRows q.1 (report q).2.flatten).eval b = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1
    have mask : (guard q).eval b = true := model_passes_guard model
    exact ⟨(outside_eval_eq agree).symm.trans body,
      (CNF.eval_congr (fun v used => agree v (guard_outside q used))).symm.trans mask⟩

theorem guard_count (q : Query) : (guard q).length ≤ 4 := PairPart.emit_count ..

theorem old_complete_selected {q : Query} {s : Names} (listed : s ∈ regions q)
    (old : PairPart.complete (PairPart.profile q s) = true) : s ∈ (report q).2 := by
  apply (selected_iff q s).mpr
  refine ⟨listed,List.all_eq_true.mpr ?_⟩
  intro b _
  let e := prepareEntry q s
  let bank := PairPart.sampleBank e.2.1 e.1
  change (if valueAt b (report q).1 == some false then true else PairPart.witnesses (read e.2.2 b) bank) = true
  by_cases denied : valueAt b (report q).1 = some false
  · simp [denied]
  · have unrefuted : ¬ Probe.scan 0 (read e.2.2 b) = true := by
      intro no
      apply denied
      exact (excluded_iff ..).mpr (List.any_eq_true.mpr ⟨e,List.mem_map_of_mem listed,no⟩)
    obtain ⟨v,answered⟩ := (PairPart.complete_exact _).mp old b
    rw [PairPart.profile_cell,← read_entry q s b] at answered
    change PairPart.classify (read e.2.2 b) bank = some v at answered
    by_cases hit : PairPart.witnesses (read e.2.2 b) bank = true
    · simp [denied,hit]
    · simp [PairPart.classify,hit,unrefuted] at answered

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials
