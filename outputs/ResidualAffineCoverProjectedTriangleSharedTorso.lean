import ResidualAffineCoverProjectedTriangleSharedSplit
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedTorso

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem ternary_poly)
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator (outside mem_outside)

set_option maxRecDepth 4600
set_option maxHeartbeats 530000

abbrev Names := SourceBackdoor.Names
abbrev Query := CNF Nat × Nat
abbrev Arms := CNF Nat × CNF Nat

private theorem survives_three {v : Nat} {r : Clause Nat} (width : r.length ≤ 3)
    (still : (outside v r).length = 3) : ∀ l ∈ r,l.1 ≠ v := by
  have sub : (outside v r).Sublist r := List.filter_sublist
  have same : outside v r = r := sub.eq_of_length (by have _ := sub.length_le; omega)
  intro l hl
  exact (mem_outside.mp (same.symm ▸ hl)).2

private theorem cons_restrict {f : CNF Nat} {r : Clause Nat} {v : Nat} {b : Bool} :
    CNF.restrict (r::f) v b =
      if (v,b) ∈ r then f.restrict v b else outside v r :: f.restrict v b := by
  by_cases has : (v,b) ∈ r
  · simp [CNF.restrict,has]
  · have exactRow : r.filter (fun l => decide (l ≠ (v,!b))) = outside v r := by
      have used : r.filter (fun l => decide (l ≠ (v,!b))) ∈ CNF.restrict [r] v b :=
        CNF.mem_restrict.mpr ⟨r,List.mem_cons_self,has,rfl⟩
      obtain ⟨old,listed,_,result⟩ := SharedSplit.mem_restrict_strip.mp used
      obtain rfl := List.mem_singleton.mp listed
      exact result
    have keep : decide ((v,b) ∉ r) = true := decide_eq_true_eq.mpr has
    rw [ite_eq_right has]
    unfold CNF.restrict
    rw [List.filter_cons,ite_eq_left keep,List.map_cons,exactRow]

theorem same_core {f : CNF Nat} {v : Nat} (wide : ∀ r ∈ f,r.length ≤ 3) (b : Bool) :
    ternary (f.restrict v b) = ternary (SharedSplit.layout f v) := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    have old := ih (fun s hs => wide s (List.mem_cons_of_mem _ hs))
    have width := wide r List.mem_cons_self
    have layoutCons : SharedSplit.layout (r::f) v =
        if SharedSplit.keep v r then outside v r :: SharedSplit.layout f v else SharedSplit.layout f v := by
      unfold SharedSplit.layout
      by_cases h : SharedSplit.keep v r = true <;> simp [h]
    rw [cons_restrict,layoutCons]
    by_cases live : (outside v r).length = 3
    · have untouched := survives_three width live
      have clean (a : Bool) : (v,a) ∉ r := fun bad => untouched _ bad rfl
      have keep : SharedSplit.keep v r = true := by simp [SharedSplit.keep,clean]
      simp only [clean b,ite_false,keep,ite_true,ternary,List.filter_cons,live,decide_true]
      exact congrArg (List.cons (outside v r)) old
    · by_cases pin : (v,b) ∈ r <;> by_cases keep : SharedSplit.keep v r = true <;>
        simpa [pin,keep,ternary,live] using old

def parts (p : Query) : SourceTorso.Setup :=
  let envelope := SharedSplit.layout p.1 p.2
  (ternary envelope,(SourceTorso.binaryRows envelope).distinctVars)

def summarize (p : Query) : Option (CNF Nat) := SourceTorso.compileParts [] (parts p)

private theorem packet_frame {s : SourceTorso.Setup} {sum : CNF Nat}
    (hit : SourceTorso.compileParts [] s = some sum) :
    (SourceTorso.build s).all Option.isSome = true ∧
    sum = ((SourceTorso.build s).filterMap id).flatten := by
  by_cases ready : (SourceTorso.build s).all Option.isSome = true
  · simp [SourceTorso.compileParts,ready,SourceTorso.assemble] at hit
    exact ⟨ready,hit.symm⟩
  · simp [SourceTorso.compileParts,ready] at hit

theorem summary_width {s : SourceTorso.Setup} {sum : CNF Nat}
    (hit : SourceTorso.compileParts [] s = some sum) : ∀ r ∈ sum,r.length ≤ 2 := by
  obtain ⟨_,rfl⟩ := packet_frame hit
  intro r hr
  obtain ⟨localResult,kept,inside⟩ := List.mem_flatten.mp hr
  have ready : some localResult ∈ SourceTorso.build s := by simpa using List.mem_filterMap.mp kept
  obtain ⟨piece,_,result⟩ := List.mem_map.mp ready
  exact SourceTorso.packet_width result r inside

theorem summary_size {s : SourceTorso.Setup} {sum : CNF Nat}
    (hit : SourceTorso.compileParts [] s = some sum) :
    sum.length ≤ 4 * (SourceTorso.regions s.1).length := by
  obtain ⟨_,rfl⟩ := packet_frame hit
  let retained := (SourceTorso.build s).filterMap id
  have each (out : CNF Nat) (used : out ∈ retained) : out.length ≤ 4 := by
    have ready : some out ∈ SourceTorso.build s := by simpa using List.mem_filterMap.mp used
    obtain ⟨b,_,found⟩ := List.mem_map.mp ready
    have fit : (SourceTorso.boundary s.2 b).length ≤ 2 :=
      (SourceTorso.packet_iff.mp (by simp [found])).1
    simp only [SourceTorso.packet,ite_eq_left fit] at found
    obtain ⟨xs,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact (SourceTorso.summary_count _ _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _))
  have combined : retained.flatten.length ≤ retained.length * 4 := by
    rw [← List.flatMap_id']
    exact List.length_flatMap_le each
  have count : retained.length ≤ (SourceTorso.regions s.1).length := by
    simpa only [retained,SourceTorso.build,List.length_map] using
      (List.length_filterMap_le id (SourceTorso.build s))
  simpa only [Nat.mul_comm] using combined.trans (Nat.mul_le_mul_right 4 count)

theorem reuse_exact {g : CNF Nat} {s : SourceTorso.Setup} {sum : CNF Nat}
    (width : ∀ r ∈ g,r.length ≤ 3) (core : ternary g = s.1)
    (ports : (SourceTorso.binaryRows g).distinctVars ⊆ s.2)
    (hit : SourceTorso.compileParts [] s = some sum) :
    (SourceTorso.binaryRows g ++ sum).Satisfiable ↔ g.Satisfiable := by
  obtain ⟨ready,eq⟩ := packet_frame hit
  have localWidth : ∀ r ∈ s.1,r.length ≤ 3 := fun r hr => (ternary_mem.mp (core.symm ▸ hr)).2.le
  have out (piece : Names) (used : piece ∈ SourceTorso.regions s.1) :
      ∃ report,SourceTorso.packet s piece = some report ∧ report ⊆ sum := by
    have listed : SourceTorso.packet s piece ∈ SourceTorso.build s := List.mem_map_of_mem used
    have yes := List.all_eq_true.mp ready _ listed
    cases res : SourceTorso.packet s piece with
    | none => simp [res] at yes
    | some report =>
      refine ⟨report,rfl,fun r hr => ?_⟩
      rw [eq]
      exact List.mem_flatten.mpr ⟨report,List.mem_filterMap.mpr ⟨some report,res ▸ listed,rfl⟩,hr⟩
  constructor
  · rintro ⟨a,model⟩
    have solved := (CNF.eval_eq_true_iff ..).mp model
    apply (SourceTorso.regional_models_sat g width).mp
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => solved r (List.mem_append_left _ hr)),?_⟩
    intro b hb
    have found : b ∈ SourceTorso.regions s.1 := core ▸ hb
    obtain ⟨report,result,reportIn⟩ := out b found
    have good : report.eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => solved r (List.mem_append_right _ (reportIn hr))
    obtain ⟨w,localModel,agrees⟩ :=
      (SourceTorso.packet_exact result localWidth (SourceTorso.region_unique found) a).mp good
    refine ⟨w,core.symm ▸ localModel,?_⟩
    intro v hv
    obtain ⟨p,binary⟩ := SourceTorso.boundary_mem.mp hv
    exact agrees v (SourceTorso.boundary_mem.mpr ⟨p,ports binary⟩)
  · rintro ⟨a,model⟩
    have solved := (CNF.eval_eq_true_iff ..).mp model
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with base | projected
    · exact solved r (SourceTorso.mem_binary.mp base).1
    · rw [eq] at projected
      obtain ⟨report,kept,seen⟩ := List.mem_flatten.mp projected
      have inReports : some report ∈ SourceTorso.build s := by simpa using List.mem_filterMap.mp kept
      obtain ⟨b,hb,result⟩ := List.mem_map.mp inReports
      have loc : (TwoTerminal.localRows s.1 b).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun row h =>
        solved row (ternary_mem.mp (core.symm ▸ (TwoTerminal.mem_local.mp h).1)).1
      have accepted := (SourceTorso.packet_exact result localWidth (SourceTorso.region_unique hb) a).mpr
        ⟨a,loc,fun _ _ => rfl⟩
      exact (CNF.eval_eq_true_iff ..).mp accepted r seen

theorem summary_total {s : SourceTorso.Setup}
    (covered : ∀ b ∈ SourceTorso.regions s.1,
      (SourceTorso.boundary s.2 b).length ≤ 2 ∧
      ∃ xs,SourceBackdoor.Cover (SourceBackdoor.supports (TwoTerminal.localRows s.1 b)) xs ∧
        xs.length ≤ SourceBackdoor.budget (TwoTerminal.localRows s.1 b)) :
    ∃ sum,SourceTorso.compileParts [] s = some sum := by
  have ready : (SourceTorso.build s).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    exact SourceTorso.packet_iff.mpr (covered b hb)
  exact ⟨SourceTorso.assemble [] (SourceTorso.build s),by simp [SourceTorso.compileParts,ready]⟩

def binarySide (f : CNF Nat) (sum : CNF Nat) : CNF Nat := SourceTorso.binaryRows f ++ sum

def solvePair (p : Arms × CNF Nat) : Bool :=
  let lo := binarySide p.1.1 p.2
  let hi := binarySide p.1.2 p.2
  if lo == hi then TwoSAT.solve lo else TwoSAT.solve lo || TwoSAT.solve hi

theorem solve_pair_eq (p : Arms × CNF Nat) :
    solvePair p = (TwoSAT.solve (binarySide p.1.1 p.2) || TwoSAT.solve (binarySide p.1.2 p.2)) := by
  by_cases h : binarySide p.1.1 p.2 = binarySide p.1.2 p.2 <;> simp [solvePair,h]

def trial (f : CNF Nat) (v : Nat) : Option Bool :=
  if SourceBackdoor.narrow f then (summarize (f,v)).map (fun summary => solvePair (SharedSplit.cofactors (f,v),summary))
  else none

private theorem restrict_width {f : CNF Nat} {v : Nat} {b : Bool} (wide : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ f.restrict v b,r.length ≤ 3 := by
  intro r hr
  obtain ⟨base,used,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (wide base used)

private theorem cofactor_ports (f : CNF Nat) (v : Nat) (b : Bool) :
    (SourceTorso.binaryRows (f.restrict v b)).distinctVars ⊆ (parts (f,v)).2 := by
  intro w seen
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
  obtain ⟨here,short⟩ := SourceTorso.mem_binary.mp hr
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,
    SourceTorso.mem_binary.mpr ⟨SharedSplit.cofactor_subset f v b here,short⟩,bit,hl⟩)

private theorem side_exact {f : CNF Nat} {v : Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {sum : CNF Nat}
    (accepted : summarize (f,v) = some sum) (bit : Bool) :
    TwoSAT.solve (binarySide (f.restrict v bit) sum) = true ↔ (f.restrict v bit).Satisfiable := by
  have narrow : ∀ r ∈ binarySide (f.restrict v bit) sum,r.length ≤ 2 := by
    intro r hr
    exact (List.mem_append.mp hr).elim (fun base => (SourceTorso.mem_binary.mp base).2)
      (summary_width accepted r)
  exact (TwoSAT.solve_eq_true_iff _).trans ((and_iff_right narrow).trans
    (reuse_exact (restrict_width wide) (same_core wide bit) (cofactor_ports f v bit) accepted))

private theorem cofactors_sat (f : CNF Nat) (v : Nat) :
    (f.restrict v false).Satisfiable ∨ (f.restrict v true).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · exact ⟨_,(CNF.eval_restrict ..).symm.trans ha⟩
    · exact ⟨_,(CNF.eval_restrict ..).symm.trans ha⟩
  · rintro ⟨a,ha⟩
    cases h : a v
    · exact .inl ⟨a,(CNF.eval_restrict_of_eq h).trans ha⟩
    · exact .inr ⟨a,(CNF.eval_restrict_of_eq h).trans ha⟩

theorem trial_exact {f : CNF Nat} {v : Nat} {b : Bool} (found : trial f v = some b) :
    b = true ↔ f.Satisfiable := by
  unfold trial at found
  split at found
  · rename_i eligible
    obtain ⟨sum,summary,rfl⟩ := Option.map_eq_some_iff.mp found
    have width := (SourceBackdoor.narrow_iff f).mp eligible
    rw [solve_pair_eq,Bool.or_eq_true]
    change (TwoSAT.solve (binarySide (f.restrict v false) sum) = true ∨
      TwoSAT.solve (binarySide (f.restrict v true) sum) = true) ↔ _
    rw [side_exact width summary false,side_exact width summary true,cofactors_sat]
  · contradiction

theorem trial_total {f : CNF Nat} {v : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (complete : ∃ sum,summarize (f,v) = some sum) : ∃ b,trial f v = some b := by
  obtain ⟨sum,done⟩ := complete
  exact ⟨solvePair (SharedSplit.cofactors (f,v),sum),
    by simp only [trial,(SourceBackdoor.narrow_iff f).mpr width,ite_true,done,Option.map_some]⟩

def scan (f : CNF Nat) : Option Bool := f.distinctVars.findSome? (trial f)

theorem scan_exact {f : CNF Nat} {b : Bool} (hit : scan f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact trial_exact found

def run (f : CNF Nat) : Option Bool := (scan f).orElse (fun _ => SharedSplit.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => scan_exact) (fun _ => SharedSplit.run_exact) found

theorem run_preserves {f : CNF Nat} {b : Bool} (old : SharedSplit.run f = some b) : run f = some b := by
  cases now : scan f with
  | none => simp [run,now,old]
  | some c =>
    have agree : c = b := Bool.eq_iff_iff.mpr ((scan_exact now).trans (SharedSplit.run_exact old).symm)
    simp [run,now,agree]


private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encList N
private abbrev P := encPair C N
private abbrev A := encPair C C
private abbrev J := encPair A C
private abbrev S := encPair C V

theorem parts_poly : ComputableInPolyTime parts P S := by
  have names := (CNF.computableInPolyTime_distinctVars N).comp SourceTorso.binary_rows_poly
  exact (ternary_poly.prod names).comp SharedSplit.layout_poly

attribute [local irreducible] ComputableInPolyTime encList encPair SourceTorso.compileParts in
theorem summarize_poly : ComputableInPolyTime summarize P (encOption C) := by
  have data : ComputableInPolyTime (fun p : Query => (([] : CNF Nat),parts p)) P (encPair C S) :=
    (const ([] : CNF Nat) (encOut := C)).prod parts_poly
  exact SourceTorso.compile_parts_poly.comp data

private theorem binary_side_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => binarySide p.1 p.2) A C :=
  listAppend' (SourceTorso.binary_rows_poly.comp (fst C C)) (snd C C)

theorem solve_pair_poly : ComputableInPolyTime solvePair J B := by
  let data := fst A C
  let sum := snd A C
  let sides := (binary_side_poly.comp (data.fst'.prod sum)).prod (binary_side_poly.comp (data.snd'.prod sum))
  let x := fst C C
  let y := snd C C
  let lo := TwoSAT.computableInPolyTime_solve.comp x
  let hi := TwoSAT.computableInPolyTime_solve.comp y
  exact ((beq x y).ite lo (bool_or' lo hi)).comp sides

theorem trial_poly : ComputableInPolyTime (fun p : Query => trial p.1 p.2) P O := by
  let req := fst P C
  let sum := snd P C
  have main := solve_pair_poly.comp ((SharedSplit.cofactors_poly.comp req).prod sum)
  have done := optionMapWithInput (f := fun (p : Query) cnf => solvePair (SharedSplit.cofactors p,cnf))
    summarize_poly main
  have ok := (computableInPolyTime_all_length_le 3).comp (fst C N)
  exact ok.ite done (const none)

theorem scan_poly : ComputableInPolyTime scan C O :=
  findSome_poly (offer := trial) (CNF.computableInPolyTime_distinctVars N) trial_poly

theorem run_poly : ComputableInPolyTime run C O :=
  BinaryTorsoPath.Mixed.orElse_poly scan_poly SharedSplit.run_poly


end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedTorso
