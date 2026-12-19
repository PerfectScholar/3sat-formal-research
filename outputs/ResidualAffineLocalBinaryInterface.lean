import ResidualAffineLocalRankSharedScaffold
import ResidualAffineFrameFeedbackNative
import ResidualBinaryFrameSharedProjectionNative
import ResidualAffineWidthTwoStructure

/-! Project a binary-representable mixed piece directly onto its ports. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)

set_option maxHeartbeats 1400000

def visiblePorts (f : CNF Nat) (ports : Names) : Names := ports.filter (fun v => f.vars.contains v)

def boundaryCNF (f : CNF Nat) (ports : Names) : CNF Nat :=
  let o := GuardImplicationTable.build f
  (BinaryCoreSummary.catalog (visiblePorts f ports)).filter (clauseCheck o)

def prepared (s : Mixed) (ports : Names) : XORSAT.System :=
  (AffineFrameFeedback.enrich (LocalRank.project s ports)).1

def direct (s : Mixed) (ports : Names) : Option (CNF Nat) :=
  (AffineWidthTwo.replace (prepared s ports)).map fun narrow =>
    boundaryCNF (s.2 ++ AffineWidthTwo.asCNF narrow) ports

theorem boundary_width (f : CNF Nat) (ports : Names) :
    ProjectedPins.Binary (boundaryCNF f ports) :=
  fun _ hr => ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hr).1).1

theorem boundary_scope (f : CNF Nat) (ports : Names) {r : Clause Nat}
    (hr : r ∈ boundaryCNF f ports) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ ports :=
  (List.mem_filter.mp (((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hr).1).2 l hl)).1

theorem boundary_length (f : CNF Nat) (ports : Names) :
    (boundaryCNF f ports).length ≤ 1 + 2 * ports.length + 4 * ports.length ^ 2 := by
  have small : (visiblePorts f ports).length ≤ ports.length := List.length_filter_le ..
  have square := Nat.pow_le_pow_left small 2
  have count := List.length_filter_le (clauseCheck (GuardImplicationTable.build f))
    (BinaryCoreSummary.catalog (visiblePorts f ports))
  rw [BinaryCoreSummary.catalog_length] at count
  change (boundaryCNF f ports).length ≤ _
  exact count.trans (by omega)

theorem boundary_exact {f : CNF Nat} (thin : ProjectedPins.Binary f) (ports : Names) (a : Nat → Bool) :
    (boundaryCNF f ports).eval a = true ↔
      ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ ports,b v = a v := by
  have scope : visiblePorts f ports ⊆ f.vars :=
    fun v hv => List.contains_iff_mem.mp (List.mem_filter.mp hv).2
  have same : boundaryCNF f ports = GuardPrivate.summary f (visiblePorts f ports) := by
    apply List.filter_congr
    intro r used
    have short := ((BinaryCoreSummary.catalog_spec _ _).mp used).1
    exact Bool.eq_iff_iff.mpr ((clauseCheck_exact thin r short).trans (GuardPrivate.rejects_exact thin r).symm)
  rw [same,GuardPrivate.summary_exact thin scope]
  constructor
  · rintro ⟨w,model,agrees⟩
    let b (v : Nat) := if v ∈ f.vars then w v else a v
    have keeps : f.eval b = f.eval w := CNF.eval_congr (fun v live => ite_eq_left live)
    refine ⟨b,keeps.trans model,fun v port => ?_⟩
    by_cases live : v ∈ f.vars
    · exact (ite_eq_left live).trans (agrees v (List.mem_filter.mpr ⟨port,List.contains_iff_mem.mpr live⟩))
    · exact ite_eq_right live
  · rintro ⟨b,model,agrees⟩
    exact ⟨b,model,fun v hv => agrees v (List.mem_filter.mp hv).1⟩

private theorem project_relative (s : Mixed) (ports : Names) (a : Nat → Bool) :
    (∃ b : Nat → Bool,(LocalRank.project s ports).1.Holds b ∧ s.2.eval b = true ∧
      ∀ v ∈ ports,b v = a v) ↔ Extends s ports a := by
  constructor
  · rintro ⟨b,parity,model,agrees⟩
    obtain ⟨w,readout,original⟩ := (AffineRows.project_exact _ _ _).mp parity
    have reads (v : Nat) (live : v ∈ s.2.vars) : w v = b v :=
      readout v (by simp [AffineAbsorption.hidden,live])
    exact ⟨w,original,(CNF.eval_congr reads).trans model,
      fun v live => (readout v (by simp [AffineAbsorption.hidden,live])).trans (agrees v live)⟩
  · rintro ⟨w,original,model,agrees⟩
    exact ⟨w,(AffineRows.project_exact _ _ _).mpr ⟨w,fun _ _ => rfl,original⟩,model,agrees⟩

private theorem compiled_exact {s : Mixed} {ports : Names} {g : XORSAT.System}
    (hit : AffineWidthTwo.replace (prepared s ports) = some g) (b : Nat → Bool) :
    (s.2 ++ AffineWidthTwo.asCNF g).eval b = true ↔ (LocalRank.project s ports).1.Holds b ∧ s.2.eval b = true := by
  have spec := (AffineWidthTwo.replace_spec _ _).mp hit
  have narrow : AffineWidthTwo.Narrow g := spec.1 ▸ AffineWidthTwo.consequences_narrow _
  simp only [CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact narrow]
  have enrich := AffineFrameFeedback.enrich_exact (LocalRank.project s ports) b
  change (prepared s ports).Holds b ∧ s.2.eval b = true ↔ _ at enrich
  exact and_comm.trans (((spec.2 b).symm.and Iff.rfl).trans enrich)

theorem direct_exact {s : Mixed} {ports : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2) (hit : direct s ports = some g) (a : Nat → Bool) :
    g.eval a = true ↔ Extends s ports a := by
  obtain ⟨system,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have width : ProjectedPins.Binary (s.2 ++ AffineWidthTwo.asCNF system) :=
    fun r hr => (List.mem_append.mp hr).elim (thin r) (AffineWidthTwo.asCNF_width system r)
  rw [boundary_exact width]
  exact (exists_congr (fun b => ((compiled_exact found b).and Iff.rfl).trans and_assoc)).trans
    (project_relative s ports a)

theorem direct_width {s : Mixed} {ports : Names} {g : CNF Nat}
    (hit : direct s ports = some g) : ProjectedPins.Binary g := by
  obtain ⟨system,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact boundary_width _ _

theorem direct_ready (s : Mixed) (ports : Names) :
    (direct s ports).isSome = true ↔ ∃ rows,AffineWidthTwo.Narrow rows ∧
      AffineWidthTwo.Equivalent (prepared s ports) rows := by
  simp only [direct,Option.isSome_map,AffineWidthTwo.replace_complete]


abbrev Report := Names × Option (CNF Nat)

def localDirect (s : Mixed) (out : Layout) (b : Names) : Option (CNF Nat) :=
  direct (piece s b) (boundary out.2.distinctVars b)

def directory (s : Mixed) (out : Layout) : List Report :=
  out.1.map (fun b => (b,localDirect s out b))

def complete (rankCap phaseCap : Nat) (s : Mixed) (o : GuardImplicationTable.Oracle)
    (ns : Names) (r : Report) : Option (CNF Nat) :=
  r.2.orElse fun _ => SharedScaffold.packet rankCap phaseCap s o ns r.1

def build (rankCap phaseCap : Nat) (s : Mixed) (out : Layout) : List (Option (CNF Nat)) :=
  let rs := directory s out
  if rs.all (fun r => r.2.isSome) then rs.map Prod.snd else
    let o := Table.build out.2
    rs.map (complete rankCap phaseCap s o out.2.distinctVars)

def compile (rankCap phaseCap : Nat) (s : Mixed) : Option (CNF Nat) :=
  if s.2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve s.1 then
      let out := layout s
      Context.finish out.2 (build rankCap phaseCap s out)
    else some [[]]
  else none

def attempt (rankCap phaseCap : Nat) (s : Mixed) : Option Bool :=
  (compile rankCap phaseCap s).map fun g => !(Table.build g).1

theorem build_direct (k cap : Nat) {s : Mixed} {out : Layout}
    (ready : ∀ b ∈ out.1, (localDirect s out b).isSome = true) :
    build k cap s out = out.1.map (localDirect s out) := by
  have all : ((directory s out).all fun r => r.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b,listed,rfl⟩ := List.mem_map.mp hr
    exact ready b listed
  simp only [build,all,ite_true]
  simp only [directory,List.map_map]
  rfl

theorem attempt_isSome_of_direct (k cap : Nat) {s : Mixed} (thin : ProjectedPins.Binary s.2)
    (ready : ∀ b ∈ (layout s).1, (localDirect s (layout s) b).isSome = true) :
    (attempt k cap s).isSome = true := by
  have width : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true_eq.mpr (thin r hr))
  have all : (((layout s).1.map (localDirect s (layout s))).all Option.isSome) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b,listed,rfl⟩ := List.mem_map.mp hr
    exact ready b listed
  by_cases live : XORSAT.solve s.1 = true
  · simp only [attempt,compile,width,live,ite_true,build_direct k cap ready,Context.finish,all,
      Option.map_some,Option.isSome_some]
  · simp [attempt,compile,width,live]

theorem build_eq (k cap : Nat) (s : Mixed) (out : Layout) :
    build k cap s out = out.1.map (fun b => complete k cap s (Table.build out.2) out.2.distinctVars
      (b,localDirect s out b)) := by
  dsimp only [build]
  split
  · rename_i all
    simp only [directory,List.map_map]
    apply List.map_congr_left
    intro b listed
    have ready := List.all_eq_true.mp all (b,localDirect s out b) (List.mem_map_of_mem listed)
    cases hit : localDirect s out b with
    | none => simp [hit] at ready
    | some g => simp [complete,hit]
  · simp only [directory,List.map_map]
    rfl

private theorem chosen_exact {k cap : Nat} {s : Mixed} {b : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2)
    (hit : complete k cap s (Table.build (layout s).2) (layout s).2.distinctVars
      (b,localDirect s (layout s) b) = some g) {a : Nat → Bool} (base : (layout s).2.eval a = true) :
    g.eval a = true ↔ Extends (piece s b) (boundary (layout s).2.distinctVars b) a := by
  cases h : localDirect s (layout s) b with
  | some verdict =>
    have eq : verdict = g := by simpa [complete,h] using hit
    subst g
    exact direct_exact (piece_width thin b) h a
  | none =>
    have got : SharedScaffold.inspect k cap (Table.build (layout s).2)
        (piece s b) (boundary (layout s).2.distinctVars b) = some g := by
      simpa [complete,h,SharedScaffold.packet] using hit
    rw [SharedScaffold.inspect_eq k cap (cross_width thin)] at got
    exact LocalRank.inspect_exact got (cross_width thin) (piece_width thin b) base

private theorem chosen_width {k cap : Nat} {s : Mixed} {b : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2)
    (hit : complete k cap s (Table.build (layout s).2) (layout s).2.distinctVars
      (b,localDirect s (layout s) b) = some g) : ProjectedPins.Binary g := by
  cases h : localDirect s (layout s) b with
  | some verdict =>
    have eq : verdict = g := by simpa [complete,h] using hit
    subst g
    exact direct_width h
  | none =>
    have got : SharedScaffold.inspect k cap (Table.build (layout s).2)
        (piece s b) (boundary (layout s).2.distinctVars b) = some g := by
      simpa [complete,h,SharedScaffold.packet] using hit
    rw [SharedScaffold.inspect_eq k cap (cross_width thin)] at got
    exact LocalRank.inspect_width got

theorem finish_spec {k cap : Nat} {s : Mixed} {g : CNF Nat} (thin : ProjectedPins.Binary s.2)
    (live : XORSAT.Satisfiable s.1)
    (hit : Context.finish (layout s).2 (build k cap s (layout s)) = some g) :
    ProjectedPins.Binary g ∧ (g.Satisfiable ↔ AffineClauseVolume.Satisfiable s) := by
  let frame := layout s
  let reply (b : Names) := complete k cap s (Table.build frame.2) frame.2.distinctVars (b,localDirect s frame b)
  let reports := frame.1.map reply
  rw [build_eq] at hit
  change Context.finish frame.2 reports = some g at hit
  unfold Context.finish at hit
  split at hit
  · rename_i all
    obtain rfl := Option.some.inj hit
    let extras := reports.filterMap id
    have covered {c : CNF Nat} (used : c ∈ extras) : ∃ b ∈ frame.1,reply b = some c := by
      obtain ⟨o,listed,h⟩ := List.mem_filterMap.mp used
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp listed
      exact ⟨b,hb,h⟩
    constructor
    · intro r used
      rcases List.mem_append.mp used with scaffold | local_
      · exact cross_width thin r scaffold
      · obtain ⟨c,hc,hr⟩ := List.mem_flatten.mp local_
        obtain ⟨b,_,hit⟩ := covered hc
        exact chosen_width thin hit r hr
    · rw [← regional_sat s live]
      apply exists_congr
      intro a
      constructor
      · intro good
        have rows := (CNF.eval_eq_true_iff ..).mp good
        have base : frame.2.eval a = true := (CNF.eval_eq_true_iff ..).mpr
          (fun r hr => rows r (List.mem_append_left _ hr))
        refine ⟨base,fun b hb => ?_⟩
        have listed : reply b ∈ reports := List.mem_map_of_mem hb
        obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ listed)
        have added : c ∈ extras := List.mem_filterMap.mpr ⟨_,listed,found⟩
        exact (chosen_exact thin found base).mp ((CNF.eval_eq_true_iff ..).mpr
          (fun r hr => rows r (List.mem_append_right _ (List.mem_flatten.mpr ⟨c,added,hr⟩))))
      · rintro ⟨base,local_⟩
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        rcases List.mem_append.mp hr with outer | inner
        · exact (CNF.eval_eq_true_iff ..).mp base r outer
        · obtain ⟨c,hc,inside⟩ := List.mem_flatten.mp inner
          obtain ⟨b,hb,found⟩ := covered hc
          exact (CNF.eval_eq_true_iff ..).mp ((chosen_exact thin found base).mpr (local_ b hb)) r inside
  · contradiction

theorem compile_spec {k cap : Nat} {s : Mixed} {g : CNF Nat} (hit : compile k cap s = some g) :
    ProjectedPins.Binary g ∧ (g.Satisfiable ↔ AffineClauseVolume.Satisfiable s) := by
  by_cases width : s.2.all AffineBinaryAbsorption.binary = true
  · have thin : ProjectedPins.Binary s.2 := fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp width r hr)
    by_cases good : XORSAT.solve s.1 = true
    · exact finish_spec thin ((XORSAT.solve_eq_true_iff _).mp good)
        (by simpa only [compile,width,good,ite_true] using hit)
    · obtain rfl : ([[]] : CNF Nat) = g := (Option.some.inj
        (by simpa only [compile,width,ite_true,ite_eq_right good] using hit))
      have no : ¬ AffineClauseVolume.Satisfiable s := fun ⟨a,affine,_⟩ =>
        good ((XORSAT.solve_eq_true_iff _).mpr ⟨a,affine⟩)
      refine ⟨?_,by simp [CNF.Satisfiable,CNF.eval_cons,no]⟩
      intro r used
      have eq : r = [] := List.mem_singleton.mp used
      simp [eq]
  · simp [compile,width] at hit

theorem attempt_exact {k cap : Nat} {s : Mixed} {b : Bool} (got : attempt k cap s = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable s := by
  obtain ⟨g,hit,rfl⟩ := Option.map_eq_some_iff.mp got
  have spec := compile_spec hit
  have conflict : (Table.build g).1 = true ↔ ¬ g.Satisfiable :=
    GuardImplicationTable.conflict_exact spec.1
  rw [Bool.not_eq_true',← Bool.not_eq_true,conflict,not_not,spec.2]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
