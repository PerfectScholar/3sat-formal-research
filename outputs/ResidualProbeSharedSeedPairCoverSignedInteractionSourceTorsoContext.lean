import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorso
import ResidualPhaseRelativeBorderPortChainProjectedPinsNative
import BinaryCoreSummary

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)

set_option maxHeartbeats 1300000

abbrev Pins := List Lit
abbrev Phases := List Pins

def rowYes (pins : Pins) (r : Clause Nat) : Bool := r.any pins.contains

def accepts (g : CNF Nat) (pins : Pins) : Bool := g.all (rowYes pins)

def select (phases : Phases) (bank : List (CNF Nat)) : Phases := phases.filter (phaseYes bank)

def hull (ports : Names) (positive : Phases) : CNF Nat :=
  (BinaryCoreSummary.catalog ports).filter fun r => positive.all (rowYes · r)

def summarize (ports : Names) (phases positive : Phases) : Option (CNF Nat) :=
  let g := hull ports positive
  if phases.all (fun pins => !accepts g pins || positive.contains pins) then some g else none

theorem row_yes_exact {ports : Names} {r : Clause Nat} (scope : ∀ l ∈ r, l.1 ∈ ports) (a : Nat → Bool) :
    rowYes (ports.map fun v => (v,a v)) r = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [rowYes,List.any_eq_true,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,used,yes⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    exact ⟨(v,a v),used,rfl⟩
  · rintro ⟨l,used,value⟩
    exact ⟨l,used,List.contains_iff_mem.mpr (List.mem_map.mpr
      ⟨l.1,scope l used,Prod.ext rfl value⟩)⟩

theorem accepts_exact {ports : Names} {g : CNF Nat} (scope : ∀ r ∈ g, ∀ l ∈ r, l.1 ∈ ports) (a : Nat → Bool) :
    accepts g (ports.map fun v => (v,a v)) = g.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts,List.all_eq_true,CNF.eval_eq_true_iff]
  exact forall_congr' fun r => forall_congr' fun used => by rw [row_yes_exact (scope r used) a]

theorem hull_shape (ports : Names) (positive : Phases) :
    ∀ r ∈ hull ports positive, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ ports :=
  fun _ used => (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp used).1

theorem hull_count (ports : Names) (positive : Phases) :
    (hull ports positive).length ≤ 1 + 2 * ports.length + 4 * ports.length ^ 2 := by
  rw [← BinaryCoreSummary.catalog_length]
  exact List.length_filter_le _ _

theorem hull_accepts {ports : Names} {positive : Phases} {pins : Pins} (yes : pins ∈ positive) :
    accepts (hull ports positive) pins = true := by
  apply List.all_eq_true.mpr
  intro r used
  exact List.all_eq_true.mp (List.mem_filter.mp used).2 _ yes

theorem summarize_output {ports : Names} {phases positive : Phases} {g : CNF Nat}
    (found : summarize ports phases positive = some g) :
    g = hull ports positive ∧ ∀ pins ∈ phases, accepts g pins = true ↔ pins ∈ positive := by
  simp only [summarize] at found
  split at found
  · rename_i passed
    obtain rfl := Option.some.inj found
    refine ⟨rfl,fun pins used => ⟨fun yes => ?_,hull_accepts⟩⟩
    have answer := List.all_eq_true.mp passed pins used
    simpa [yes] using answer
  · contradiction

theorem hull_implies {ports : Names} {positive : Phases} {g : CNF Nat}
    (shape : ∀ r ∈ g, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ ports)
    (valid : ∀ pins ∈ positive, accepts g pins = true) {p : Pins}
    (allowed : accepts (hull ports positive) p = true) : accepts g p = true := by
  apply List.all_eq_true.mpr
  intro r used
  have kept : r ∈ hull ports positive := List.mem_filter.mpr
    ⟨(BinaryCoreSummary.catalog_spec _ _).mpr (shape r used),
      List.all_eq_true.mpr fun pins yes => List.all_eq_true.mp (valid pins yes) r used⟩
  exact List.all_eq_true.mp allowed r kept

theorem summarize_iff {ports : Names} {phases positive : Phases} (included : positive ⊆ phases) :
    (summarize ports phases positive).isSome = true ↔
      ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ ports) ∧
        ∀ pins ∈ phases, accepts g pins = true ↔ pins ∈ positive := by
  constructor
  · intro found
    cases tested : summarize ports phases positive with
    | none => simp [tested] at found
    | some g =>
      obtain ⟨rfl,exactOn⟩ := summarize_output tested
      exact ⟨_,hull_shape _ _,exactOn⟩
  · rintro ⟨g,shape,exactOn⟩
    have ready : phases.all (fun pins => !accepts (hull ports positive) pins || positive.contains pins) = true := by
      apply List.all_eq_true.mpr
      intro pins used
      cases hit : accepts (hull ports positive) pins with
      | false => simp
      | true =>
        have yes := (exactOn pins used).mp (hull_implies shape (fun p hp => (exactOn p (included hp)).mpr hp) hit)
        simp [yes]
    simp only [summarize,ready,ite_true,Option.isSome_some]

def read (cap : Nat) (base f : CNF Nat) (ports : Names) : Option (Phases × Phases) :=
  (ProjectedPins.run (base,cap) ports).bind fun phases =>
    (SourceBackdoor.choose f).map fun xs => (phases,select phases (bodies f (interior ports xs)))

theorem read_data {cap : Nat} {base f : CNF Nat} {ports : Names} {table : Phases × Phases}
    (found : read cap base f ports = some table) :
    ∃ xs, ProjectedPins.run (base,cap) ports = some table.1 ∧ SourceBackdoor.choose f = some xs ∧
      table.2 = select table.1 (bodies f (interior ports xs)) := by
  unfold read at found
  obtain ⟨phases,listed,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨xs,picked,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨xs,listed,picked,rfl⟩

theorem read_projection {cap : Nat} {base f : CNF Nat} {ports : Names} {table : Phases × Phases}
    (found : read cap base f ports = some table) (thin : ProjectedPins.Binary base) :
    table.1 = ProjectedPins.projection base ports ∧ table.1.length ≤ cap ∧ table.2 ⊆ table.1 := by
  obtain ⟨_,listed,_,eq⟩ := read_data found
  obtain ⟨projection,count⟩ := ProjectedPins.run_some thin listed
  exact ⟨projection,count,fun p hp => (List.mem_filter.mp (eq ▸ hp)).1⟩

theorem read_positive_iff {cap : Nat} {base f : CNF Nat} {ports : Names} {table : Phases × Phases}
    (found : read cap base f ports = some table) (thin : ProjectedPins.Binary base)
    (wide : ∀ r ∈ f, r.length ≤ 3) (distinct : ports.Nodup)
    {a : Nat → Bool} (baseModel : base.eval a = true) :
    (ports.map fun v => (v,a v)) ∈ table.2 ↔
      ∃ w : Nat → Bool, f.eval w = true ∧ ∀ v ∈ ports, w v = a v := by
  obtain ⟨xs,listed,chosen,eq⟩ := read_data found
  let pins := ports.map fun v => (v,a v)
  have present : pins ∈ table.1 := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ports pins).mpr ⟨a,baseModel,rfl⟩
  have names : pins.map Prod.fst = ports := by simp [pins,List.map_map,Function.comp_def]
  have plan := SourceBackdoor.search_sound chosen
  rw [eq,select,List.mem_filter,and_iff_right present,phase_exact wide plan.1 plan.2 names distinct]
  have fixed (w : Nat → Bool) : (∀ l ∈ pins, w l.1 = l.2) ↔ ∀ v ∈ ports, w v = a v := by
    simp [pins]
  simp only [fixed]

def inspect (cap : Nat) (base f : CNF Nat) (ports : Names) : Option (CNF Nat) :=
  (read cap base f ports).bind fun table => summarize ports table.1 table.2

theorem inspect_data {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) :
    ∃ phases xs, ProjectedPins.run (base,cap) ports = some phases ∧ SourceBackdoor.choose f = some xs ∧
      summarize ports phases (select phases (bodies f (interior ports xs))) = some g := by
  unfold inspect at found
  obtain ⟨table,seen,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨xs,listed,chosen,eq⟩ := read_data seen
  exact ⟨table.1,xs,listed,chosen,eq ▸ rest⟩

theorem inspect_counts {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) :
    ∃ phases xs, ProjectedPins.run (base,cap) ports = some phases ∧
      SourceBackdoor.choose f = some xs ∧ phases.length ≤ cap ∧
      (bodies f (interior ports xs)).length ≤ f.length + 1 ∧
      g.length ≤ 1 + 2 * ports.length + 4 * ports.length ^ 2 := by
  obtain ⟨phases,xs,listed,chosen,done⟩ := inspect_data found
  have count := (ProjectedPins.run_shape listed).1
  obtain ⟨rfl,_⟩ := summarize_output done
  exact ⟨phases,xs,listed,chosen,count,bodies_count _ _,hull_count _ _⟩

theorem inspect_width {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) : ∀ r ∈ g, r.length ≤ 2 := by
  obtain ⟨_,_,_,_,hg⟩ := inspect_data found
  obtain ⟨rfl,_⟩ := summarize_output hg
  exact fun r used => (hull_shape _ _ r used).1

theorem inspect_exact {cap : Nat} {base f : CNF Nat} {ports : Names} {g : CNF Nat}
    (found : inspect cap base f ports = some g) (thin : ProjectedPins.Binary base)
    (wide : ∀ r ∈ f, r.length ≤ 3) (distinct : ports.Nodup)
    {a : Nat → Bool} (baseModel : base.eval a = true) :
    g.eval a = true ↔ ∃ w : Nat → Bool, f.eval w = true ∧ ∀ v ∈ ports, w v = a v := by
  obtain ⟨table,listed,done⟩ := Option.bind_eq_some_iff.mp found
  let pins := ports.map fun v => (v,a v)
  have present : pins ∈ table.1 := (read_projection listed thin).1.symm ▸
    (ProjectedPins.projection_exact thin ports pins).mpr ⟨a,baseModel,rfl⟩
  obtain ⟨eq,exactOn⟩ := summarize_output done
  have scope : ∀ r ∈ g, ∀ l ∈ r, l.1 ∈ ports := fun r used => (hull_shape ports _ r (eq ▸ used)).2
  rw [← accepts_exact scope a,exactOn pins present]
  exact read_positive_iff listed thin wide distinct baseModel

def packet (cap : Nat) (base triples : CNF Nat) (global block : Names) : Option (CNF Nat) :=
  inspect cap base (localRows triples block) (boundary global block)

def build (cap : Nat) (base triples : CNF Nat) (global : Names) : List (Option (CNF Nat)) :=
  (regions triples).map (packet cap base triples global)

def finish (base : CNF Nat) (reports : List (Option (CNF Nat))) : Option (CNF Nat) :=
  if reports.all Option.isSome then some (assemble base reports) else none

def compile (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  if SourceBackdoor.narrow f then
    let base := binaryRows f
    finish base (build cap base (ternary f) base.distinctVars)
  else none

theorem compile_spec {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g) :
    (∀ r ∈ f, r.length ≤ 3) ∧
    (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars).all Option.isSome = true ∧
    g = assemble (binaryRows f) (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars) := by
  by_cases wide : SourceBackdoor.narrow f = true
  · simp only [compile,wide,ite_true,finish] at found
    split at found
    · exact ⟨(SourceBackdoor.narrow_iff _).mp wide,by assumption,(Option.some.inj found).symm⟩
    · contradiction
  · simp [compile,wide] at found

theorem compile_width {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g) : ∀ r ∈ g, r.length ≤ 2 := by
  obtain ⟨_,_,rfl⟩ := compile_spec found
  intro r hr
  rcases List.mem_append.mp hr with base | summary
  · exact (mem_binary.mp base).2
  · obtain ⟨out,used,contains⟩ := List.mem_flatten.mp summary
    have listed : some out ∈ build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars := by
      simpa using List.mem_filterMap.mp used
    obtain ⟨b,_,ready⟩ := List.mem_map.mp listed
    exact inspect_width ready r contains

theorem compile_exact {cap : Nat} {f g : CNF Nat} (found : compile cap f = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨wide,ready,rfl⟩ := compile_spec found
  refine assemble_packet_exact f wide _ ready ?_
  intro b hb out test a baseModel
  exact inspect_exact test (fun r hr => (mem_binary.mp hr).2)
    (fun r hr => (ternary_mem.mp (mem_local.mp hr).1).2.le) ((region_unique hb).filter _) baseModel

def attempt (cap : Nat) (f : CNF Nat) : Option Bool := (compile cap f).map TwoSAT.solve

theorem attempt_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : attempt cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,compiled,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (TwoSAT.solve_eq_true_iff_mem _).trans
    (mem_TwoSAT.trans ((and_iff_right (compile_width compiled)).trans (compile_exact compiled)))

def fromSAT (cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (SourceTorso.attempt f).orElse fun _ => (attempt cap f).orElse fun _ => SourceBackdoor.fromSAT oldCap f

theorem from_sat_exact {cap oldCap : Nat} {f : CNF Nat} {b : Bool} (found : fromSAT cap oldCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : SourceTorso.attempt f with
  | some _ =>
    have yes : SourceTorso.attempt f = some b := old.trans (by simpa [fromSAT,old] using found)
    exact SourceTorso.attempt_exact yes
  | none =>
    cases fresh : attempt cap f with
    | some _ =>
      have yes : attempt cap f = some b := fresh.trans (by simpa [fromSAT,old,fresh] using found)
      exact attempt_exact yes
    | none => exact SourceBackdoor.from_sat_exact (by simpa [fromSAT,old,fresh] using found)

theorem preserves_answer {cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : SourceTorso.fromSAT oldCap f = some b) : fromSAT cap oldCap f = some b := by
  have same {a : Bool} (ok : a = true ↔ f.Satisfiable) : a = b :=
    Bool.eq_iff_iff.mpr (ok.trans (SourceTorso.from_sat_exact old).symm)
  cases h : SourceTorso.attempt f with
  | some a => simp [fromSAT,h,same (SourceTorso.attempt_exact h)]
  | none =>
    cases x : attempt cap f with
    | some a => simp [fromSAT,h,x,same (attempt_exact x)]
    | none =>
      have prior : SourceBackdoor.fromSAT oldCap f = some b := by simpa [SourceTorso.fromSAT,h] using old
      simp [fromSAT,h,x,prior]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
