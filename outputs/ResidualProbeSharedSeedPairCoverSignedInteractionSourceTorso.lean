import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoPhase

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components
  (discover discover_mem catalogue_closed catalogue_ready)
open SourceBackdoor (Names Cover supports)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)

set_option maxHeartbeats 1600000

abbrev Setup := CNF Nat × Names

def binaryRows (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length ≤ 2)

theorem mem_binary {f : CNF Nat} {r : Clause Nat} : r ∈ binaryRows f ↔ r ∈ f ∧ r.length ≤ 2 := by
  simp [binaryRows]

def componentQuery (f : CNF Nat) : Trim.Query := (f,f.distinctVars)

def regions (f : CNF Nat) : List Names := discover (componentQuery f)

theorem region_cover {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) :
    ∃ b ∈ regions f, v ∈ b := by
  have present := CNF.mem_distinctVars.mpr live
  have active : v ∈ Blocks.active (componentQuery f) := Blocks.mem_active.mpr ⟨present,present⟩
  obtain ⟨b,hb,bv⟩ := Blocks.block_cover (k := ProjectionWidth.RelativeBorder.Search.fuel (componentQuery f)) active
  exact ⟨b,discover_mem.mpr hb,bv⟩

theorem region_agree {f : CNF Nat} {s t : Names} (hs : s ∈ regions f) (ht : t ∈ regions f)
    {v : Nat} (left : v ∈ s) (right : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready _) (discover_mem.mp hs) (discover_mem.mp ht) left right

theorem region_unique {f : CNF Nat} {s : Names} (hs : s ∈ regions f) : s.Nodup :=
  Blocks.block_unique (discover_mem.mp hs)

theorem region_closed {f : CNF Nat} {s : Names} (hs : s ∈ regions f) {r : Clause Nat}
    (hr : r ∈ localRows f s) {l : Lit} (hl : l ∈ r) : l.1 ∈ s := by
  have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩)
  exact catalogue_closed (discover_mem.mp hs) r hr l hl live

def boundary (global block : Names) : Names := block.filter global.contains

theorem boundary_mem {global block : Names} {v : Nat} : v ∈ boundary global block ↔ v ∈ block ∧ v ∈ global := by
  simp [boundary]

def packet (s : Setup) (block : Names) : Option (CNF Nat) :=
  let f := localRows s.1 block
  let p := boundary s.2 block
  if p.length ≤ 2 then
    (SourceBackdoor.choose f).map fun xs => summarize p (bodies f (interior p xs))
  else none

theorem packet_iff {s : Setup} {block : Names} :
    (packet s block).isSome = true ↔
      (boundary s.2 block).length ≤ 2 ∧
        ∃ xs, Cover (supports (localRows s.1 block)) xs ∧ xs.length ≤ SourceBackdoor.budget (localRows s.1 block) := by
  by_cases small : (boundary s.2 block).length ≤ 2
  · have issue := SourceBackdoor.search_none_iff (supports (localRows s.1 block))
      (SourceBackdoor.budget (localRows s.1 block))
    change SourceBackdoor.choose (localRows s.1 block) = none ↔ _ at issue
    cases found : SourceBackdoor.choose (localRows s.1 block) with
    | none =>
      have no := issue.mp found
      simp [packet,small,found,no]
    | some xs =>
      have yes := SourceBackdoor.search_sound found
      exact iff_of_true (by simp [packet,small,found]) ⟨small,xs,yes⟩
  · simp [packet,small]

theorem packet_width {s : Setup} {block : Names} {out : CNF Nat} (found : packet s block = some out) :
    ∀ r ∈ out, r.length ≤ 2 := by
  by_cases fit : (boundary s.2 block).length ≤ 2
  · simp only [packet,ite_eq_left fit] at found
    obtain ⟨xs,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact summary_width _ _ fit
  · simp [packet,fit] at found

theorem packet_exact {s : Setup} {block : Names} {out : CNF Nat}
    (found : packet s block = some out) (wide : ∀ r ∈ s.1, r.length ≤ 3)
    (unique : block.Nodup) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,
      (localRows s.1 block).eval b = true ∧ ∀ v ∈ boundary s.2 block, b v = a v := by
  by_cases fit : (boundary s.2 block).length ≤ 2
  · simp only [packet,ite_eq_left fit] at found
    obtain ⟨xs,computed,rfl⟩ := Option.map_eq_some_iff.mp found
    have plan := SourceBackdoor.search_sound computed
    exact summarize_exact (fun r hr => wide r (mem_local.mp hr).1) plan.1 plan.2 fit (unique.filter _) a
  · simp [packet,fit] at found

def build (s : Setup) : List (Option (CNF Nat)) := (regions s.1).map (packet s)

def assemble (base : CNF Nat) (summaries : List (Option (CNF Nat))) : CNF Nat :=
  base ++ (summaries.filterMap id).flatten

def compileParts (base : CNF Nat) (s : Setup) : Option (CNF Nat) :=
  let out := build s
  if out.all Option.isSome then some (assemble base out) else none

def compile (f : CNF Nat) : Option (CNF Nat) :=
  if SourceBackdoor.narrow f then
    let base := binaryRows f
    compileParts base (ternary f,base.distinctVars)
  else none

theorem compile_spec {f g : CNF Nat} (found : compile f = some g) :
    SourceBackdoor.narrow f = true ∧
      (build (ternary f,(binaryRows f).distinctVars)).all Option.isSome = true ∧
      g = assemble (binaryRows f) (build (ternary f,(binaryRows f).distinctVars)) := by
  by_cases wide : SourceBackdoor.narrow f = true
  · simp only [compile,wide,ite_true,compileParts] at found
    by_cases ready : (build (ternary f,(binaryRows f).distinctVars)).all Option.isSome = true
    · simp only [ready,ite_true,Option.some.injEq] at found
      exact ⟨wide,ready,found.symm⟩
    · simp [ready] at found
  · simp [compile,wide] at found

theorem compile_width {f g : CNF Nat} (found : compile f = some g) : ∀ r ∈ g, r.length ≤ 2 := by
  obtain ⟨_,_,rfl⟩ := compile_spec found
  intro r hr
  rcases List.mem_append.mp hr with base | summary
  · exact (mem_binary.mp base).2
  · obtain ⟨out,used,contains⟩ := List.mem_flatten.mp summary
    have listed : some out ∈ build (ternary f,(binaryRows f).distinctVars) := by simpa using List.mem_filterMap.mp used
    obtain ⟨b,_,ready⟩ := List.mem_map.mp listed
    exact packet_width ready r contains

def RegionalModels (f : CNF Nat) (a : Nat → Bool) : Prop :=
  (binaryRows f).eval a = true ∧
    ∀ b ∈ regions (ternary f), ∃ w : Nat → Bool, (localRows (ternary f) b).eval w = true ∧
      ∀ v ∈ boundary (binaryRows f).distinctVars b, w v = a v

theorem regional_models_sat (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (∃ a, RegionalModels f a) ↔ f.Satisfiable := by
  let base := binaryRows f
  let s : Setup := (ternary f,base.distinctVars)
  constructor
  · rintro ⟨a,baseModel,localModel⟩
    classical
    let witness (b : Names) (hb : b ∈ regions s.1) := (localModel b hb).choose
    let covered (x : Nat) := ∃ b ∈ regions s.1, x ∈ b
    let glued : Nat → Bool := fun x =>
      if h : covered x then witness h.choose h.choose_spec.1 x else a x
    have agrees (b : Names) (hb : b ∈ regions s.1) (v : Nat) (inside : v ∈ b) :
        glued v = witness b hb v := by
      have known : covered v := ⟨b,hb,inside⟩
      have chosen : known.choose = b :=
        region_agree known.choose_spec.1 hb known.choose_spec.2 inside
      unfold glued
      rw [dite_eq_left known]
      simp [chosen]
    have onBase (v : Nat) (live : v ∈ s.2) : glued v = a v := by
      by_cases h : covered v
      · obtain ⟨b,hb,within⟩ := h
        rw [agrees b hb v within]
        exact (localModel b hb).choose_spec.2 v (boundary_mem.mpr ⟨within,live⟩)
      · simp [glued,h]
    refine ⟨glued,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro row used
    by_cases short : row.length ≤ 2
    · have br : row ∈ base := mem_binary.mpr ⟨used,short⟩
      have truth := (CNF.eval_eq_true_iff _ _).mp baseModel row br
      obtain ⟨l,hl,tt⟩ := (Clause.eval_eq_true_iff _ _).mp truth
      have vIn : l.1 ∈ s.2 := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨row,br,l.2,hl⟩)
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,(onBase _ vIn).trans tt⟩
    · have size : row.length = 3 := by have cap := wide row used; omega
      have wr : row ∈ s.1 := ternary_mem.mpr ⟨used,size⟩
      obtain ⟨lit,hl⟩ := List.exists_mem_of_ne_nil row (by intro h; simp [h] at size)
      obtain ⟨b,hb,vl⟩ := region_cover (CNF.mem_vars.mpr ⟨row,wr,lit.2,hl⟩)
      have localRow : row ∈ localRows s.1 b := mem_local.mpr ⟨wr,lit,hl,vl⟩
      have truth := (CNF.eval_eq_true_iff _ _).mp (localModel b hb).choose_spec.1 row localRow
      obtain ⟨l,hl,tt⟩ := (Clause.eval_eq_true_iff _ _).mp truth
      have inside := region_closed hb localRow hl
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,(agrees b hb _ inside).trans tt⟩
  · rintro ⟨a,model⟩
    have modelRows := (CNF.eval_eq_true_iff _ _).mp model
    refine ⟨a,(CNF.eval_eq_true_iff _ _).mpr fun r hr => modelRows r (mem_binary.mp hr).1,?_⟩
    intro b _
    exact ⟨a,(CNF.eval_eq_true_iff _ _).mpr fun r h =>
      modelRows r (ternary_mem.mp (mem_local.mp h).1).1,fun _ _ => rfl⟩

theorem assemble_packet_exact (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3)
    (probe : Names → Option (CNF Nat))
    (ready : ((regions (ternary f)).map probe).all Option.isSome = true)
    (packetLaw : ∀ b ∈ regions (ternary f), ∀ g, probe b = some g →
      ∀ a, (binaryRows f).eval a = true → (g.eval a = true ↔
        ∃ w : Nat → Bool, (localRows (ternary f) b).eval w = true ∧
          ∀ v ∈ boundary (binaryRows f).distinctVars b, w v = a v)) :
    (assemble (binaryRows f) ((regions (ternary f)).map probe)).Satisfiable ↔ f.Satisfiable := by
  let base := binaryRows f
  let s : Setup := (ternary f,base.distinctVars)
  let reports := (regions s.1).map probe
  let output := assemble base reports
  have summaries (b : Names) (hb : b ∈ regions s.1) :
      ∃ out, probe b = some out ∧ ∀ r ∈ out, r ∈ output := by
    have listed : probe b ∈ reports := List.mem_map_of_mem hb
    have ok : (probe b).isSome = true := List.all_eq_true.mp ready _ listed
    cases decided : probe b with
    | none => simp [decided] at ok
    | some out =>
      refine ⟨out,rfl,fun r hr => List.mem_append_right _ (List.mem_flatten.mpr ⟨out,?_,hr⟩)⟩
      exact List.mem_filterMap.mpr ⟨some out,decided ▸ listed,rfl⟩
  rw [← regional_models_sat f wide]
  change output.Satisfiable ↔ ∃ a, RegionalModels f a
  constructor
  · rintro ⟨a,answer⟩
    have solved := (CNF.eval_eq_true_iff _ _).mp answer
    have baseModel : base.eval a = true := (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
      solved r (List.mem_append_left _ hr)
    refine ⟨a,baseModel,?_⟩
    intro b hb
    obtain ⟨out,hout,outIn⟩ := summaries b hb
    have all : out.eval a = true := (CNF.eval_eq_true_iff _ _).mpr fun row hr =>
      solved row (outIn row hr)
    exact (packetLaw b hb out hout a baseModel).mp all
  · rintro ⟨a,baseModel,locals⟩
    refine ⟨a,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro row seen
    rcases List.mem_append.mp seen with short | added
    · exact (CNF.eval_eq_true_iff _ _).mp baseModel row short
    · obtain ⟨out,inReport,hr⟩ := List.mem_flatten.mp added
      have reported : some out ∈ reports := by simpa using List.mem_filterMap.mp inReport
      obtain ⟨b,hb,computed⟩ := List.mem_map.mp reported
      have valid := (packetLaw b hb out computed a baseModel).mpr (locals b hb)
      exact (CNF.eval_eq_true_iff _ _).mp valid row hr

private theorem assemble_exact (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3)
    (ready : (build (ternary f,(binaryRows f).distinctVars)).all Option.isSome = true) :
    (assemble (binaryRows f) (build (ternary f,(binaryRows f).distinctVars))).Satisfiable ↔ f.Satisfiable := by
  refine assemble_packet_exact f wide (packet (ternary f,(binaryRows f).distinctVars)) ready ?_
  intro b hb g found a _
  exact packet_exact found (fun r hr => (ternary_mem.mp hr).2.le) (region_unique hb) a

theorem compile_exact {f g : CNF Nat} (found : compile f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨wide,ready,rfl⟩ := compile_spec found
  exact assemble_exact f ((SourceBackdoor.narrow_iff f).mp wide) ready

theorem compile_total {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3)
    (fit : ∀ b ∈ regions (ternary f), (boundary (binaryRows f).distinctVars b).length ≤ 2)
    (cover : ∀ b ∈ regions (ternary f), ∃ xs, Cover (supports (localRows (ternary f) b)) xs ∧
      xs.length ≤ SourceBackdoor.budget (localRows (ternary f) b)) :
    ∃ g, compile f = some g := by
  have ready : (build (ternary f,(binaryRows f).distinctVars)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact packet_iff.mpr ⟨fit b hb,cover b hb⟩
  exact ⟨assemble (binaryRows f) (build (ternary f,(binaryRows f).distinctVars)),
    by simp [compile,compileParts,(SourceBackdoor.narrow_iff _).mpr wide,ready]⟩

def attempt (f : CNF Nat) : Option Bool := (compile f).map TwoSAT.solve

theorem attempt_exact {f : CNF Nat} {b : Bool} (found : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,compiled,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (TwoSAT.solve_eq_true_iff_mem _).trans
    (mem_TwoSAT.trans ((and_iff_right (compile_width compiled)).trans (compile_exact compiled)))

def fromSAT (oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt f).orElse fun _ => SourceBackdoor.fromSAT oldCap f

theorem from_sat_exact {oldCap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT oldCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : attempt f with
  | none => exact SourceBackdoor.from_sat_exact (by simpa [fromSAT,h] using answer)
  | some a =>
    have eq : a = b := by simpa [fromSAT,h] using answer
    subst b
    exact attempt_exact h

theorem preserves_answer {oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : SourceBackdoor.fromSAT oldCap f = some b) : fromSAT oldCap f = some b := by
  cases h : attempt f with
  | none => simp [fromSAT,h,old]
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (SourceBackdoor.from_sat_exact old).symm)
    simp [fromSAT,h,eq]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
