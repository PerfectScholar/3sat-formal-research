import ResidualBinaryTorsoCoveringComponents
import ResidualPositiveWitnessActualDirectStars

/-! A pair covering all width-three rows settles its four phases.
The component-aware solver runs after the actual covering and direct-star path. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases

open Cslib.Logic.PL Cslib.Complexity
open _root_.CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces Piece)

set_option maxHeartbeats 1450000

def Hits (p : Ends) (r : Clause Nat) : Prop := ∃ l ∈ r,l.1 = p.1 ∨ l.1 = p.2

def WidthThree (f : CNF Nat) : Prop := ∀ r ∈ f,r.length ≤ 3

def Covered (f : CNF Nat) : Prop :=
  ∃ p ∈ schedule f,∀ r ∈ f,r.length = 3 → Hits p r

private theorem restrict_size {f : CNF Nat} {x : Nat} {b : Bool} {r : Clause Nat}
    (used : r ∈ f.restrict x b) : ∃ q ∈ f,r.length ≤ q.length := by
  obtain ⟨q,hq,_,rfl⟩ := CNF.mem_restrict.mp used
  exact ⟨q,hq,List.length_filter_le ..⟩

private theorem filter_pin_strict {r : Clause Nat} {x : Nat} {b : Bool}
    (survives : (x,b) ∉ r) {l : Literal Nat} (used : l ∈ r) (name : l.1 = x) :
    (r.filter fun q => decide (q ≠ (x,!b))).length < r.length := by
  obtain ⟨v,s⟩ := l
  change v = x at name
  subst v
  have removes : (x,!b) ∈ r := by cases b <;> cases s <;> simp_all
  exact List.length_filter_lt_length_iff_exists.mpr ⟨_,removes,by simp⟩

private theorem filter_pin_absent {r : Clause Nat} {x : Nat} {b : Bool}
    (outside : ¬ ∃ l ∈ r,l.1 = x) :
    r.filter (fun q => decide (q ≠ (x,!b))) = r := by
  apply List.filter_eq_self.mpr
  intro l used
  exact decide_eq_true (fun same => outside ⟨l,used,congrArg Prod.fst same⟩)

theorem covering_cofactor_binary {f : CNF Nat} (width : WidthThree f) {p : Ends}
    (cover : ∀ r ∈ f,r.length = 3 → Hits p r) (b : Bits) :
    ∀ r ∈ cofactor (f,assign (p,b)),r.length ≤ 2 := by
  have phaseEq : cofactor (f,assign (p,b)) = (f.restrict p.1 b.1).restrict p.2 b.2 := by
    simp [cofactor,assign]
  rw [phaseEq]
  intro r used
  obtain ⟨mid,inMid,secondSafe,second⟩ := CNF.mem_restrict.mp used
  obtain ⟨src,inSrc,firstSafe,first⟩ := CNF.mem_restrict.mp inMid
  have firstBound : mid.length ≤ src.length := by rw [← first]; exact List.length_filter_le ..
  have secondBound : r.length ≤ mid.length := by rw [← second]; exact List.length_filter_le ..
  by_cases short : src.length ≤ 2
  · exact secondBound.trans (firstBound.trans short)
  have three : src.length = 3 := by have := width src inSrc; omega
  by_cases left : ∃ l ∈ src,l.1 = p.1
  · obtain ⟨l,hl,tag⟩ := left
    have strict := filter_pin_strict firstSafe hl tag
    rw [first] at strict
    omega
  · have same : mid = src := first.symm.trans (filter_pin_absent left)
    obtain ⟨l,hl,tag⟩ := cover src inSrc three
    have right : l.1 = p.2 := tag.resolve_left (fun eq => left ⟨l,hl,eq⟩)
    have strict := filter_pin_strict secondSafe (same.symm ▸ hl) right
    rw [second,same] at strict
    omega

private theorem restrict_sub {f g : CNF Nat} (included : f ⊆ g) (v : Nat) (b : Bool) :
    f.restrict v b ⊆ g.restrict v b := by
  intro r hr
  obtain ⟨q,seen,denied,eq⟩ := CNF.mem_restrict.mp hr
  exact CNF.mem_restrict.mpr ⟨q,included seen,denied,eq⟩

theorem compiled_of_binary_cofactor {f : CNF Nat} {s : SeedPair}
    (binary : ∀ r ∈ cofactor (f,s),r.length ≤ 2) :
    ∀ r ∈ CompletePhase.compiled f s,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with unit | clauses
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    exact Nat.le_succ 1
  · have rows := (ImpliedRows.trim_sublist _).subset clauses
    obtain ⟨q,old,rfl⟩ := List.mem_map.mp rows
    have smaller : cofactor (widePart f,s) ⊆ cofactor (f,s) :=
      restrict_sub (restrict_sub (fun x hx => (List.mem_filter.mp hx).1) _ _) _ _
    exact (List.length_filter_le ..).trans (binary q (smaller old))

theorem covering_pair_decides {f : CNF Nat} (width : WidthThree f) {p : Ends}
    (cover : ∀ r ∈ f,r.length = 3 → Hits p r) :
    ∃ b : Bool,pairAnswer (prepare f,p) = some b := by
  have each (b : Bits) : ∃ answer,phase (prepare f,assign (p,b)) = some answer := by
    obtain ⟨answer,hit⟩ := CompletePhase.solve_finds_answer
      (compiled_of_binary_cofactor (covering_cofactor_binary width cover b))
    exact ⟨answer,phase_retains hit⟩
  by_cases yes : ∃ b ∈ TwoTerminal.bits,phase (prepare f,assign (p,b)) = some true
  · exact ⟨true,(pair_true_iff f p).mpr yes⟩
  · refine ⟨false,(pair_false_iff f p).mpr ?_⟩
    intro b seen
    obtain ⟨result,reply⟩ := each b
    cases result
    · exact reply
    · exact (yes ⟨b,seen,reply⟩).elim

theorem scheduled_cover_decides {f : CNF Nat} (width : WidthThree f) (covers : Covered f) :
    ∃ answer : Bool,solve f = some answer := by
  cases chosen : solve f with
  | some b => exact ⟨b,rfl⟩
  | none =>
    have openFirst : TwoTerminal.finishBinary f = none := by
      cases h : TwoTerminal.finishBinary f
      · rfl
      · simp [solve,h] at chosen
    obtain ⟨p,seen,cover⟩ := covers
    obtain ⟨b,answered⟩ := covering_pair_decides width cover
    have openPair := (solve_none_iff openFirst).mp chosen p seen
    rw [openPair] at answered
    cases answered

theorem narrow_decides {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) :
    ∃ answer : Bool,solve f = some answer := by
  have pass : f.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r used => decide_eq_true (width r used)
  have first : TwoTerminal.finishBinary f = some (TwoSAT.solve f) := by
    unfold TwoTerminal.finishBinary
    exact ite_eq_left pass
  exact ⟨TwoSAT.solve f,by simp only [solve,first]⟩

theorem component_covers_decide {f : CNF Nat} (width : WidthThree f)
    (many : 1 < (pieces f).length)
    (covers : ∀ p ∈ pieces f,(∀ r ∈ p.2,r.length ≤ 2) ∨ Covered p.2) :
    ∃ answer : Bool,Components.solve f = some answer := by
  apply Components.components_suffice many
  intro p used
  rcases (covers p used) with binary | pair
  · obtain ⟨b,answer⟩ := narrow_decides binary
    simp [answer]
  · have pieceWidth : WidthThree p.2 := by
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
      exact fun r localRow => width r (TwoTerminal.mem_local.mp localRow).1
    obtain ⟨b,answer⟩ := scheduled_cover_decides pieceWidth pair
    simp [answer]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)
open CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars (direct emit table center)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
  (WidthThree Covered component_covers_decide scheduled_cover_decides)

local notation "solveLocalPhases" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components.solve
local notation "solveLocalSound" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components.solve_sound
local notation "solveLocalPoly" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components.solve_poly
local notation "solveLocalRetains" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components.solve_retains

set_option maxHeartbeats 1450000

def withPhaseCover (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => solveLocalPhases (directHardResidual g f))

theorem direct_width_three {body : CNF Nat} (names : List Nat) (rawWidth : WidthThree body) :
    WidthThree (direct (body,names)) := by
  intro r used
  change r ∈ TwoTerminal.outsideRows body names ++
    (body.filter (center names)).map (emit (table (body,names))) at used
  rcases List.mem_append.mp used with header | rewritten
  · exact rawWidth r ((TwoTerminal.mem_outside (f := body) (inside := names)).mp header).1
  · obtain ⟨q,member,rfl⟩ := List.mem_map.mp rewritten
    have prior := rawWidth q (List.mem_filter.mp member).1
    unfold emit
    exact (List.dedup_sublist _).length_le.trans (by rw [List.length_map]; exact prior)

attribute [local irreducible] hardResidual directHardResidual in
theorem actual_direct_width (g : Gadget) (f : CNF Nat) : WidthThree (directHardResidual g f) := by
  have width : WidthThree (hardResidual g f) := by
    unfold hardResidual
    exact residual_width g g.formula.numVars (Barrier.source_shape f).1 le_rfl
  rw [hard_residual_uses_table]
  exact direct_width_three (TwoTerminal.SignedIncidence.PositiveWitness.targets (hardResidual g f)) width

theorem phase_cover_retains {g : Gadget} {f : CNF Nat} {b : Bool}
    (prior : hardCoveringResult g f = some b) : withPhaseCover g f = some b := by
  simp only [withPhaseCover,prior,Option.orElse_some]

theorem phase_cover_sound {g : Gadget} {f : CNF Nat} {b : Bool}
    (out : withPhaseCover g f = some b) : b = true ↔ f ∈ EUThreeSAT := by
  cases prior : hardCoveringResult g f with
  | none =>
    have hit : solveLocalPhases (directHardResidual g f) = some b := by
      simpa only [withPhaseCover,prior,Option.orElse_none] using out
    exact (solveLocalSound hit).trans (hard_table_exact g f)
  | some old =>
    have eq : old = b := by simpa only [withPhaseCover,prior,Option.orElse_some,Option.some.injEq] using out
    exact eq ▸ hard_covering_result_exact prior

theorem phase_cover_open_iff (g : Gadget) (f : CNF Nat) :
    withPhaseCover g f = none ↔
      hardCoveringResult g f = none ∧ solveLocalPhases (directHardResidual g f) = none := by
  cases prior : hardCoveringResult g f <;> simp [withPhaseCover,prior]

private theorem phase_cover_of_local_answer {g : Gadget} {f : CNF Nat} {b : Bool}
    (decided : solveLocalPhases (directHardResidual g f) = some b) :
    ∃ answer : Bool,withPhaseCover g f = some answer := by
  cases prior : hardCoveringResult g f
  · exact ⟨b,by simp [withPhaseCover,prior,decided]⟩
  · exact ⟨_,phase_cover_retains prior⟩

theorem phase_cover_of_scheduled_cover {g : Gadget} {f : CNF Nat}
    (covers : Covered (directHardResidual g f)) :
    ∃ answer : Bool,withPhaseCover g f = some answer := by
  obtain ⟨b,decided⟩ := scheduled_cover_decides (actual_direct_width g f) covers
  exact phase_cover_of_local_answer (solveLocalRetains decided)

theorem phase_cover_of_component_covers {g : Gadget} {f : CNF Nat}
    (many : 1 < (pieces (directHardResidual g f)).length)
    (covers : ∀ p ∈ pieces (directHardResidual g f),(∀ r ∈ p.2,r.length ≤ 2) ∨ Covered p.2) :
    ∃ answer : Bool,withPhaseCover g f = some answer := by
  obtain ⟨b,decided⟩ := component_covers_decide (actual_direct_width g f) many covers
  exact phase_cover_of_local_answer decided

attribute [local irreducible] hardCoveringResult directHardResidual ComputableInPolyTime encList encPair in
theorem phase_cover_poly (g : Gadget) :
    ComputableInPolyTime (withPhaseCover g) encCNF (encOption encBool) := by
  have resume := ComputableInPolyTime.comp solveLocalPoly (hard_table_poly g)
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (hard_covering_result_poly g) resume ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq (fun f => by unfold withPhaseCover; cases hardCoveringResult g f <;> rfl)

theorem P_eq_NP_of_phase_coverage (g : Gadget)
    (covers : ∀ f,hardCoveringResult g f = none → (solveLocalPhases (directHardResidual g f)).isSome = true)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let ask (r : CNF Nat) := (solveLocalPhases r).getD false
  have cost : ComputableInPolyTime ask encCNF encBool :=
    optionGetDWithInput solveLocalPoly (const false)
  apply P_eq_NP_of_unresolved_table_solver g ask cost _ enc
  intro f prior
  have hit := covers f prior
  cases result : solveLocalPhases (directHardResidual g f) with
  | none => simp [result] at hit
  | some b =>
    have correct := solveLocalSound result
    simpa only [ask,result,Option.getD_some] using correct

theorem P_eq_NP_of_residual_pair_covers (g : Gadget)
    (covers : ∀ f,hardCoveringResult g f = none →
      Covered (directHardResidual g f) ∨
        (1 < (pieces (directHardResidual g f)).length ∧
          ∀ p ∈ pieces (directHardResidual g f),(∀ r ∈ p.2,r.length ≤ 2) ∨ Covered p.2))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_phase_coverage g _ enc
  intro f old
  have decided : ∃ b : Bool,withPhaseCover g f = some b := by
    rcases covers f old with whole | ⟨many,each⟩
    · exact phase_cover_of_scheduled_cover whole
    · exact phase_cover_of_component_covers many each
  obtain ⟨b,answer⟩ := decided
  have arrived : solveLocalPhases (directHardResidual g f) = some b := by
    simpa only [withPhaseCover,old,Option.orElse_none] using answer
  simp only [arrived,Option.isSome_some]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
