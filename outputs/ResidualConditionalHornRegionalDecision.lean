import ResidualConditionalHornRegional

namespace CanonicalResidual.ConditionalHornPairs.Regional

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open PhaseJoin.Cofactor.HornBlock
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions boundary region_unique)

set_option maxRecDepth 19500
set_option maxHeartbeats 3550000

def decideRegion (f : Rows) : Option Bool :=
  (Orientation.decideHorn f).orElse (fun _ => TwoPins.search f)

theorem decide_region_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) {b : Bool}
    (hit : decideRegion f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Orientation.decideHorn f with
  | some c =>
    have answer : Orientation.decideHorn f = some b :=
      prior.trans (by simpa only [decideRegion,prior,Option.orElse_some] using hit)
    exact ((Orientation.decideHorn_spec f b).mp answer).2
  | none =>
    exact TwoPins.search_exact width (by simpa only [decideRegion,prior,Option.orElse_none] using hit)

def words (ports : Names) : List (List Lit) :=
  (enumList (min ports.length 2)).map (ports.zip ·)

theorem words_count (p : Names) : (words p).length ≤ 4 := by
  simp only [words,List.length_map,Cslib.BitString.length_enumList]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)

theorem words_names {p : Names} (small : p.length ≤ 2) {pins : List Lit}
    (seen : pins ∈ words p) : pins.map Prod.fst = p := by
  obtain ⟨bits,used,rfl⟩ := List.mem_map.mp seen
  exact List.map_fst_zip (by simpa only [min_eq_left small] using (Cslib.BitString.mem_enumList.mp used).ge)

theorem matching_word {p : Names} (small : p.length ≤ 2) (a : Nat → Bool) :
    ∃ pins ∈ words p, ∀ l ∈ pins,a l.1 = l.2 := by
  let bits := p.map a
  have inWords : bits ∈ enumList (min p.length 2) := by
    exact Cslib.BitString.mem_enumList.mpr (by simp [bits,min_eq_left small])
  refine ⟨p.zip bits,List.mem_map.mpr ⟨bits,inWords,rfl⟩,?_⟩
  have eq : p.zip bits = p.map (fun v => (v,a v)) := by
    simpa [bits] using SourceBackdoor.model_zip p a []
  intro l used
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (eq ▸ used)
  rfl

theorem denial {pins : List Lit} (a : Nat → Bool) :
    (SourceTorso.deny pins).eval a = true ↔ ¬ ∀ l ∈ pins,a l.1 = l.2 := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,seen,yes⟩ all
    obtain ⟨old,held,rfl⟩ := List.mem_map.mp seen
    have same := all old held
    cases h : old.2 <;> simp [same,h] at yes
  · intro no
    push Not at no
    obtain ⟨l,seen,wrong⟩ := no
    exact ⟨(l.1,!l.2),List.mem_map_of_mem seen,Bool.eq_not_of_ne wrong⟩

def report (f : Rows) (pins : List Lit) : Option Rows :=
  (decideRegion (f.restrictList pins)).map (fun sat => if sat then [] else [SourceTorso.deny pins])

def localPacket (f : Rows) (ports : Names) : Option Rows :=
  if ports.length ≤ 2 then finishReports [] ((words ports).map (report f)) else none

private theorem restrict_width {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (pins : List Lit) :
    ∀ r ∈ f.restrictList pins,r.length ≤ 3 := by
  induction pins generalizing f with
  | nil => exact width
  | cons l pins ih =>
    change ∀ r ∈ (f.restrict l.1 l.2).restrictList pins,r.length ≤ 3
    apply ih
    intro r hit
    obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hit
    exact (List.length_filter_le ..).trans (width s hs)

theorem local_packet_exact {f g : Rows} {p : Names}
    (width : ∀ r ∈ f,r.length ≤ 3) (unique : p.Nodup) (hit : localPacket f p = some g)
    (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ p,b v = a v := by
  have small : p.length ≤ 2 := by
    by_contra no
    simp [localPacket,no] at hit
  have out : finishReports [] ((words p).map (report f)) = some g := by simpa [localPacket,small] using hit
  have exactReport {pins : List Lit} (seen : pins ∈ words p) {s : Rows}
      (got : report f pins = some s) :
      s.eval a = true ↔ ((∀ l ∈ pins,a l.1 = l.2) → ∃ b : Nat → Bool,
        (∀ l ∈ pins,b l.1 = l.2) ∧ f.eval b = true) := by
    obtain ⟨bit,computed,rfl⟩ := Option.map_eq_some_iff.mp got
    have names := words_names small seen
    have exactSat := (decide_region_exact (restrict_width width pins) computed).trans
      (CNF.satisfiable_restrictList_iff f (names.symm ▸ unique))
    cases bit with
    | true =>
      have yes := exactSat.mp rfl
      exact iff_of_true rfl (fun _ => yes)
    | false =>
      have no : ¬ ∃ b : Nat → Bool,(∀ l ∈ pins,b l.1 = l.2) ∧ f.eval b = true :=
        fun yes => Bool.noConfusion (exactSat.mpr yes)
      have single : CNF.eval a [SourceTorso.deny pins] = true ↔ (SourceTorso.deny pins).eval a = true := by
        simp
      change CNF.eval a [SourceTorso.deny pins] = true ↔ _
      rw [single,denial]
      exact ⟨fun wrong fixed => (wrong fixed).elim,fun good fixed => no (good fixed)⟩
  rw [finish_reports_eval out]
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨pins,seen,agree⟩ := matching_word small a
    have names := words_names small seen
    have ready : (report f pins).isSome = true :=
      List.all_eq_true.mp (reports_ready out) _ (List.mem_map_of_mem seen)
    cases chosen : report f pins with
    | none => simp [chosen] at ready
    | some s =>
      have yes := ok s (List.mem_map.mpr ⟨pins,seen,chosen⟩)
      obtain ⟨b,fixed,model⟩ := (exactReport seen chosen).mp yes agree
      refine ⟨b,model,fun v hv => ?_⟩
      obtain ⟨l,used,rfl⟩ := List.mem_map.mp (names.symm ▸ hv)
      exact (fixed l used).trans (agree l used).symm
  · rintro ⟨b,model,agreement⟩
    refine ⟨rfl,?_⟩
    intro s got
    obtain ⟨pins,seen,eq⟩ := List.mem_map.mp got
    have names := words_names small seen
    apply (exactReport seen eq).mpr
    intro valid
    exact ⟨b,fun l used => (agreement l.1 (names ▸ List.mem_map_of_mem used)).trans (valid l used),model⟩

theorem local_packet_width {f g : Rows} {p : Names} (hit : localPacket f p = some g) :
    ∀ r ∈ g,r.length ≤ 2 := by
  have small : p.length ≤ 2 := by
    by_contra no
    simp [localPacket,no] at hit
  have out : finishReports [] ((words p).map (report f)) = some g := by simpa [localPacket,small] using hit
  intro r hr
  obtain ⟨s,shown,seen⟩ := ((report_mem out r).mp hr).resolve_left (List.not_mem_nil)
  obtain ⟨pins,used,found⟩ := List.mem_map.mp shown
  obtain ⟨bit,_,rfl⟩ := Option.map_eq_some_iff.mp found
  cases bit with
  | true => exact (List.not_mem_nil seen).elim
  | false =>
    obtain rfl := List.mem_singleton.mp seen
    have len := congrArg List.length (words_names small used)
    simpa [SourceTorso.deny] using len.trans_le small

theorem local_packet_total {f : Rows} {p : Names} (small : p.length ≤ 2)
    (decides : ∀ pins ∈ words p,(decideRegion (f.restrictList pins)).isSome = true) :
    ∃ g,localPacket f p = some g := by
  have all : ((words p).map (report f)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨pins,seen,rfl⟩ := List.mem_map.mp hr
    simpa [report] using decides pins seen
  exact ⟨SourceTorso.assemble [] ((words p).map (report f)),by simp [localPacket,small,finishReports,all]⟩

def send (p : Parts) (b : Names) : Option Rows :=
  localPacket (localRows p.2 b) (boundary p.1.distinctVars b)

def batch (p : Parts) : List (Option Rows) := (regions p.2).map (send p)

def localQueries (p : Parts) : Nat :=
  ((regions p.2).map (fun b => (words (boundary p.1.distinctVars b)).length)).sum

theorem local_queries_le (p : Parts) : localQueries p ≤ 4 * (regions p.2).length := by
  have bound (groups : List Names) :
      (groups.map (fun b => (words (boundary p.1.distinctVars b)).length)).sum ≤ 4 * groups.length := by
    induction groups with
    | nil => simp
    | cons b groups ih =>
      have first := words_count (boundary p.1.distinctVars b)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  exact bound (regions p.2)

def compileParts (p : Parts) : Option Rows := finishReports p.1 (batch p)

theorem compile_parts_exact {p : Parts} {g : Rows} (body : ∀ r ∈ p.2,r ≠ [] ∧ r.length ≤ 3)
    (hit : compileParts p = some g) : g.Satisfiable ↔ (p.1 ++ p.2).Satisfiable := by
  rw [← regional_models_exact p (fun r hr => (body r hr).1)]
  apply exists_congr
  intro a
  rw [finish_reports_eval hit]
  apply and_congr_right'
  constructor
  · intro all b hb
    have ready : (send p b).isSome = true :=
      List.all_eq_true.mp (reports_ready hit) _ (List.mem_map_of_mem hb)
    cases got : send p b with
    | none => simp [got] at ready
    | some s => exact (local_packet_exact (fun r hr => (body r (mem_local.mp hr).1).2)
        ((region_unique hb).filter _) got a).mp (all s (List.mem_map.mpr ⟨b,hb,got⟩))
  · intro all s hs
    obtain ⟨b,hb,got⟩ := List.mem_map.mp hs
    exact (local_packet_exact (fun r hr => (body r (mem_local.mp hr).1).2)
      ((region_unique hb).filter _) got a).mpr (all b hb)

theorem compile_parts_width {p : Parts} {g : Rows} (thin : ∀ r ∈ p.1,r.length ≤ 2)
    (hit : compileParts p = some g) : ∀ r ∈ g,r.length ≤ 2 := by
  intro r hr
  rcases (report_mem hit r).mp hr with base | ⟨s,seen,inside⟩
  · exact thin r base
  · obtain ⟨b,_,got⟩ := List.mem_map.mp seen
    exact (local_packet_width got) r inside

def compile (f : Rows) : Option Rows :=
  if SourceBackdoor.narrow f then compileParts (partition f) else none

theorem compile_total {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3)
    (fit : ∀ b ∈ regions (partition f).2,
      let ports := boundary (partition f).1.distinctVars b
      ports.length ≤ 2 ∧ ∀ pins ∈ words ports,
        (decideRegion ((localRows (partition f).2 b).restrictList pins)).isSome = true) :
    ∃ g,compile f = some g := by
  let p := partition f
  have ready : (batch p).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    have fits := fit b hb
    obtain ⟨out,got⟩ := local_packet_total fits.1 fits.2
    change (localPacket (localRows p.2 b) (boundary p.1.distinctVars b)).isSome = true
    exact congrArg Option.isSome got
  exact ⟨SourceTorso.assemble p.1 (batch p),
    by simp [compile,(SourceBackdoor.narrow_iff f).mpr width,compileParts,finishReports,p,ready]⟩

theorem compile_exact {f g : Rows} (hit : compile f = some g) :
    (∀ r ∈ g,r.length ≤ 2) ∧ (g.Satisfiable ↔ f ∈ ThreeSAT) := by
  unfold compile at hit
  split at hit
  next checked =>
    have width := (SourceBackdoor.narrow_iff f).mp checked
    refine ⟨compile_parts_width (partition_binary f) hit,?_⟩
    change g.Satisfiable ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    rw [and_iff_right width,compile_parts_exact (partition_body f) hit]
    exact exists_congr fun a => by rw [CNF.eval_append,Bool.and_eq_true,partition_eval width]
  next => contradiction

def run (f : Rows) : Option Bool := (compile f).map TwoSAT.solve

theorem run_exact {f : Rows} {b : Bool} (hit : run f = some b) : b = true ↔ f ∈ ThreeSAT := by
  obtain ⟨g,compiled,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,correct⟩ := compile_exact compiled
  exact (TwoSAT.solve_eq_true_iff g).trans ((and_iff_right thin).trans correct)

def solve (f : Rows) : Option Bool := (run f).orElse (fun _ => TwoPins.solve f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases got : run f with
  | none => exact TwoPins.solve_exact (by simpa [solve,got] using hit)
  | some c => exact run_exact (got.trans (by simpa [solve,got] using hit))

theorem solve_retains {f : Rows} {b : Bool} (hit : TwoPins.solve f = some b) :
    solve f = some b := by
  cases got : run f with
  | none => simpa [solve,got] using hit
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((run_exact got).trans (TwoPins.solve_exact hit).symm)
    simp [solve,got,eq]

#print axioms decide_region_exact
#print axioms words_count
#print axioms local_packet_exact
#print axioms local_packet_width
#print axioms local_packet_total
#print axioms local_queries_le
#print axioms compile_parts_exact
#print axioms compile_total
#print axioms compile_exact
#print axioms run_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.ConditionalHornPairs.Regional
