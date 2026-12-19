import ResidualConditionalHornPortFits
import ResidualBinaryComponentInterfaceObstruction
import ResidualConsequenceClosure

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts

open Cslib.Logic.PL Cslib.Complexity
open ConsequenceClosure (signedNames signedNames_mem shortWords mem_shortWords length_shortWords_succ)
open PinSummary.ExteriorScope.BinaryComponentInterface
  (majority majority_pairwise_extension binary_cnf_majority)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 19500
set_option maxHeartbeats 3200000

def Extends (f : Rows) (ports : Names) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool,f.eval b = true ∧ ∀ v ∈ ports,b v = a v

def Closed (f : Rows) (ports : Names) : Prop :=
  ∀ a b c,Extends f ports a → Extends f ports b → Extends f ports c →
    Extends f ports (majority a b c)

def candidates (p : Names) : List (List Lit) :=
  (shortWords (signedNames p) 2).filter (fun pins => decide (pins.map Prod.fst).Nodup)

private theorem candidates_spec {p : Names} {pins : List Lit} :
    pins ∈ candidates p ↔ pins.length ≤ 2 ∧ pins ⊆ signedNames p ∧ (pins.map Prod.fst).Nodup := by
  simp only [candidates,List.mem_filter,decide_eq_true_eq,mem_shortWords,and_assoc]

theorem candidates_count (p : Names) :
    (candidates p).length ≤ 1 + 2*p.length*(1 + 2*p.length) := by
  have twice : (signedNames p).length = 2*p.length := by
    induction p with
    | nil => rfl
    | cons v p ih => simp [signedNames,List.length_flatMap,Nat.mul_add] at ih ⊢; omega
  apply (List.length_filter_le ..).trans (le_of_eq ?_)
  rw [length_shortWords_succ,length_shortWords_succ,twice]
  simp [shortWords]

def readPins (ports : Names) (a : Nat → Bool) : List Lit := ports.map (fun v => (v,a v))

private theorem read_names (ports : Names) (a : Nat → Bool) :
    (readPins ports a).map Prod.fst = ports := by simp [readPins,List.map_map,Function.comp_def]

def probe (f : Rows) (pins : List Lit) : Option Bool := decideRegion (f.restrictList pins)

theorem probe_exact {f : Rows} {pins : List Lit} {bit : Bool} (width : WidthThree f)
    (unique : (pins.map Prod.fst).Nodup) (hit : probe f pins = some bit) :
    bit = true ↔ ∃ b : Nat → Bool,(∀ l ∈ pins,b l.1 = l.2) ∧ f.eval b = true :=
  (decide_region_exact (restrict_list_width width pins) hit).trans (CNF.satisfiable_restrictList_iff f unique)

theorem replay_exact {f : Rows} {p : Names} {a : Nat → Bool} {bit : Bool}
    (width : WidthThree f) (distinct : p.Nodup) (hit : probe f (readPins p a) = some bit) :
    bit = true ↔ Extends f p a := by
  rw [probe_exact width (by rwa [read_names]) hit]
  simp only [Extends,readPins,List.forall_mem_map,and_comm]

private theorem packet_eval {f : Rows} {pins : List Lit} {g : Rows} (width : WidthThree f)
    (unique : (pins.map Prod.fst).Nodup) (hit : report f pins = some g) (a : Nat → Bool) :
    g.eval a = true ↔ (∀ l ∈ pins,a l.1 = l.2) → ∃ b : Nat → Bool,
      (∀ l ∈ pins,b l.1 = l.2) ∧ f.eval b = true := by
  obtain ⟨bit,query,rfl⟩ := Option.map_eq_some_iff.mp hit
  have correct := probe_exact width unique query
  cases bit with
  | true => exact iff_of_true rfl (fun _ => correct.mp rfl)
  | false =>
    have no : ¬ ∃ b : Nat → Bool,(∀ l ∈ pins,b l.1 = l.2) ∧ f.eval b = true :=
      fun yes => Bool.noConfusion (correct.mpr yes)
    have single : CNF.eval a [SourceTorso.deny pins] = true ↔ (SourceTorso.deny pins).eval a = true := by simp
    change CNF.eval a [SourceTorso.deny pins] = true ↔ _
    rw [single,denial]
    exact ⟨fun wrong fixed => (wrong fixed).elim,fun given fixed => no (given fixed)⟩

def hull (f : Rows) (p : Names) : Option Rows :=
  finishReports [] ((candidates p).map (report f))

theorem hull_width {f g : Rows} {p : Names} (hit : hull f p = some g) :
    ∀ r ∈ g,r.length ≤ 2 := by
  intro r hr
  obtain ⟨s,shown,inside⟩ := ((report_mem hit r).mp hr).resolve_left List.not_mem_nil
  obtain ⟨pins,used,found⟩ := List.mem_map.mp shown
  obtain ⟨bit,_,rfl⟩ := Option.map_eq_some_iff.mp found
  cases bit with
  | true => exact (List.not_mem_nil inside).elim
  | false =>
    obtain rfl := List.mem_singleton.mp inside
    simpa [SourceTorso.deny] using (candidates_spec.mp used).1

def PairsExtend (f : Rows) (p : Names) (a : Nat → Bool) : Prop :=
  ∀ names : Names, names ⊆ p → names.length ≤ 2 → Extends f names a

theorem hull_eval {f g : Rows} {p : Names} (width : WidthThree f)
    (hit : hull f p = some g) (a : Nat → Bool) : g.eval a = true ↔ PairsExtend f p a := by
  rw [finish_reports_eval hit]
  constructor
  · rintro ⟨_,all⟩ names sub short
    let pins := readPins names.dedup a
    have unique : (pins.map Prod.fst).Nodup := by
      change ((readPins names.dedup a).map Prod.fst).Nodup
      rw [read_names]
      exact List.nodup_dedup _
    have listed : pins ∈ candidates p := by
      refine candidates_spec.mpr ⟨(List.length_map ..).trans_le ((List.dedup_sublist _).length_le.trans short),?_,unique⟩
      intro l used
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact signedNames_mem.mpr (sub (List.mem_dedup.mp hv))
    have ready : (report f pins).isSome = true :=
      List.all_eq_true.mp (reports_ready hit) _ (List.mem_map_of_mem listed)
    cases got : report f pins with
    | none => simp [got] at ready
    | some out =>
      have eval := all out (List.mem_map.mpr ⟨pins,listed,got⟩)
      have agrees : ∀ l ∈ pins,a l.1 = l.2 := by simp [pins,readPins]
      obtain ⟨b,keep,model⟩ := (packet_eval width unique got a).mp eval agrees
      exact ⟨b,model,fun v hv => keep (v,a v) (List.mem_map_of_mem (List.mem_dedup.mpr hv))⟩
  · intro tests
    refine ⟨rfl,?_⟩
    intro s hs
    obtain ⟨pins,seen,eq⟩ := List.mem_map.mp hs
    obtain ⟨small,inside,unique⟩ := candidates_spec.mp seen
    have sub : pins.map Prod.fst ⊆ p := by
      intro v hv
      obtain ⟨⟨w,b⟩,used,rfl⟩ := List.mem_map.mp hv
      exact signedNames_mem.mp (inside used)
    obtain ⟨b,model,agree⟩ := tests _ sub (by simpa using small)
    apply (packet_eval width unique eq a).mpr
    intro pinsAgree
    exact ⟨b,fun l used => (agree l.1 (List.mem_map_of_mem used)).trans (pinsAgree l used),model⟩

theorem hull_total {f : Rows} (width : WidthThree f) (fit : Fits 2 f) (p : Names) :
    ∃ g,hull f p = some g := by
  let reports := (candidates p).map (report f)
  have known : reports.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro out used
    obtain ⟨pins,_,rfl⟩ := List.mem_map.mp used
    simpa [report] using all_port_queries_decide width fit pins
  exact ⟨SourceTorso.assemble [] reports,by change finishReports [] reports = _; simp [finishReports,known]⟩

theorem hull_overapproximates {f g : Rows} {p : Names} {a : Nat → Bool}
    (width : WidthThree f) (hit : hull f p = some g) (projection : Extends f p a) : g.eval a = true :=
  (hull_eval width hit a).mpr (fun _ sub _ => by
    obtain ⟨b,yes,agrees⟩ := projection
    exact ⟨b,yes,fun v hv => agrees v (sub hv)⟩)

theorem hull_represents {f g : Rows} {p : Names} (width : WidthThree f)
    (hit : hull f p = some g) :
    (∀ a,g.eval a = true ↔ Extends f p a) ↔ Closed f p := by
  constructor
  · intro exactness a b c ha hb hc
    exact (exactness _).mp (binary_cnf_majority (hull_width hit)
      ((exactness _).mpr ha) ((exactness _).mpr hb) ((exactness _).mpr hc))
  · intro closed a
    refine ⟨fun yes => ?_, hull_overapproximates width hit⟩
    have pair := (hull_eval width hit a).mp yes
    obtain ⟨w,⟨b,model,wp⟩,wa⟩ := majority_pairwise_extension
      (rel := Extends f p) (fun ha hb hc => closed _ _ _ ha hb hc) a p (by
        intro names sub small
        obtain ⟨w,model,matchNames⟩ := pair names sub small
        exact ⟨w,⟨w,model,fun _ _ => rfl⟩,matchNames⟩)
    exact ⟨b,model,fun v hv => (wp v hv).trans (wa v hv)⟩

theorem rejected_replay_nonbinary {f g : Rows} {p : Names} {a : Nat → Bool}
    (width : WidthThree f) (distinct : p.Nodup) (hit : hull f p = some g)
    (fits : g.eval a = true) (rejected : probe f (readPins p a) = some false) :
    ¬ Closed f p := by
  intro closed
  have projected := ((hull_represents width hit).mpr closed a).mp fits
  exact Bool.noConfusion ((replay_exact width distinct rejected).mpr projected)

#print axioms candidates_count
#print axioms probe_exact
#print axioms replay_exact
#print axioms hull_eval
#print axioms hull_total
#print axioms hull_represents
#print axioms rejected_replay_nonbinary

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts
