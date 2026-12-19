import ResidualAffineSignalExteriorParityCut

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut

open Cslib Cslib.Logic.PL PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases accepts hull hull_accepts hull_shape accepts_exact)
open MixedSummary.Small (Stamped)

set_option maxRecDepth 7100
set_option maxHeartbeats 3500000

def packet (q : Nat × Pins × Cut) : State :=
  ([⟨[q.1,q.2.2.2.1,q.2.2.2.2],false⟩],
    [[(q.2.2.1,!AffineHull.bit q.2.1 q.2.2.1),(q.1,!parity (q.2.1,q.2.2.2))]])

def single (ps : Phases) : Option Pins := if ps.length == 1 then ps.head? else none

def addParity (q : Nat × SummaryInput) : Option State :=
  (single (rejected q.2.2)).bind fun p => (cut (q.2.1,p,q.2.2.2)).map fun c => packet (q.1,p,c)

def summarizeWithParity (q : Nat × SummaryInput) : Option State :=
  (summarize q.2).orElse fun _ => addParity q

def setSignal (h : Nat) (b : Bool) (a : Nat → Bool) (v : Nat) : Bool := if v = h then b else a v

theorem model_congr {g : State} {ns : Names} (scope : Scoped g ns) {a b : Nat → Bool}
    (same : ∀ v ∈ ns,a v = b v) : Model g a ↔ Model g b := by
  have aff : g.1.Holds a ↔ g.1.Holds b := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    simp only [AffineEquation.Holds,List.map_congr_left (fun v hv => same v (scope.1 e he hv))]
  have base : g.2.eval a = g.2.eval b := CNF.eval_congr fun v used => by
    obtain ⟨r,hr,sign,hl⟩ := CNF.mem_vars.mp used
    exact same v ((scope.2 r hr).2 _ hl)
  simp only [Model,aff,base]

theorem admits_stamp {g : State} {ns : Names} (scope : Scoped g ns) (a : Nat → Bool) :
    Admits g (ns.map fun v => (v,a v)) ↔ Model g a := by
  have aff : g.1.Holds (AffineHull.bit (ns.map fun v => (v,a v))) ↔ g.1.Holds a := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => stamp_reads (scope.1 e he hv))]
  unfold Admits Model
  rw [aff,accepts_exact (fun r hr => (scope.2 r hr).2) a]

private theorem xor_zero (x y z : Bool) : x + (y + z) = false ↔ x = y + z := by
  cases x <;> cases y <;> cases z <;> decide

private theorem eq_flip (b c : Bool) : b = !c ↔ b ≠ c := by
  cases b <;> cases c <;> decide

private theorem neg_beq (x y : Bool) : (!(x == y)) = true ↔ x ≠ y := by
  cases x <;> cases y <;> decide

theorem packet_scope {h : Nat} {p : Pins} {c : Cut} {ns : Names}
    (hv : c.1 ∈ ns) (hw : c.2.1 ∈ ns) (hz : c.2.2 ∈ ns) : Scoped (packet (h,p,c)) (h::ns) := by
  constructor
  · intro e used
    obtain rfl := List.mem_singleton.mp used
    intro n member
    rcases List.mem_cons.mp member with rfl | near
    · exact List.mem_cons_self
    rcases List.mem_cons.mp near with rfl | last
    · exact List.mem_cons_of_mem _ hw
    obtain rfl := List.mem_singleton.mp last
    exact List.mem_cons_of_mem _ hz
  · intro r used
    obtain rfl := List.mem_singleton.mp used
    refine ⟨Nat.le_refl 2,?_⟩
    intro l near
    rcases List.mem_cons.mp near with rfl | last
    · exact List.mem_cons_of_mem _ hv
    obtain rfl := List.mem_singleton.mp last
    exact List.mem_cons_self

theorem packet_exact {h : Nat} {p : Pins} {c : Cut} {ns : Names} (fresh : h ∉ ns)
    (hv : c.1 ∈ ns) (hw : c.2.1 ∈ ns) (hz : c.2.2 ∈ ns) (a : Nat → Bool) :
    (∃ b,Model (packet (h,p,c)) (setSignal h b a)) ↔
      separates (p,c,ns.map fun v => (v,a v)) = true := by
  have off {v : Nat} (used : v ∈ ns) : v ≠ h := fun eq => fresh (eq ▸ used)
  have model (b : Bool) : Model (packet (h,p,c)) (setSignal h b a) ↔
      b = a c.2.1 + a c.2.2 ∧
        (a c.1 ≠ AffineHull.bit p c.1 ∨ b ≠ parity (p,c.2)) := by
    simp only [Model,packet,AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
      Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,Literal.eval_eq_true_iff,
      eq_flip,setSignal,ite_true,ite_eq_right (off hv),ite_eq_right (off hw),ite_eq_right (off hz),xor_zero]
  have verdict : separates (p,c,ns.map fun v => (v,a v)) = true ↔
      a c.1 ≠ AffineHull.bit p c.1 ∨ a c.2.1 + a c.2.2 ≠ parity (p,c.2) := by
    change (!agrees (ns.map (fun v => (v,a v)),p,c.1) ||
      !(parity (ns.map (fun v => (v,a v)),c.2) == parity (p,c.2))) = true ↔ _
    simp only [agrees,parity,Bool.or_eq_true,neg_beq,
      stamp_reads hv,stamp_reads hw,stamp_reads hz]
  rw [verdict]
  exact ⟨fun ⟨b,yes⟩ => let ⟨value,allow⟩ := (model b).mp yes; value ▸ allow,
    fun allow => ⟨_,(model _).mpr ⟨rfl,allow⟩⟩⟩

private theorem single_exact {ps : Phases} {p : Pins} (found : single ps = some p) : ps = [p] := by
  unfold single at found
  split at found
  · rename_i one
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
    exact congrArg (fun r => [r]) (Option.some.inj found)
  · contradiction

theorem rejected_single {phases positive : Phases} {p : Pins}
    (only : rejected (phases,positive) = [p]) {t : Pins} (used : t ∈ phases) :
    t = p ↔ t ∉ positive := by
  have listed : t ∈ rejected (phases,positive) ↔ t ∉ positive := by simp [rejected,used]
  rw [only,List.mem_singleton] at listed
  exact listed

theorem summarizeWithParity_shape {h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (found : summarizeWithParity (h,ns,phases,positive) = some g) :
    Scoped g (h::ns) ∧ g.1.length + g.2.length ≤ max phases.length 2 := by
  cases old : summarize (ns,phases,positive) with
  | some state =>
    have eq : state = g := Option.some.inj (by simpa only [summarizeWithParity,old,Option.orElse_some] using found)
    subst state
    obtain ⟨count,scope⟩ := summarize_shape old
    exact ⟨⟨fun e he _ hv => List.mem_cons_of_mem _ (scope.1 e he hv),fun r hr =>
      ⟨(scope.2 r hr).1,fun l hl => List.mem_cons_of_mem _ ((scope.2 r hr).2 l hl)⟩⟩,count.trans (Nat.le_max_left ..)⟩
  | none =>
    have rest : addParity (h,ns,phases,positive) = some g := by
      simpa only [summarizeWithParity,old,Option.orElse_none] using found
    obtain ⟨p,_,used⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c,picked,rfl⟩ := Option.map_eq_some_iff.mp used
    obtain ⟨hv,hw,hz,_⟩ := cut_sound picked
    exact ⟨packet_scope hv hw hz,Nat.le_max_right ..⟩

theorem summarizeWithParity_affine_width {h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (found : summarizeWithParity (h,ns,phases,positive) = some g) :
    ∀ e ∈ g.1,e.vars.length ≤ max ns.length 3 := by
  cases old : summarize (ns,phases,positive) with
  | some state =>
    have eq : state = g := Option.some.inj (by simpa only [summarizeWithParity,old,Option.orElse_some] using found)
    subst state
    exact fun e he => (summarize_affine_width old e he).trans (Nat.le_max_left ..)
  | none =>
    have rest : addParity (h,ns,phases,positive) = some g := by
      simpa only [summarizeWithParity,old,Option.orElse_none] using found
    obtain ⟨p,_,used⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp used
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact Nat.le_max_right ..

theorem summarizeWithParity_exact {h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (fresh : h ∉ ns) (found : summarizeWithParity (h,ns,phases,positive) = some g) (a : Nat → Bool)
    (used : (ns.map fun v => (v,a v)) ∈ phases) :
    (∃ b,Model g (setSignal h b a)) ↔ (ns.map fun v => (v,a v)) ∈ positive := by
  cases old : summarize (ns,phases,positive) with
  | some state =>
    have eq : state = g := Option.some.inj (by simpa only [summarizeWithParity,old,Option.orElse_some] using found)
    subst state
    have scope := (summarize_shape old).2
    rw [← summarize_exact old used,admits_stamp scope]
    have agree (b : Bool) : Model g (setSignal h b a) ↔ Model g a :=
      model_congr scope (a := setSignal h b a) (b := a) fun v hv =>
        ite_eq_right (fun eq : v = h => fresh (eq ▸ hv))
    exact ⟨fun ⟨b,good⟩ => (agree b).mp good,fun good => ⟨false,(agree false).mpr good⟩⟩
  | none =>
    have rest : addParity (h,ns,phases,positive) = some g := by
      simpa only [summarizeWithParity,old,Option.orElse_none] using found
    obtain ⟨p,only,foundCut⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c,picked,rfl⟩ := Option.map_eq_some_iff.mp foundCut
    obtain ⟨hv,hw,hz,valid⟩ := cut_sound picked
    rw [packet_exact fresh hv hw hz]
    constructor
    · intro allowed
      by_contra no
      have eq := (rejected_single (single_exact only) used).mpr no
      simp [eq,separates,agrees] at allowed
    · exact valid _

theorem summarizeWithParity_complete {h : Nat} {ns : Names} {phases positive : Phases}
    (stamped : ∀ t ∈ phases,Stamped ns t) (included : positive ⊆ phases)
    (distinct : positive.Nodup) (cap : phases.length ≤ 5) :
    (summarizeWithParity (h,ns,phases,positive)).isSome = true := by
  cases old : summarize (ns,phases,positive) with
  | some state => simp [summarizeWithParity,old]
  | none =>
    have large : 4 ≤ positive.length := by
      by_contra tooSmall
      have small : positive.dedup.length ≤ 3 := (List.dedup_sublist _).length_le.trans (by omega)
      have yes := Small.summarize_three included stamped small
      simp [old] at yes
    have kept : positive ⊆ phases.filter positive.contains := fun t used => by simp [used,included used]
    have count := distinct.length_le_of_subset kept
    have total := partition_length positive.contains phases
    have notZero : rejected (phases,positive) ≠ [] := by
      intro empty
      have allYes : ∀ t ∈ phases,t ∈ positive := by
        intro t used
        by_contra missing
        have bad : t ∈ rejected (phases,positive) := by simp [rejected,used,missing]
        rw [empty] at bad
        exact List.not_mem_nil bad
      have yes := (summarize_iff (ns := ns) included).mpr
        ⟨([],[]),by simp [Scoped],fun t ht => by simp [Admits,AffineSystem.Holds,accepts,allYes t ht]⟩
      simp [old] at yes
    change (phases.filter positive.contains).length + (rejected (phases,positive)).length = phases.length at total
    have lower : 1 ≤ (rejected (phases,positive)).length := by
      by_contra no
      exact notZero (List.length_eq_zero_iff.mp (by omega))
    have exactOne : (rejected (phases,positive)).length = 1 := by omega
    obtain ⟨p,only⟩ := List.length_eq_one_iff.mp exactOne
    have pData : p ∈ phases ∧ p ∉ positive := by
      have used : p ∈ rejected (phases,positive) := by rw [only]; simp
      simpa [rejected] using used
    have admitted : Admits (candidates (ns,positive)) p := by
      by_contra no
      have all : ∀ t ∈ phases,Admits (candidates (ns,positive)) t ↔ t ∈ positive := by
        intro t used
        constructor
        · intro model
          by_contra absent
          exact no ((rejected_single only used).mpr absent ▸ model)
        · exact fun yes => ⟨AffineHull.contains_positive (q := (ns,positive)) yes,hull_accepts yes⟩
      have yes := (summarize_iff included).mpr
        ⟨candidates (ns,positive),⟨fun _ used => AffineHull.equations_scope used,hull_shape _ _⟩,all⟩
      simp [old] at yes
    obtain ⟨c,picked⟩ := Option.isSome_iff_exists.mp
      (cut_complete (stamped p pData.1) (fun t ht => stamped t (included ht)) pData.2 (by omega) admitted)
    simp [summarizeWithParity,old,addParity,single,only,picked]

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut
