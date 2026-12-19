import ResidualMandatorySupportRegions
import ResidualAutarkyConsensusBarrier

namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AutarkyWidth (Autarky)
open ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open WitnessParityScaffold (gate gateRow gate_row_vars source hub copy expanded names used_names
  gate_forces_autarky_support gate_mem)
open ReciprocalAutarky (bad_mem)

set_option maxHeartbeats 1050000

def gateNames (k : WitnessParityScaffold.Key) : Names := [source k.1,hub k.2,copy k.1]

private theorem gate_touches {k : WitnessParityScaffold.Key} {n : Nat} (name : n ∈ gateNames k)
    {r : Clause Nat} (hr : r ∈ gate k) : ∃ l ∈ r,l.1 = n := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
  apply List.mem_map.mp
  rwa [gate_row_vars]

private theorem gate_live {k : WitnessParityScaffold.Key} {n : Nat} (name : n ∈ gateNames k) :
    n ∈ (gate k).vars := by
  have row : gateRow k (false,false,false) ∈ gate k :=
    List.mem_map_of_mem (by decide)
  obtain ⟨l,hl,rfl⟩ := gate_touches name row
  exact CNF.mem_vars.mpr ⟨_,row,l.2,hl⟩

theorem gate_report_forces {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {k : WitnessParityScaffold.Key} (inside : gate k ⊆ f) {u v : Nat}
    (uIn : u ∈ gateNames k) (vIn : v ∈ gateNames k)
    (different : u ≠ v) (b : Bool) : allows (starReport f (u,b)) [v] = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,model⟩ := (star_report_exact width (u,b) [v]).mp yes
  let d := (gate k).vars.toFinset.erase v
  let valuation (n : Nat) : Bool := if n = u then b else a n
  have rootIn : u ∈ d := Finset.mem_erase.mpr ⟨different,List.mem_toFinset.mpr (gate_live uIn)⟩
  have safe : Autarky (gate k) d valuation := by
    intro r hr _
    by_cases on : (u,b) ∈ r
    · exact ⟨(u,b),on,rootIn,by simp [valuation]⟩
    · have adverse : Std.Sat.Literal.negate (u,b) ∈ r := by
        obtain ⟨l,hl,eq⟩ := gate_touches uIn hr
        rcases l with ⟨n,t⟩
        change n = u at eq
        subst n
        cases b <;> cases t <;> simp_all [Std.Sat.Literal.negate]
      have payer : (r.filter (fun l => l.1 != u)) ∈ star f (u,b) :=
        List.mem_map_of_mem (bad_mem.mpr ⟨inside hr,adverse,on⟩)
      obtain ⟨l,hl,stays,signed⟩ := (cut_eval ..).mp model _ payer
      have source := (List.mem_filter.mp hl).1
      have other := bne_iff_ne.mp (List.mem_filter.mp hl).2
      have lv : l.1 ∈ (gate k).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,source⟩
      have notMissing : l.1 ≠ v := fun eq => stays (eq ▸ List.mem_cons_self)
      exact ⟨l,source,Finset.mem_erase.mpr ⟨notMissing,List.mem_toFinset.mpr lv⟩,
        by simpa [valuation,other] using (Literal.eval_eq_true_iff ..).mp signed⟩
  have source : source k.1 ∈ d ∨ hub k.2 ∈ d ∨ copy k.1 ∈ d := by
    simp only [gateNames,List.mem_cons,List.not_mem_nil,or_false] at uIn
    rcases uIn with rfl | rfl | rfl
    · exact Or.inl rootIn
    · exact Or.inr (Or.inl rootIn)
    · exact Or.inr (Or.inr rootIn)
  have all := gate_forces_autarky_support safe (fun _ h => h) source
  have vInD : v ∈ d := by
    simp only [gateNames,List.mem_cons,List.not_mem_nil,or_false] at vIn
    rcases vIn with rfl | rfl | rfl
    · exact all.1
    · exact all.2.1
    · exact all.2.2
  exact (Finset.mem_erase.mp vInD).1 rfl

private theorem gate_reaches {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {k : WitnessParityScaffold.Key} (inside : gate k ⊆ f) {u v : Nat}
    (uIn : u ∈ gateNames k) (vIn : v ∈ gateNames k) :
    reaches (setup f) u v = true := by
  have occurs {n : Nat} (live : n ∈ gateNames k) : n ∈ f.vars := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (gate_live live)
    exact CNF.mem_vars.mpr ⟨r,inside hr,b,hl⟩
  by_cases same : u = v
  · subst v
    exact reaches_id ..
  · apply reaches_arc (CNF.mem_distinctVars.mpr (occurs uIn)) (CNF.mem_distinctVars.mpr (occurs vIn))
    unfold requires
    rw [lookup_catalog (p := (u,false)) (occurs uIn),lookup_catalog (p := (u,true)) (occurs uIn),
      gate_report_forces width inside uIn vIn same false,gate_report_forces width inside uIn vIn same true]
    rfl

def WholeReach (f : CNF Nat) : Prop :=
  ∀ u ∈ f.vars,∀ v ∈ f.vars,reaches (setup f) u v = true

theorem expanded_wholeReach {f : CNF Nat} (shape : f.IsExactThreeDistinct) : WholeReach (expanded f) := by
  have width (r : Clause Nat) (hr : r ∈ expanded f) : r.length ≤ 3 :=
    ((WitnessParityScaffold.expanded_shape shape) r hr).1.le
  have hop (n : Nat) (b : Bool) (live : n ∈ names f) {u v : Nat}
      (origin : u ∈ gateNames (n,b)) (dest : v ∈ gateNames (n,b)) :
      reaches (setup (expanded f)) u v = true :=
    gate_reaches width (fun _ r => gate_mem live r) origin dest
  have zero : 0 ∈ names f := by simp [names]
  have between (v : Nat) (live : v ∈ (expanded f).vars) :
      reaches (setup (expanded f)) v 0 = true ∧ reaches (setup (expanded f)) 0 v = true := by
    rcases used_names live with rfl | rfl | ⟨n,hn,rfl | rfl⟩
    · exact ⟨reaches_id ..,reaches_id ..⟩
    · have toMiddle : reaches (setup (expanded f)) 1 (source 0) = true :=
        hop 0 true zero (by simp [gateNames,hub]) (by simp [gateNames])
      have fromMiddle : reaches (setup (expanded f)) (source 0) 1 = true :=
        hop 0 true zero (by simp [gateNames]) (by simp [gateNames,hub])
      exact ⟨reaches_trans toMiddle (hop 0 false zero (by simp [gateNames]) (by simp [gateNames,hub])),
        reaches_trans (hop 0 false zero (by simp [gateNames,hub]) (by simp [gateNames])) fromMiddle⟩
    · exact ⟨hop n false hn (by simp [gateNames]) (by simp [gateNames,hub]),
        hop n false hn (by simp [gateNames,hub]) (by simp [gateNames])⟩
    · exact ⟨hop n false hn (by simp [gateNames]) (by simp [gateNames,hub]),
        hop n false hn (by simp [gateNames,hub]) (by simp [gateNames])⟩
  intro u hu v hv
  exact reaches_trans (between u hu).1 (between v hv).2

theorem whole_region {f : CNF Nat} (h : WholeReach f) {u : Nat} (live : u ∈ f.vars) :
    region (setup f) u = f.distinctVars := by
  apply List.filter_eq_self.mpr
  exact fun v hv => h u live v (CNF.mem_distinctVars.mp hv)

theorem hard_wholeReach (f : CNF Nat) : WholeReach (Consensus.hardInput f) :=
  expanded_wholeReach (WitnessPureWide.validated_shape _)

def WholeReachSAT : Set (CNF Nat) := {f | WholeReach f ∧ f.Satisfiable}

theorem wholeReach_npHard : NPHard encCNF WholeReachSAT :=
  ThreeSAT_npHard.trans ⟨Consensus.hardInput,Consensus.hardInput_poly,fun f =>
    ⟨fun h => ⟨hard_wholeReach f,(Consensus.hardInput_exact f).mpr h⟩,
      fun h => (Consensus.hardInput_exact f).mp h.2⟩⟩

theorem P_eq_NP_if_wholeReach_decided (answer : CNF Nat → Bool)
    (poly : ComputableInPolyTime answer encCNF encBool)
    (correct : ∀ f,WholeReach f → (answer f = true ↔ f.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨answer ∘ Consensus.hardInput,poly.comp Consensus.hardInput_poly,fun f =>
    ((correct (Consensus.hardInput f) (hard_wholeReach f)).trans (Consensus.hardInput_exact f)).symm⟩

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions
