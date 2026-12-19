import ResidualAffineSignalDependence
import ResidualJointParityLeafPeel
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage

/-! Search the affine components themselves for small exterior boundaries.
All binary clauses touching a chosen affine component go into the local
query. Its internal signal labels can then be removed together, even when
more than two of them occur in crossing clauses. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel

open Cslib Cslib.Logic.PL Cslib.Complexity
open FreeProjection (Formula)
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites affine_region_closed inspect inspect_data inspect_exact inspect_of_binary_keys Extends
    positives replies prepare)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (summarize_output hull_count hull_shape)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel
  (retire)

set_option maxRecDepth 6200
set_option maxHeartbeats 2300000

abbrev State := Mixed
abbrev Packet := Names × CNF Nat

def ports (s : State) (b : Names) : Names :=
  (localRows s.2 b).distinctVars.filter fun v => !b.contains v

theorem ports_exact {s : State} {b : Names} {v : Nat} :
    v ∈ ports s b ↔ v ∈ (localRows s.2 b).vars ∧ v ∉ b := by
  simp [ports,CNF.mem_distinctVars,List.mem_filter]

def inspectPacket (k : Nat) (s : State) (b : Names) : Option Packet :=
  let part := localState s b
  let exposed := ports s b
  if !part.1.isEmpty && decide (exposed.length ≤ 2) then
    (inspect k 4 [] part exposed).map (b,·)
  else none

def select (k : Nat) (s : State) : Option Packet :=
  (sites s.1).findSome? (inspectPacket k s)

def replace (s : State) (p : Packet) : State :=
  let rest := retire s p.1
  (rest.1,rest.2 ++ p.2)

def step (k : Nat) (s : State) : State := (select k s).elim s (replace s)

def close (k : Nat) (s : State) : State := (step k)^[s.1.length] s

theorem inspectPacket_data {k : Nat} {s : State} {b : Names} {p : Packet}
    (hit : inspectPacket k s b = some p) :
    ∃ g,p = (b,g) ∧ (localState s b).1 ≠ [] ∧ (ports s b).length ≤ 2 ∧
      inspect k 4 [] (localState s b) (ports s b) = some g := by
  dsimp only [inspectPacket] at hit
  split at hit
  · rename_i fits
    obtain ⟨g,checked,rfl⟩ := Option.map_eq_some_iff.mp hit
    have shape : (localState s b).1 ≠ [] ∧ (ports s b).length ≤ 2 := by
      simpa [Bool.and_eq_true,List.isEmpty_iff] using fits
    exact ⟨g,rfl,shape.1,shape.2,checked⟩
  · contradiction

theorem select_data {k : Nat} {s : State} {p : Packet} (hit : select k s = some p) :
    ∃ b ∈ sites s.1,∃ g,p = (b,g) ∧ (localState s b).1 ≠ [] ∧ (ports s b).length ≤ 2 ∧
      inspect k 4 [] (localState s b) (ports s b) = some g := by
  obtain ⟨b,used,good⟩ := List.exists_of_findSome?_eq_some hit
  exact ⟨b,used,inspectPacket_data good⟩

theorem packet_exists {k : Nat} {s : State} {b : Names} (thin : ProjectedPins.Binary s.2)
    (someRows : (localState s b).1 ≠ []) (fits : (localState s b).1.length ≤ k)
    (small : (ports s b).length ≤ 2) :
    ∃ p,inspectPacket k s b = some p := by
  have localThin : ProjectedPins.Binary (localState s b).2 :=
    fun r hr => thin r (mem_local.mp hr).1
  obtain ⟨g,found⟩ := inspect_of_binary_keys
    (cap := 4) (base := ([] : CNF Nat)) (ports := ports s b) (keys := ports s b)
    (fun _ h => (List.not_mem_nil h).elim) localThin fits (by decide)
    (List.Subset.refl _) small (fun _ _ _ _ agree => agree)
  exact ⟨(b,g),by simp [inspectPacket,someRows,small,found]⟩

theorem summary_shape {k : Nat} {s : State} {b : Names} {g : CNF Nat} (small : (ports s b).length ≤ 2)
    (hit : inspect k 4 [] (localState s b) (ports s b) = some g) :
    g.length ≤ 21 ∧ ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ports s b := by
  obtain ⟨phases,_,_,summary⟩ := inspect_data hit
  obtain ⟨rfl,_⟩ := summarize_output summary
  let accepted := positives (replies k (prepare (localState s b) (ports s b)) phases)
  have count := hull_count (ports s b) accepted
  have power := Nat.pow_le_pow_left small 2
  exact ⟨count.trans (by omega),hull_shape (ports s b) accepted⟩

theorem summary_exact {k : Nat} {s : State} {b : Names} {g : CNF Nat} (thin : ProjectedPins.Binary s.2)
    (hit : inspect k 4 [] (localState s b) (ports s b) = some g) (a : Nat → Bool) :
    g.eval a = true ↔ Extends (localState s b) (ports s b) a :=
  inspect_exact hit (fun _ h => (List.not_mem_nil h).elim) (fun r hr => thin r (mem_local.mp hr).1) rfl

def Model (q : State) (a : Nat → Bool) : Prop := q.1.Holds a ∧ q.2.eval a = true

def replaceMixed (s : State) (p : Names × State) : State :=
  let rest := retire s p.1
  (rest.1 ++ p.2.1,rest.2 ++ p.2.2)

theorem replaceMixed_parts (s : State) (b : Names) (g : State) (a : Nat → Bool) :
    Model (replaceMixed s (b,g)) a ↔
      (retire s b).1.Holds a ∧ (outsideRows s.2 b).eval a = true ∧ Model g a := by
  simp only [Model,replaceMixed,CanonicalResidual.AffineRelativeBasis.holds_append,
    CNF.eval_append,retire,Bool.and_eq_true]
  tauto

theorem local_extension_project {s : State} {b : Names} (site : b ∈ sites s.1) (a : Nat → Bool) :
    ((retire s b).1.Holds a ∧ (outsideRows s.2 b).eval a = true ∧ Extends (localState s b) (ports s b) a) ↔
      ∃ w, (∀ v ∉ b,w v = a v) ∧ Model s w := by
  have localClosed {e : AffineEquation Nat} (used : e ∈ (localState s b).1) : e.vars ⊆ b :=
    affine_region_closed site (List.mem_filter.mp used).1 (List.mem_filter.mp used).2
  have oldEqOff {e : AffineEquation Nat} (used : e ∈ (retire s b).1) {v : Nat} (hv : v ∈ e.vars) : v ∉ b := by
    intro inside
    have touch := List.any_eq_true.mpr ⟨v,hv,List.contains_iff_mem.mpr inside⟩
    simpa [touch] using (List.mem_filter.mp used).2
  have localClause {r : Clause Nat} (used : r ∈ (localState s b).2) {l : Literal Nat} (hl : l ∈ r) :
      l.1 ∈ b ∨ l.1 ∈ ports s b := by
    by_cases here : l.1 ∈ b
    · exact .inl here
    exact .inr (ports_exact.mpr ⟨CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩,here⟩)
  constructor
  · rintro ⟨equations,outside,localModel,localEq,localRows,port⟩
    let w := fun v => if v ∈ b then localModel v else a v
    have off (v : Nat) (used : v ∉ b) : w v = a v := ite_eq_right used
    have on (v : Nat) (near : v ∈ b ∨ v ∈ ports s b) : w v = localModel v := by
      rcases near with inside | exposed
      · exact ite_eq_left inside
      · exact (off v (ports_exact.mp exposed).2).trans (port v exposed).symm
    refine ⟨w,off,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    · intro e used
      by_cases touch : e.vars.any b.contains = true
      · have present : e ∈ (localState s b).1 := List.mem_filter.mpr ⟨used,touch⟩
        have same := List.map_congr_left (l := e.vars) (fun v hv => on v (.inl (localClosed present hv)))
        simpa only [AffineEquation.Holds,same] using localEq e present
      · have present : e ∈ (retire s b).1 := List.mem_filter.mpr ⟨used,by simp [Bool.eq_false_iff.mpr touch]⟩
        have same := List.map_congr_left (l := e.vars) (fun v hv => off v (oldEqOff present hv))
        simpa only [AffineEquation.Holds,same] using equations e present
    · intro r used
      cases t : TwoTerminal.touches b r with
      | false =>
        have present : r ∈ outsideRows s.2 b := List.mem_filter.mpr ⟨used,by simp [t]⟩
        exact (Clause.eval_congr (fun l hl => off _ ((mem_outside.mp present).2 l hl))).trans
          ((CNF.eval_eq_true_iff ..).mp outside r present)
      | true =>
        have present : r ∈ (localState s b).2 := List.mem_filter.mpr ⟨used,t⟩
        exact (Clause.eval_congr (fun l hl => on _ (localClause present hl))).trans
          ((CNF.eval_eq_true_iff ..).mp localRows r present)
  · rintro ⟨w,same,equations,rows⟩
    have keptAffine : (retire s b).1.Holds a := by
      intro e used
      have source := equations e (List.mem_filter.mp used).1
      have agree := List.map_congr_left (l := e.vars) (fun v hv => same v (oldEqOff used hv))
      simpa only [AffineEquation.Holds,agree] using source
    have outside : (outsideRows s.2 b).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r used =>
      (Clause.eval_congr (fun l hl => (same _ ((mem_outside.mp used).2 l hl)).symm)).trans
        ((CNF.eval_eq_true_iff ..).mp rows r (mem_outside.mp used).1)
    have inside : Extends (localState s b) (ports s b) a :=
      ⟨w,fun e he => equations e (List.mem_filter.mp he).1,
        (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp rows r (mem_local.mp hr).1),
        fun v hv => same v (ports_exact.mp hv).2⟩
    exact ⟨keptAffine,outside,inside⟩

theorem replaceMixed_project {s : State} {b : Names} {g : State} (site : b ∈ sites s.1)
    (summary : ∀ a : Nat → Bool,(outsideRows s.2 b).eval a = true →
      (Model g a ↔ Extends (localState s b) (ports s b) a)) (a : Nat → Bool) :
    Model (replaceMixed s (b,g)) a ↔ ∃ w, (∀ v ∉ b,w v = a v) ∧ Model s w := by
  rw [replaceMixed_parts,← local_extension_project site]
  exact and_congr_right fun _ => and_congr_right fun outside => summary a outside

theorem replace_project_of_summary {s : State} {b : Names} {g : CNF Nat} (site : b ∈ sites s.1)
    (summary : ∀ a : Nat → Bool,(outsideRows s.2 b).eval a = true →
      (g.eval a = true ↔ Extends (localState s b) (ports s b) a)) (a : Nat → Bool) :
    Model (replace s (b,g)) a ↔ ∃ w, (∀ v ∉ b,w v = a v) ∧ Model s w := by
  have h (v : Nat → Bool) (base : (outsideRows s.2 b).eval v = true) :
      Model ([],g) v ↔ Extends (localState s b) (ports s b) v := by
    simpa only [Model,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,true_and]
      using summary v base
  simpa only [replace,replaceMixed,List.append_nil] using replaceMixed_project site h a

theorem replace_project {k : Nat} {s : State} {b : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2) (site : b ∈ sites s.1)
    (hit : inspect k 4 [] (localState s b) (ports s b) = some g) (a : Nat → Bool) :
    Model (replace s (b,g)) a ↔ ∃ w, (∀ v ∉ b,w v = a v) ∧ Model s w :=
  replace_project_of_summary site (fun assignment _ => summary_exact thin hit assignment) a

theorem step_sat (k : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    Satisfiable (step k s) ↔ Satisfiable s := by
  cases run : select k s with
  | none => simp [step,run]
  | some p =>
    obtain ⟨b,site,g,rfl,_,_,hit⟩ := select_data run
    rw [step,run,Option.elim_some]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨w,_,good⟩ := (replace_project thin site hit a).mp model
      exact ⟨w,good⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(replace_project thin site hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem replace_width {s : State} {b : Names} {g : CNF Nat}
    (thin : ProjectedPins.Binary s.2) (shape : ProjectedPins.Binary g) :
    ProjectedPins.Binary (replace s (b,g)).2 := by
  intro r used
  rw [replace,retire] at used
  exact (List.mem_append.mp used).elim (fun old => thin r (mem_outside.mp old).1) (shape r)

theorem step_width (k : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary (step k s).2 := by
  cases run : select k s with
  | none => simpa [step,run] using thin
  | some p =>
    obtain ⟨b,_,g,rfl,_,small,hit⟩ := select_data run
    simpa only [step,run,Option.elim_some] using
      (replace_width (b := b) thin (fun r used => ((summary_shape small hit).2 r used).1))

theorem replace_vars {s : State} {b : Names} {g : CNF Nat}
    (shape : ∀ r ∈ g,∀ l ∈ r,l.1 ∈ ports s b) : (replace s (b,g)).2.vars ⊆ s.2.vars := by
  intro v seen
  obtain ⟨r,hr,pol,lit⟩ := CNF.mem_vars.mp seen
  rw [replace,retire] at hr
  rcases List.mem_append.mp hr with old | new
  · exact CNF.mem_vars.mpr ⟨r,(mem_outside.mp old).1,pol,lit⟩
  · have exposed := shape r new (v,pol) lit
    obtain ⟨r,hr,pol,lit⟩ := CNF.mem_vars.mp (ports_exact.mp exposed).1
    exact CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,pol,lit⟩

theorem step_vars (k : Nat) (s : State) : (step k s).2.vars ⊆ s.2.vars := by
  cases run : select k s with
  | none => simp [step,run]
  | some p =>
    obtain ⟨b,_,g,rfl,_,small,hit⟩ := select_data run
    simpa only [step,run,Option.elim_some] using
      (replace_vars (fun r used => ((summary_shape small hit).2 r used).2))

theorem step_affine (k : Nat) (s : State) : (step k s).1.Sublist s.1 := by
  cases run : select k s with
  | none => simp [step,run]
  | some p => simp [step,run,replace,retire]

theorem replace_decreases {s : State} {b : Names} (g : CNF Nat) (nonempty : (localState s b).1 ≠ []) :
    (replace s (b,g)).1.length < s.1.length := by
  have positive : 0 < (localState s b).1.length := List.length_pos_iff.mpr nonempty
  have split := (List.filter_append_perm (fun e : AffineEquation Nat => e.vars.any b.contains) s.1).length_eq
  simp only [List.length_append] at split
  change 0 < (s.1.filter fun e => e.vars.any b.contains).length at positive
  simp only [replace,retire]
  omega

theorem step_decreases {k : Nat} {s : State} (changes : step k s ≠ s) :
    (step k s).1.length < s.1.length := by
  cases run : select k s with
  | none => simp [step,run] at changes
  | some p =>
    obtain ⟨b,_,g,rfl,nonempty,_,_⟩ := select_data run
    simpa only [step,run,Option.elim_some] using replace_decreases g nonempty

theorem iter_valid (k n : Nat) {s : State} (thin : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary ((step k)^[n] s).2 ∧ (Satisfiable ((step k)^[n] s) ↔ Satisfiable s) := by
  induction n with
  | zero => exact ⟨thin,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_width k ih.1,(step_sat k ih.1).trans ih.2⟩

theorem close_fixed (k : Nat) (s : State) : step k (close k s) = close k s := by
  have fixed (n : Nat) (s : State) (enough : s.1.length ≤ n) :
      step k ((step k)^[n] s) = (step k)^[n] s := by
    induction n generalizing s with
    | zero =>
      change step k s = s
      by_contra changed
      have drop := step_decreases changed
      omega
    | succ n ih =>
      by_cases h : step k s = s
      · rw [Function.iterate_fixed h]
        exact h
      rw [Function.iterate_succ_apply]
      exact ih (step k s) (by have drop := step_decreases h; omega)
  exact fixed _ s le_rfl

def finish (s : State) : Option Bool :=
  if s.2.contains [] then some false else if s.1.isEmpty then some (TwoSAT.solve s.2) else none

def solve (k : Nat) (s : State) : Option Bool :=
  if fits s.2 then finish (close k s) else none

def solveSignals (k : Nat) (f : Formula) : Option Bool := solve k (compile f)

theorem finish_exact {s : State} (thin : ProjectedPins.Binary s.2) {b : Bool} (hit : finish s = some b) :
    b = true ↔ Satisfiable s := by
  unfold finish at hit
  split at hit
  · rename_i empty
    obtain rfl := (Option.some.inj hit).symm
    exact iff_of_false Bool.false_ne_true (fun ⟨a,_,sat⟩ =>
      CNF.not_satisfiable_of_nil_mem (List.contains_iff_mem.mp empty) ⟨a,sat⟩)
  split at hit
  · rename_i noAffine
    obtain rfl := (Option.some.inj hit).symm
    have absent : s.1 = [] := List.isEmpty_iff.mp noAffine
    change TwoSAT.solve s.2 = true ↔ ∃ a,s.1.Holds a ∧ s.2.eval a = true
    simp only [absent,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,true_and]
    exact (TwoSAT.solve_eq_true_iff_mem s.2).trans (mem_TwoSAT.trans (and_iff_right thin))
  · contradiction

theorem solve_exact {k : Nat} {s : State} {b : Bool} (hit : solve k s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i okay
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp okay r hr)
    exact (finish_exact (iter_valid k s.1.length thin).1 hit).trans (iter_valid k s.1.length thin).2
  · contradiction

theorem solveSignals_exact {k : Nat} {f : Formula} {b : Bool} (hit : solveSignals k f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact hit).trans (compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel
