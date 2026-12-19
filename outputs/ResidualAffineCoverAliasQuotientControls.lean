import ResidualAffineCoverAliasQuotient

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxRecDepth 5500
set_option maxHeartbeats 650000

private def slot (i : Nat) : Nat := 3*i + 1

private def polarity (i : Nat) : Bool := i % 2 == 0

private def target (compatible : Bool) (i : Nat) : Bool :=
  if (i == 0) && !compatible then !polarity i else polarity i

private def wire (i : Nat) : CNF Nat :=
  [[(0,false),(slot i,polarity i)],[(0,true),(slot i,!polarity i)]]

private def forcedRows (compatible : Bool) (i : Nat) : CNF Nat :=
  [[(slot i,target compatible i),(slot i+1,true),(slot i+2,true)],
   [(slot i,target compatible i),(slot i+1,true),(slot i+2,false)],
   [(slot i,target compatible i),(slot i+1,false),(slot i+2,true)],
   [(slot i,target compatible i),(slot i+1,false),(slot i+2,false)]]

private def packet (compatible : Bool) (i : Nat) : CNF Nat := wire i ++ forcedRows compatible i

def tied (n : Nat) (compatible : Bool) : CNF Nat := (List.range n).flatMap (packet compatible)

private theorem packet_mem {n i : Nat} {r : Clause Nat} {good : Bool}
    (index : i < n) (used : r ∈ packet good i) : r ∈ tied n good :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr index,used⟩

private theorem wide (n : Nat) (good : Bool) : ∀ r ∈ tied n good,r.length ≤ 3 := by
  intro r used
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp inside with binary | regular
  · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at binary
    rcases binary with rfl | rfl <;> exact (by decide : (2 : Nat) ≤ 3)
  · simp only [forcedRows,List.mem_cons,List.not_mem_nil,or_false] at regular
    rcases regular with rfl | rfl | rfl | rfl <;> exact le_rfl

private theorem binary_wires {n i : Nat} {good : Bool} {r : Clause Nat} (index : i < n)
    (used : r ∈ wire i) : r ∈ SourceTorso.binaryRows (tied n good) := by
  apply SourceTorso.mem_binary.mpr
  refine ⟨packet_mem index (List.mem_append_left _ used),?_⟩
  simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact le_rfl

private theorem wires_read {n i : Nat} {good : Bool} (index : i < n) {a : Nat → Bool}
    (model : (SourceTorso.binaryRows (tied n good)).eval a = true) :
    a 0 = ((a (slot i)) == polarity i) := by
  have all := (CNF.eval_eq_true_iff ..).mp model
  have h₁ := all [(0,false),(slot i,polarity i)] (binary_wires (good := good) index List.mem_cons_self)
  have h₂ := all [(0,true),(slot i,!polarity i)] (binary_wires (good := good) index (List.mem_cons_of_mem _ List.mem_cons_self))
  cases x : a 0 <;> cases y : a (slot i) <;> cases p : polarity i <;>
    simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem linked {n i : Nat} {good : Bool} (index : i < n) :
    Backbone.equivalent (scope (tied n good)).1 (slot i) 0 = true := by
  have thin : ∀ r ∈ SourceTorso.binaryRows (tied n good),r.length ≤ 2 :=
    fun r hr => (SourceTorso.mem_binary.mp hr).2
  apply (Backbone.equivalent_exact thin (slot i) 0).mpr
  cases p : polarity i
  · apply Or.inr
    intro a model
    have eq := wires_read index model
    cases x : a 0 <;> cases y : a (slot i) <;> simp_all
  · apply Or.inl
    intro a model
    have eq := wires_read index model
    simpa [p] using eq.symm

private theorem root_listed {n : Nat} {good : Bool} (positive : 0 < n) : 0 ∈ (tied n good).distinctVars := by
  have listed : [(0,false),(slot 0,polarity 0)] ∈ tied n good :=
    packet_mem positive (List.mem_append_left _ List.mem_cons_self)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,listed,false,List.mem_cons_self⟩)

private theorem rows_protected {n : Nat} {good : Bool} (positive : 0 < n) :
    ∀ r ∈ tied n good,r.length = 3 → Protected (table (tied n good)) [0] r := by
  intro r used three
  obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp used
  have idx := List.mem_range.mp hi
  rcases List.mem_append.mp inside with binary | regular
  · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at binary
    rcases binary with rfl | rfl <;> cases three
  · have tag : (slot i,target good i) ∈ r := by
      simp only [forcedRows,List.mem_cons,List.not_mem_nil,or_false] at regular
      rcases regular with rfl | rfl | rfl | rfl <;> exact List.mem_cons_self
    have named : slot i ∈ (tied n good).distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,target good i,tag⟩)
    refine ⟨_,tag,?_⟩
    exact (represented_by_zero_or_fixed named (root_listed positive) (linked idx) _).imp id
      (fun eq => List.mem_singleton.mpr eq)

theorem one_quotient_cover {n : Nat} (positive : 0 < n) (good : Bool) :
    SourceBackdoor.Cover (SourceBackdoor.supports (quotient (tied n good))) [0] :=
  cover_on_image (wide n good) (rows_protected positive)

theorem quotient_cover_total {n : Nat} (positive : 0 < n) (good : Bool) :
    ∃ b,attempt (tied n good) = some b := attempt_with_one (wide n good) (rows_protected positive)

theorem raw_cover_lower {n : Nat} {good : Bool} {xs : Names}
    (cover : SourceBackdoor.Cover (SourceBackdoor.supports (tied n good)) xs) : n ≤ xs.length := by
  have selected : Finset.range n ⊆ (xs.map (fun v => (v-1)/3)).toFinset := by
    intro i hi
    have row : [(slot i,target good i),(slot i+1,true),(slot i+2,true)] ∈ tied n good :=
      packet_mem (Finset.mem_range.mp hi) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨v,inRow,inXs⟩ := cover _ (SourceBackdoor.supports_mem.mpr ⟨_,row,rfl,rfl⟩)
    have owner : (v-1)/3 = i := by
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at inRow
      rcases inRow with rfl | rfl | rfl <;> unfold slot <;> omega
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,inXs,owner⟩)
  have count := (Finset.card_le_card selected).trans (List.toFinset_card_le (xs.map (fun v => (v-1)/3)))
  simpa only [Finset.card_range,List.length_map] using count

private theorem row_count (n : Nat) (good : Bool) : (tied n good).length = 6*n := by
  have place (i : Nat) : (packet good i).length = 6 := rfl
  simp [tied,List.length_flatMap,place,List.map_const',List.sum_replicate,Nat.mul_comm]

private theorem six_lt_power {n : Nat} (large : 5 ≤ n) : 6*n+1 < 2^n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
  induction d with
  | zero => decide
  | succ j ih =>
    rw [show 5 + (j+1) = (5+j)+1 by omega,pow_succ]
    omega

theorem raw_cover_abstains {n : Nat} (large : 5 ≤ n) (good : Bool) :
    SourceBackdoor.attempt (tied n good) = none := by
  have budget : SourceBackdoor.budget (tied n good) < n := by
    rw [SourceBackdoor.budget,row_count]
    exact Nat.log_lt_of_lt_pow (by omega) (six_lt_power large)
  have none : SourceBackdoor.choose (tied n good) = none := by
    apply (SourceBackdoor.search_none_iff _ _).mpr
    rintro ⟨xs,cover,small⟩
    have min := raw_cover_lower cover
    omega
  simp [SourceBackdoor.attempt,none]

private def wireModel (hub : Bool) (v : Nat) : Bool :=
  if v == 0 then hub else ((v-1)%3 == 0 && (hub == polarity ((v-1)/3)))

private theorem model_root (hub : Bool) : wireModel hub 0 = hub := rfl

private theorem model_slot (hub : Bool) (i : Nat) : wireModel hub (slot i) = (hub == polarity i) := by
  have positive : slot i ≠ 0 := by unfold slot; omega
  have div : (slot i - 1)/3 = i := by unfold slot; omega
  have mod : (slot i - 1)%3 = 0 := by unfold slot; omega
  simp [wireModel,positive,div,mod]

theorem both_hub_values_live (n : Nat) (good hub : Bool) :
    ∃ a,(SourceTorso.binaryRows (tied n good)).eval a = true ∧ a 0 = hub := by
  refine ⟨wireModel hub,(CNF.eval_eq_true_iff ..).mpr ?_,model_root hub⟩
  intro r hr
  obtain ⟨source,short⟩ := SourceTorso.mem_binary.mp hr
  obtain ⟨i,_,belongs⟩ := List.mem_flatMap.mp source
  rcases List.mem_append.mp belongs with binary | regular
  · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at binary
    rcases binary with rfl | rfl <;> cases hub <;> cases h : polarity i <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,model_root,model_slot,h]
  · simp only [forcedRows,List.mem_cons,List.not_mem_nil,or_false] at regular
    rcases regular with rfl | rfl | rfl | rfl <;> exact False.elim ((by decide : ¬ (3 : Nat) ≤ 2) short)

private theorem accepts_all (n : Nat) : (tied n true).Satisfiable := by
  refine ⟨wireModel true,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨i,_,belongs⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp belongs with binary | regular
  · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at binary
    rcases binary with rfl | rfl <;> cases h : polarity i <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,model_root,model_slot,h]
  · simp only [forcedRows,List.mem_cons,List.not_mem_nil,or_false] at regular
    have directs : target true i = polarity i := by simp [target]
    rcases regular with rfl | rfl | rfl | rfl <;> cases h : polarity i <;>
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,model_slot,directs,h]

private theorem force_at {n i : Nat} {good : Bool} {a : Nat → Bool} (index : i < n)
    (model : (tied n good).eval a = true) : a (slot i) = target good i := by
  let row : Clause Nat := [(slot i,target good i),(slot i+1,!a (slot i+1)),(slot i+2,!a (slot i+2))]
  have view : row ∈ forcedRows good i := by
    cases b : a (slot i+1) <;> cases c : a (slot i+2) <;> simp [row,forcedRows,b,c]
  have reads := (CNF.eval_eq_true_iff ..).mp model row (packet_mem index (List.mem_append_right _ view))
  simpa [row,Clause.eval_cons,Clause.eval_nil,Literal.eval] using reads

private theorem rejects_twist {n : Nat} (large : 2 ≤ n) : ¬ (tied n false).Satisfiable := by
  rintro ⟨a,model⟩
  have scaffold : (SourceTorso.binaryRows (tied n false)).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (SourceTorso.mem_binary.mp hr).1
  have firstForce : a (slot 0) = false := force_at (good := false) (by omega : 0 < n) model
  have secondForce : a (slot 1) = false := force_at (good := false) (by omega : 1 < n) model
  have firstWire := wires_read (good := false) (by omega : 0 < n) scaffold
  have secondWire := wires_read (good := false) (by omega : 1 < n) scaffold
  simp [firstForce,secondForce,polarity] at firstWire secondWire
  simp [firstWire] at secondWire

private theorem conclusion {f : CNF Nat} {answer : Bool} (total : ∃ b,attempt f = some b)
    (correct : answer = true ↔ f.Satisfiable) : attempt f = some answer := by
  obtain ⟨b,got⟩ := total
  have same : b = answer := Bool.eq_iff_iff.mpr ((attempt_exact got).trans correct.symm)
  exact same ▸ got

theorem quotient_accepts {n : Nat} (positive : 0 < n) : attempt (tied n true) = some true :=
  conclusion (quotient_cover_total positive true) ⟨fun _ => accepts_all n,fun _ => rfl⟩

theorem quotient_refutes {n : Nat} (large : 2 ≤ n) : attempt (tied n false) = some false :=
  conclusion (quotient_cover_total (by omega : 0 < n) false)
    ⟨fun bad => (Bool.false_ne_true bad).elim,fun live => (rejects_twist large live).elim⟩

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Controls
