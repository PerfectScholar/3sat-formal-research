import ResidualAffineBoundaryPartial

/-! Repeat only genuine clause contraction and project each new board onto the live clause names. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations)
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings

set_option maxHeartbeats 1150000

def hidden (q : State) : List Nat := (XORSAT.labels q.1).filter fun v => !q.2.distinctVars.contains v

def trim (q : State) : State := (projectFirst [q.1] (hidden q),q.2)

theorem trim_board_eq (q : State) : (trim q).1 = Envelope.compressFrame (AffineRows.project q.1 (hidden q)) := rfl

theorem hidden_avoids {q : State} {v : Nat} (used : v ∈ q.2.vars) : v ∉ hidden q := by
  simp [hidden,CNF.mem_distinctVars.mpr used]

theorem trim_exact (q : State) (a : Assignment) : AffineUnitPropagation.Holds (trim q) a ↔
    ∃ b, AffineUnitPropagation.Holds q b ∧ AgreesOutside (hidden q) b a := by
  change (trim q).1.Holds a ∧ q.2.eval a = true ↔ _
  rw [trim_board_eq,Envelope.compressFrame_exact,AffineRows.project_exact]
  constructor
  · rintro ⟨⟨b,agree,on⟩,model⟩
    have eval := CNF.eval_congr fun v mem => agree v (hidden_avoids mem)
    exact ⟨b,⟨on,eval.trans model⟩,agree⟩
  · rintro ⟨b,⟨on,model⟩,agree⟩
    have eval := CNF.eval_congr fun v mem => agree v (hidden_avoids mem)
    exact ⟨⟨b,agree,on⟩,eval.symm.trans model⟩

theorem projected_scoped {F : Equations} {ns : List Nat} (scope : Support.Local ns F) (gone : List Nat) :
    Support.Local ns (AffineRows.project F gone) := by
  intro e mem v hv
  have old := ((AffineRows.project_board F gone) e mem).subset hv
  obtain ⟨r,hr,part⟩ := XORSAT.mem_labels.mp old
  exact scope r hr part

theorem trim_scoped {q : State} {ns : List Nat} (scope : Envelope.Scoped ns q) : Envelope.Scoped ns (trim q) := by
  refine ⟨?_,scope.2⟩
  let ts := table ([q.1].map fun f => AffineRows.project f (hidden q))
  change Support.Local ns (Envelope.join ts)
  cases h : Support.hull ts with
  | none => simp [Envelope.join,h,Envelope.impossible,Support.Local]
  | some G =>
    intro e mem v hv
    have used : e ∈ G := by simpa [Envelope.join,h] using mem
    have named := ((hull_shape h).1 e used).subset hv
    have name : v ∈ XORSAT.labels (AffineRows.project q.1 (hidden q)) := by
      simpa [ts,table,Support.names] using named
    obtain ⟨r,hr,readout⟩ := XORSAT.mem_labels.mp name
    exact projected_scoped scope.1 _ r hr readout

theorem alphabet_of_scoped {q : State} {ns : List Nat} (scope : Envelope.Scoped ns q) : Envelope.alphabet q ⊆ ns := by
  intro v member
  rcases List.mem_append.mp member with board | body
  · obtain ⟨r,hr,atRow⟩ := XORSAT.mem_labels.mp board
    exact scope.1 r hr atRow
  · exact scope.2.names body

theorem trim_no_hidden {q : State} {v : Nat} (used : v ∈ Envelope.alphabet (trim q)) : v ∉ hidden q := by
  rcases List.mem_append.mp used with h | h
  · obtain ⟨e,mem,hv⟩ := XORSAT.mem_labels.mp h
    exact fun gone => projectFirst_omits [q.1] (hidden q) gone e mem hv
  · exact hidden_avoids (CNF.mem_distinctVars.mp h)

def trialCut (q : State × List Nat) : Option State :=
  let next := onCut q.1 q.2
  if next.2.length < q.1.2.length then some (trim next) else none

def find (q : State) : Option State := (Automatic.candidates q.2).findSome? (fun cut => trialCut (q,cut))

def step (q : State) : State := (find q).getD q

theorem trialCut_spec {q : State × List Nat} {z : State} (hit : trialCut q = some z) :
    z = trim (onCut q.1 q.2) ∧ z.2.length < q.1.2.length := by
  change (if (onCut q.1 q.2).2.length < q.1.2.length then some (trim (onCut q.1 q.2)) else none) = some z at hit
  split at hit
  · rename_i short
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨rfl,short⟩
  · contradiction

attribute [local irreducible] trialCut trim onCut in
theorem find_spec {q z : State} (hit : find q = some z) :
    ∃ cut ∈ Automatic.candidates q.2, z = trim (onCut q cut) ∧ z.2.length < q.2.length := by
  change (Automatic.candidates q.2).findSome? (fun cut => trialCut (q,cut)) = some z at hit
  obtain ⟨cut,used,answer⟩ := List.exists_of_findSome?_eq_some hit
  exact ⟨cut,used,trialCut_spec (q := (q,cut)) answer⟩

theorem step_scoped {q : State} {ns : List Nat} (scope : Envelope.Scoped ns q) : Envelope.Scoped ns (step q) := by
  cases h : find q with
  | none => simpa [step,h] using scope
  | some z =>
    obtain ⟨cut,_,same,_⟩ := find_spec h
    simpa [step,h,same] using trim_scoped (onCut_scoped scope cut)

theorem step_body (q : State) : (step q).2 ⊆ q.2 ∧ (step q).2.length ≤ q.2.length := by
  cases h : find q with
  | none => simp [step,h]
  | some z =>
    obtain ⟨cut,_,same,shorter⟩ := find_spec h
    exact ⟨by simpa [step,h,same,trim] using onCut_body_subset q cut,by simpa [step,h] using shorter.le⟩

theorem step_exact (q : State) (a : Assignment) : AffineUnitPropagation.Holds (step q) a ↔
    ∃ b, AffineUnitPropagation.Holds q b ∧ ∀ v ∈ Envelope.alphabet (step q), b v = a v := by
  cases h : find q with
  | none =>
    simp only [step,h,Option.getD_none]
    exact ⟨fun on => ⟨a,on,fun _ _ => rfl⟩,fun ⟨b,on,same⟩ => (state_agree same).mp on⟩
  | some z =>
    obtain ⟨cut,_,same,_⟩ := find_spec h
    let y := onCut q cut
    have alphabet : Envelope.alphabet (trim y) ⊆ Envelope.alphabet y :=
      alphabet_of_scoped (trim_scoped (Envelope.input_scoped y))
    simp only [step,h,Option.getD_some,same]
    constructor
    · intro fit
      obtain ⟨b,on,readout⟩ := (trim_exact y a).mp fit
      obtain ⟨c,model,agree⟩ := (onCut_exact q cut b).mp on
      exact ⟨c,model,fun v mem => (agree v (alphabet mem)).trans (readout v (trim_no_hidden mem))⟩
    · rintro ⟨b,on,agree⟩
      have inside := (onCut_exact q cut b).mpr ⟨b,on,fun _ _ => rfl⟩
      have trimmed := (trim_exact y b).mpr ⟨b,inside,fun _ _ => rfl⟩
      exact (state_agree agree).mp trimmed

def rounds (q : State) (n : Nat) : State := (step^[n]) q

def closure (f : CNF Nat) : State := rounds ([],f) f.length

theorem rounds_exact (q : State) (n : Nat) (a : Assignment) : AffineUnitPropagation.Holds (rounds q n) a ↔
    ∃ b, AffineUnitPropagation.Holds q b ∧ ∀ v ∈ Envelope.alphabet (rounds q n), b v = a v := by
  induction n generalizing a with
  | zero => exact ⟨fun on => ⟨a,on,fun _ _ => rfl⟩,fun ⟨b,on,same⟩ => (state_agree same).mp on⟩
  | succ n ih =>
    have eq : rounds q (n+1) = step (rounds q n) := Function.iterate_succ_apply' step n q
    rw [eq,step_exact]
    constructor
    · rintro ⟨b,inside,same⟩
      obtain ⟨c,origin,agree⟩ := (ih b).mp inside
      have subset := alphabet_of_scoped (step_scoped (Envelope.input_scoped (rounds q n)))
      exact ⟨c,origin,fun v mem => (agree v (subset mem)).trans (same v mem)⟩
    · rintro ⟨b,origin,agree⟩
      exact ⟨b,(ih b).mpr ⟨b,origin,fun _ _ => rfl⟩,agree⟩

theorem rounds_body (q : State) (n : Nat) : (rounds q n).2 ⊆ q.2 ∧ (rounds q n).2.length ≤ q.2.length := by
  induction n with
  | zero => exact ⟨List.Subset.refl _,le_rfl⟩
  | succ n ih =>
    rw [show rounds q (n+1) = step (rounds q n) from Function.iterate_succ_apply' step n q]
    exact ⟨fun _ mem => ih.1 ((step_body _).1 mem),(step_body _).2.trans ih.2⟩

theorem fixed_after (q : State) (n : Nat) (budget : q.2.length ≤ n) : find (rounds q n) = none := by
  induction n generalizing q with
  | zero =>
    cases h : find q with
    | none => exact h
    | some z =>
      have shorter := (find_spec h).choose_spec.2.2
      omega
  | succ n ih =>
    cases h : find q with
    | none =>
      have idle : step q = q := by simp [step,h]
      rw [rounds,Function.iterate_fixed idle,h]
    | some z =>
      have smaller := (find_spec h).choose_spec.2.2
      have one : step q = z := by simp [step,h]
      rw [rounds,Function.iterate_succ_apply,one]
      exact ih z (by omega)

theorem closure_fixed (f : CNF Nat) : find (closure f) = none := fixed_after ([],f) f.length le_rfl

theorem closure_sat (f : CNF Nat) : AffineClauseVolume.Satisfiable (closure f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,on⟩
    obtain ⟨b,origin,_⟩ := (rounds_exact ([],f) f.length a).mp on
    exact ⟨b,origin.2⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(rounds_exact ([],f) f.length b).mpr ⟨b,⟨by simp [AffineSystem.Holds],model⟩,fun _ _ => rfl⟩⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial
