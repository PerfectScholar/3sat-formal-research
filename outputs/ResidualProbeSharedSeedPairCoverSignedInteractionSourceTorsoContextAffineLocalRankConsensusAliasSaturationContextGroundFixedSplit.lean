import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixed

/-! Condition a shared prepared state on one signed bit before expanding any exterior phase table. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 700000
attribute [local irreducible] Fixed.close Fixed.prepare Saturation.attempt ContextGround.plan

def conditioned (s : Mixed) (l : Lit) : Mixed := Fixed.close (ContextGround.rewrite s [l])

theorem conditioned_exact (s : Mixed) (l : Lit) (a : Nat → Bool) :
    (conditioned s l).1.Holds a ∧ (conditioned s l).2.eval a = true ↔
      s.1.Holds a ∧ s.2.eval a = true ∧ a l.1 = l.2 := by
  rw [conditioned,Fixed.close_exact,ContextGround.rewrite_exact]
  simp only [List.forall_mem_singleton]

def narrowRow (e : AffineEquation Nat) : Bool := Decidable.decide (e.vars.length ≤ 2)

def narrowAnswer (s : Mixed) : Option Bool :=
  if s.1.all narrowRow && s.2.all AffineBinaryAbsorption.binary then
    some (TwoSAT.solve (s.2 ++ AffineWidthTwo.asCNF s.1))
  else none

theorem narrow_recognizes (s : Mixed) :
    (narrowAnswer s).isSome = true ↔ AffineWidthTwo.Narrow s.1 ∧ ProjectedPins.Binary s.2 := by
  have checks : (s.1.all narrowRow && s.2.all AffineBinaryAbsorption.binary = true) ↔
      AffineWidthTwo.Narrow s.1 ∧ ProjectedPins.Binary s.2 := by
    simp only [Bool.and_eq_true,List.all_eq_true,narrowRow,AffineBinaryAbsorption.binary,decide_eq_true_eq]
    rfl
  unfold narrowAnswer
  by_cases ok : (s.1.all narrowRow && s.2.all AffineBinaryAbsorption.binary) = true
  · rw [ite_eq_left ok]
    exact iff_of_true rfl (checks.mp ok)
  · rw [ite_eq_right ok]
    exact iff_of_false (by decide) (mt checks.mpr ok)

theorem narrow_answer_exact {s : Mixed} {b : Bool}
    (hit : narrowAnswer s = some b) : b = true ↔ Satisfiable s := by
  have shape := (narrow_recognizes s).mp (by simp [hit])
  have checks :
      (s.1.all narrowRow && s.2.all AffineBinaryAbsorption.binary) = true :=
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e h => decide_eq_true (shape.1 e h),
      List.all_eq_true.mpr fun r h => decide_eq_true (shape.2 r h)⟩
  have computed : TwoSAT.solve (s.2 ++ AffineWidthTwo.asCNF s.1) = b := by
    unfold narrowAnswer at hit
    rw [ite_eq_left checks] at hit
    exact Option.some.inj hit
  have binary : ProjectedPins.Binary (s.2 ++ AffineWidthTwo.asCNF s.1) := by
    intro r used
    exact (List.mem_append.mp used).elim (shape.2 r) (AffineWidthTwo.asCNF_width _ r)
  rw [← computed,TwoSAT.solve_eq_true_iff, and_iff_right binary]
  simp only [CNF.Satisfiable,Satisfiable,CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact shape.1]
  exact exists_congr fun _ => and_comm

def onBranch (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (narrowAnswer s).orElse fun _ => Saturation.attempt rank cap held width s

theorem on_branch_exact {s : Mixed} {b : Bool} {rank cap held width : Nat}
    (hit : onBranch rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases h : narrowAnswer s with
  | none => exact Saturation.attempt_exact (by simpa only [onBranch,h,Option.orElse_none] using hit)
  | some answer =>
    have same : answer = b := by simpa only [onBranch,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ narrow_answer_exact h

def branch (rank cap held width : Nat) (s : Mixed) (l : Lit) : Option Bool :=
  onBranch rank cap held width (conditioned s l)

theorem branch_exact {s : Mixed} {l : Lit} {b : Bool} {rank cap held width : Nat}
    (hit : branch rank cap held width s l = some b) :
    b = true ↔ ∃ a, s.1.Holds a ∧ s.2.eval a = true ∧ a l.1 = l.2 :=
  (on_branch_exact hit).trans (exists_congr (conditioned_exact s l))

theorem branch_decided_of_narrow {s : Mixed} {l : Lit} {rank cap held width : Nat}
    (narrow : AffineWidthTwo.Narrow (conditioned s l).1)
    (binary : ProjectedPins.Binary s.2) :
    ∃ answer, branch rank cap held width s l = some answer := by
  have thin : ProjectedPins.Binary (conditioned s l).2 := by
    rw [conditioned,Fixed.close]
    exact Fixed.iterate_binary (ContextGround.rewrite_binary binary [l]) _
  obtain ⟨answer,verified⟩ := Option.isSome_iff_exists.mp ((narrow_recognizes _).mpr ⟨narrow,thin⟩)
  exact ⟨answer,by simp only [branch,onBranch,verified,Option.orElse_some]⟩

theorem rewrite_narrow_of_named {s : Mixed} {ps : Clause Nat}
    (fit : ∀ e ∈ s.1, e.vars.length ≤ 2 ∨
      (e.vars.length ≤ 3 ∧ ∃ l ∈ ps, l.1 ∈ e.vars)) :
    AffineWidthTwo.Narrow (ContextGround.rewrite s ps).1 := by
  intro row used
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp used
  rcases fit old ho with short | ⟨small,l,seen,inside⟩
  · exact (List.length_filter_le ..).trans short
  · have fewer : (ContextGround.reduceRow ps old).vars.length < old.vars.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      refine ⟨l.1,inside,?_⟩
      rcases l with ⟨v,b⟩
      cases b
      · simp only [ContextGround.assigned,List.contains_iff_mem.mpr seen,Bool.or_true,Bool.not_true,
          Bool.false_eq_true,not_false_eq_true]
      · simp only [ContextGround.assigned,List.contains_iff_mem.mpr seen,Bool.true_or,Bool.not_true,
          Bool.false_eq_true,not_false_eq_true]
    omega

theorem step_narrow {s : Mixed} (thin : AffineWidthTwo.Narrow s.1) :
    AffineWidthTwo.Narrow (Fixed.step s).1 := by
  by_cases done : ContextGround.plan s = []
  · simpa only [(Fixed.step_fixed s).mpr done] using thin
  · have changed : Fixed.step s = ContextGround.rewrite s (ContextGround.plan s) := by
      unfold Fixed.step Fixed.advance
      cases hp : ContextGround.plan s with
      | nil => exact (done hp).elim
      | cons p ps => rfl
    rw [changed]
    exact rewrite_narrow_of_named (fun row used => .inl (thin row used))

theorem narrow_after_first {s : Mixed}
    (thin : AffineWidthTwo.Narrow (Fixed.step s).1) (live : 0 < Fixed.fuel s) :
    AffineWidthTwo.Narrow (Fixed.close s).1 := by
  have all (j : Nat) (t : Mixed) (narrow : AffineWidthTwo.Narrow t.1) :
      AffineWidthTwo.Narrow ((Fixed.step^[j]) t).1 := by
    induction j generalizing t with
    | zero => exact narrow
    | succ j ih => rw [Function.iterate_succ_apply]; exact ih _ (step_narrow narrow)
  unfold Fixed.close
  rw [show Fixed.fuel s = (Fixed.fuel s - 1)+1 from (Nat.sub_add_cancel live).symm,
    Function.iterate_succ_apply]
  exact all _ _ thin

theorem plan_of_frame_unit {s : Mixed} {l : Lit} (thin : ProjectedPins.Binary s.2)
    (name : l.1 ∈ XORSAT.labels s.1) (unit : [l] ∈ s.2) :
    l ∈ ContextGround.plan s := by
  have scope : l.1 ∈ s.2.vars := CNF.mem_vars.mpr ⟨[l],unit,l.2,List.mem_cons_self⟩
  have found : ContextGround.pinRow l ∈ ContextComponent.onBlock (ContextComponent.frameFacts s.2) [l.1] := by
    apply (ContextComponent.local_fact_exact thin).mpr
    refine ⟨Nat.le_succ 1,fun v h => (List.mem_singleton.mp h).symm ▸ scope,
      List.Subset.refl _,fun a h => ?_⟩
    apply (ContextGround.pin_row_exact l a).mpr
    have row := (CNF.eval_eq_true_iff _ _).mp h _ unit
    simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff] using row
  exact (ContextGround.plan_exact s l).mpr ⟨name,fun a h => (ContextGround.pin_row_exact l a).mp
    ((AffineRelativeBasis.holds_append ..).mp h |>.2 _ (ContextComponent.on_block_iff.mp found).1)⟩

theorem close_narrow_of_pin {s : Mixed} {l : Lit} (learned : l ∈ ContextGround.plan s)
    (fit : ∀ e ∈ s.1, e.vars.length ≤ 2 ∨ (e.vars.length ≤ 3 ∧ l.1 ∈ e.vars)) :
    AffineWidthTwo.Narrow (Fixed.close s).1 := by
  have name := ((ContextGround.plan_exact s l).mp learned).1
  apply narrow_after_first (live := List.length_pos_of_mem name)
  have changed : Fixed.step s = ContextGround.rewrite s (ContextGround.plan s) := by
    unfold Fixed.step Fixed.advance
    cases hp : ContextGround.plan s with
    | nil => exact (List.not_mem_nil (hp ▸ learned)).elim
    | cons v vs => rfl
  rw [changed]
  exact rewrite_narrow_of_named fun e he => (fit e he).imp id
    (fun ⟨width,live⟩ => ⟨width,l,learned,live⟩)

def combine (p : Option Bool × Option Bool) : Option Bool :=
  if p.1 == some true || p.2 == some true then some true
  else if p.1 == some false && p.2 == some false then some false
  else none

theorem combine_both (left right : Bool) : combine (some left,some right) = some (left || right) := by
  cases left <;> cases right <;> rfl

private theorem combine_exact {l r : Option Bool} {P Q : Prop} {b : Bool}
    (left : ∀ x, l = some x → (x = true ↔ P))
    (right : ∀ x, r = some x → (x = true ↔ Q))
    (hit : combine (l,r) = some b) : b = true ↔ P ∨ Q := by
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
    simp [combine] at left right hit ⊢ <;> subst b <;> simp_all

def afterLow (rank cap held width : Nat) (s : Mixed) (v : Nat) (low : Option Bool) : Option Bool :=
  if low == some true then some true
  else combine (low,branch rank cap held width s (v,true))

def tryAt (rank cap held width : Nat) (s : Mixed) (v : Nat) : Option Bool :=
  afterLow rank cap held width s v (branch rank cap held width s (v,false))

theorem try_at_pair (rank cap held width : Nat) (s : Mixed) (v : Nat) :
    tryAt rank cap held width s v =
      combine (branch rank cap held width s (v,false),branch rank cap held width s (v,true)) := by
  unfold tryAt afterLow
  cases branch rank cap held width s (v,false) with
  | none => rfl
  | some b => cases b <;> rfl

theorem try_at_exact {s : Mixed} {v : Nat} {b : Bool} {rank cap held width : Nat}
    (hit : tryAt rank cap held width s v = some b) : b = true ↔ Satisfiable s := by
  rw [try_at_pair] at hit
  refine (combine_exact (fun _ => branch_exact) (fun _ => branch_exact) hit).trans ?_
  constructor
  · rintro (⟨a,h₁,h₂,_⟩ | ⟨a,h₁,h₂,_⟩) <;> exact ⟨a,h₁,h₂⟩
  · rintro ⟨a,h₁,h₂⟩
    cases value : a v
    · exact .inl ⟨a,h₁,h₂,value⟩
    · exact .inr ⟨a,h₁,h₂,value⟩

def candidates (s : Mixed) : List Nat := (s.2.vars ++ XORSAT.labels s.1).dedup

theorem mem_candidates {s : Mixed} {v : Nat} :
    v ∈ candidates s ↔ v ∈ s.2.vars ∨ v ∈ XORSAT.labels s.1 := by
  simp only [candidates,List.mem_dedup,List.mem_append]

def scan (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (candidates s).findSome? (tryAt rank cap held width s)

theorem scan_exact {s : Mixed} {b : Bool} {rank cap held width : Nat}
    (hit : scan rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨_,_,trial⟩ := List.exists_of_findSome?_eq_some hit
  exact try_at_exact trial

theorem scan_of_trial {s : Mixed} {v : Nat} {b : Bool} {rank cap held width : Nat}
    (inPool : v ∈ candidates s) (trial : tryAt rank cap held width s v = some b) :
    scan rank cap held width s = some b := by
  cases found : scan rank cap held width s with
  | none =>
    have nope := List.findSome?_eq_none_iff.mp found v inPool
    cases trial.symm.trans nope
  | some ans =>
    have same := Bool.eq_iff_iff.mpr ((scan_exact found).trans (try_at_exact trial).symm)
    exact congrArg some same

def onPrepared (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (Saturation.attempt rank cap held width s).orElse fun _ => scan rank cap held width s

theorem on_prepared_exact {s : Mixed} {b : Bool} {rank cap held width : Nat}
    (hit : onPrepared rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases h : Saturation.attempt rank cap held width s with
  | none => exact scan_exact (by simpa only [onPrepared,h,Option.orElse_none] using hit)
  | some ans =>
    have same : ans = b := by simpa only [onPrepared,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ Saturation.attempt_exact h

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  onPrepared rank cap held width (Fixed.prepare s)

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {f : CNF Nat} {b : Bool} {rank cap held width : Nat}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  ((on_prepared_exact hit).trans (Fixed.prepare_sat _)).trans (Raw.decode_sat _)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width f).orElse fun _ => ContextGround.solveCNF rank cap held width f

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} {rank cap held width : Nat}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt rank cap held width f with
  | none => exact ContextGround.solve_cnf_exact (by simpa only [solveCNF,h,Option.orElse_none] using hit)
  | some ans =>
    have same : ans = b := by simpa only [solveCNF,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ attempt_exact h

theorem solve_cnf_retains {f : CNF Nat} {b : Bool} {rank cap held width : Nat}
    (old : Fixed.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  cases h : attempt rank cap held width f with
  | some ans =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (Fixed.solve_cnf_exact old).symm)
    simp only [solveCNF,h,Option.orElse_some,same]
  | none =>
    have before : Fixed.attempt rank cap held width f = none := by
      cases check : Fixed.attempt rank cap held width f with
      | none => rfl
      | some ans =>
        change Saturation.attempt rank cap held width (Fixed.prepare (Raw.decode f)) = some ans at check
        simp only [attempt,attemptMixed,onPrepared,check,Option.orElse_some] at h
        exact h
    have prior : ContextGround.solveCNF rank cap held width f = some b :=
      by simpa only [Fixed.solveCNF,before,Option.orElse_none] using old
    simp only [solveCNF,h,Option.orElse_none,prior]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Split
