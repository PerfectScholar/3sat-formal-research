import ResidualAffinePhaseMaskFeedback
import ResidualAffinePhaseMaskMinimumClauseNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open PairHalf

set_option maxHeartbeats 600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev S := encPair Q B
private abbrev O := encOption B

theorem mass_poly : ComputableInPolyTime mass C encUnary := by
  have erased := (length_list L).comp (flatten L)
  have count := unary_add' erased (length_list R)
  apply count.of_enc_eq
  intro f
  apply congrArg encUnary
  change mass f = f.flatten.length + f.length
  rw [← List.flatMap_id]
  induction f with
  | nil => rfl
  | cons r rest ih =>
    rw [mass_cons,ih,List.flatMap_cons,List.length_append,List.length_cons]
    simp only [id_eq]
    omega

attribute [local irreducible] Saturation.advance in
private theorem pair_step_poly : ComputableInPolyTime Saturation.step Q Q := by
  have select := optionElimWithInput (body := fun (_ : Query) r => r)
    Saturation.advance_poly id' (snd Q Q)
  exact select.of_enc_eq (fun q => by cases h : Saturation.advance q <;> simp [Saturation.step,h])

theorem step_poly : ComputableInPolyTime step Q Q :=
  pair_step_poly.comp (ImplicationAbsorption.compress_poly.comp MinimumClause.normalize_poly)

attribute [local irreducible] step mass in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let tally := mass_poly.comp (snd G C)
  let prior := fst Q Q
  let fresh := snd Q Q
  have fewer := unary_lt' (tally.comp fresh) (tally.comp prior)
  have result : ComputableInPolyTime (fun p : Query × Query => (p.2,!decide (mass p.2.2 < mass p.1.2)))
      (encPair Q Q) S := fresh.prod (bool_not.comp fewer)
  have update := result.comp ((id' (encIn := Q)).prod step_poly)
  exact ((snd Q B).ite id' (update.comp (fst Q B))).of_enc_eq (fun ⟨q,b⟩ => by cases b <;> rfl)

theorem Narrows.bits_le {f g : CNF Nat} (sub : Narrows f g) : (C f).length ≤ (C g).length := by
  change ((encList R) f).length ≤ ((encList R) g).length
  induction sub with
  | nil => exact le_rfl
  | drop r _ ih =>
    rw [encList_cons,List.length_append,length_frame]
    omega
  | keep row _ ih =>
    have head := length_encList_sublist L row
    change (R _).length ≤ (R _).length at head
    simp only [encList_cons,List.length_append,length_frame]
    omega

theorem state_bits (q : Query) (i : Nat) :
    (S (tick^[i] (q,false))).length ≤
      4 * ((q.1.length + q.2.length) * (2 * (G (q.1 ++ Saturation.pool q.2)).length + 1)) +
      2 * (C q.2).length + 4 := by
  obtain ⟨affine,ordinary,count⟩ := rounds_scope q i
  let current := step^[i] q
  let catalog := q.1 ++ Saturation.pool q.2
  have amount : current.1.length ≤ q.1.length + q.2.length := by
    change current.1.length + current.2.length ≤ q.1.length + q.2.length at count
    omega
  have rowSize (e : Eqn) (used : e ∈ current.1) : (E e).length ≤ (G catalog).length :=
    length_le_encList_of_mem E (affine used)
  have bits : (G current.1).length ≤ (q.1.length + q.2.length) * (2 * (G catalog).length + 1) :=
    (length_encList_le E current.1 rowSize).trans (Nat.mul_le_mul_right _ amount)
  have keep : (C current.2).length ≤ (C q.2).length := ordinary.bits_le
  have project := (tick_rounds q i).1
  change ((encPair Q B) (tick^[i] (q,false))).length ≤ _
  rw [length_encPair,project]
  change 2 * ((encPair G C) current).length + 1 + (B (tick^[i] (q,false)).2).length ≤ _
  rw [length_encPair]
  have flag : (B (tick^[i] (q,false)).2).length = 1 := by
    cases (tick^[i] (q,false)).2 <;> rfl
  change _ ≤ 4 * ((q.1.length + q.2.length) * (2 * (G catalog).length + 1)) + 2 * (C q.2).length + 4
  omega

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close Q Q := by
  let board := fst G C
  let formula := snd G C
  let count := (length_list R).comp formula
  let allowed := listAppend' board (Saturation.pool_poly.comp formula)
  have tally := unary_add' ((length_list E).comp board) count
  have terms : PolyBounded (fun q : Query => (Q q).length) (fun q => q.1.length + q.2.length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using tally.polyBounded_length
  have entry := ((PolyBounded.const 2).mul allowed.polyBounded_length).add (.const 1)
  have storage := terms.mul entry
  have bound := (((PolyBounded.const 4).mul storage).add
    ((PolyBounded.const 2).mul formula.polyBounded_length)).add (PolyBounded.const 4)
  have start : ComputableInPolyTime (fun q : Query => (q,false)) Q S := (id' (encIn := Q)).prod (const false)
  have run := ComputableInPolyTime.iterate (mass_poly.comp formula) start tick_poly bound
    (fun q i _ => state_bits q i)
  exact (fst Q B).comp run

attribute [local irreducible] PlaneWords.solve close MinimumClause.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have attempt : ComputableInPolyTime (fun q : Query => PlaneWords.solve (close q)) Q O :=
    PlaneWords.solve_poly.comp close_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) attempt MinimumClause.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : PlaneWords.solve (close q) <;> simp [solve,h])

theorem solveCNF_poly : ComputableInPolyTime solveCNF C O := solve_poly.comp MinimumClause.ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := by
  have program : ComputableInPolyTime (fun p : Probe => solve (compileMixed p)) encProbe O :=
    solve_poly.comp compileMixed_poly
  exact program.of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback
