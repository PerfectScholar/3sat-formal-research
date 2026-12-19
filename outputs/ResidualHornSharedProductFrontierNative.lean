import ResidualHornSharedProductFrontier

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Frontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)
open SharedJoinHardness (Frames encFrames)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundary_cnf_poly)

set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev F := encFrames
private abbrev R := BatchBinary.encRow
private abbrev L := encPair N B
private abbrev O := encOption B

private theorem absorb_poly : ComputableInPolyTime absorb F F :=
  (AffineAbsorption.retain_poly.comp ((snd C G).prod (fst C G))).prod (snd C G)

private theorem exterior_poly : ComputableInPolyTime affineExterior F K := by
  let f := fst F N
  let v := snd F N
  let occurs := contains ((CNF.computableInPolyTime_vars N).comp f.fst') v
  exact filterWithInput (test := fun (p : Frames) v => !p.1.vars.contains v)
    (AffineRows.labels_poly.comp (snd C G)) (bool_not.comp occurs)

private theorem forget_affine_poly : ComputableInPolyTime forgetAffine F F :=
  (fst C G).prod (AffineRows.project_poly.comp ((snd C G).prod exterior_poly))

private theorem forget_binary_poly : ComputableInPolyTime forgetBinary F F :=
  (boundary_cnf_poly.comp ((fst C G).prod (AffineRows.labels_poly.comp (snd C G)))).prod (snd C G)

theorem candidate_poly : ComputableInPolyTime candidate F F :=
  absorb_poly.comp (forget_binary_poly.comp (forget_affine_poly.comp absorb_poly))

private theorem size_poly : ComputableInPolyTime size F U :=
  unary_add' ((length_list N).comp ((CNF.computableInPolyTime_distinctVars N).comp (fst C G)))
    ((length_list N).comp (AffineRows.labels_poly.comp (snd C G)))

theorem step_poly : ComputableInPolyTime step F F :=
  ((unary_lt' (size_poly.comp candidate_poly) size_poly).ite candidate_poly id').of_enc_eq
    (fun p => by simp [step,Function.comp_apply])

private def labelCount (p : Frames) : Nat := (coordinateNames p).length
private def labelBits (p : Frames) : Nat := (K (coordinateNames p)).length
private def namesBudget (p : Frames) : Nat := labelCount p * (2 * labelBits p + 1)
private def rowBudget (p : Frames) : Nat := 2 * (2 * (2 * labelBits p + 2) + 1)
private def binaryBudget (p : Frames) : Nat :=
  (1 + 2 * labelCount p + 4 * (labelCount p)^2) * (2 * rowBudget p + 1)
private def affineBudget (p : Frames) : Nat := p.2.length * (4 * namesBudget p + 5)

def sizeBudget (p : Frames) : Nat := (F p).length + (2 * binaryBudget p + affineBudget p)

private theorem list_size {α : Type} (enc : α ↪ List Bool) (xs : List α) (w : Nat)
    (small : ∀ x ∈ xs,(enc x).length ≤ w) : (encList enc xs).length ≤ xs.length * (2*w+1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := small a List.mem_cons_self
    have rest := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    rw [encList_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem count_labels {p : Frames} {ns : Names} (nodup : ns.Nodup) (scope : ns ⊆ coordinateNames p) :
    ns.length ≤ labelCount p := by
  have included : ns.toFinset ⊆ (coordinateNames p).toFinset :=
    fun _ h => List.mem_toFinset.mpr (scope (List.mem_toFinset.mp h))
  have distinct : (coordinateNames p).Nodup := List.nodup_dedup _
  unfold labelCount
  rw [← List.toFinset_card_of_nodup nodup,← List.toFinset_card_of_nodup distinct]
  exact Finset.card_le_card included

private theorem row_size {p : Frames} {r : Clause Nat} (thin : r.length ≤ 2)
    (scope : ∀ l ∈ r,l.1 ∈ coordinateNames p) : (R r).length ≤ rowBudget p := by
  have lit (l : Literal Nat) (h : l ∈ r) : (L l).length ≤ 2 * labelBits p + 2 := by
    have cost := length_le_encList_of_mem N (scope l h)
    rw [length_encPair,encBool_apply]
    simp only [List.length_cons,List.length_nil]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cost) 1) 1
  exact (list_size L r _ lit).trans (Nat.mul_le_mul_right _ thin)

private structure Fits (p q : Frames) : Prop where
  binaryScope : q.1.vars ⊆ coordinateNames p
  affineScope : XORSAT.labels q.2 ⊆ coordinateNames p
  affineCount : q.2.length ≤ p.2.length
  binarySize : (C q.1).length ≤ (C p.1).length + binaryBudget p
  affineSize : (G q.2).length ≤ (G p.2).length + affineBudget p

private theorem initial_fits (p : Frames) : Fits p p := by
  refine ⟨fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h),
    fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h),le_rfl,?_ ,?_⟩ <;> omega

private theorem candidate_fits {p q : Frames} (old : Fits p q) : Fits p (candidate q) := by
  have binaryScope : (candidate q).1.vars ⊆ coordinateNames p :=
    fun _ h => old.binaryScope (candidate_binary_scope q h).2
  have affineScope : XORSAT.labels (candidate q).2 ⊆ coordinateNames p :=
    fun _ h => old.affineScope (candidate_affine_scope q h).1
  have affinity := (candidate_affine_length q).trans old.affineCount
  have cap := count_labels (XORSAT.nodup_labels _) affineScope
  have binaryCount : (candidate q).1.length ≤ 1 + 2*labelCount p + 4*(labelCount p)^2 := by
    have sq := Nat.pow_le_pow_left cap 2
    exact (candidate_binary_length q).trans (by omega)
  have clauseCost (r : Clause Nat) (on : r ∈ (candidate q).1) : (R r).length ≤ rowBudget p :=
    row_size (candidate_thin q r on) (fun l lit => binaryScope (CNF.mem_vars.mpr ⟨r,on,l.2,lit⟩))
  have binaryCost : (C (candidate q).1).length ≤ binaryBudget p :=
    (list_size R _ _ clauseCost).trans (Nat.mul_le_mul_right _ binaryCount)
  have labelCap := count_labels (XORSAT.nodup_labels _) old.affineScope
  have currentLabels : (K (XORSAT.labels q.2)).length ≤ namesBudget p :=
    (list_size N (XORSAT.labels q.2) (labelBits p) (fun _ h => length_le_encList_of_mem N (old.affineScope h))).trans
      (Nat.mul_le_mul_right _ labelCap)
  have projectedSize := AffineRows.project_size (absorb q).2 (affineExterior (absorb q))
  change (G (candidate q).2).length ≤ q.2.length * (4 * (K (XORSAT.labels q.2)).length + 5) at projectedSize
  have affineCost : (G (candidate q).2).length ≤ affineBudget p :=
    projectedSize.trans (Nat.mul_le_mul old.affineCount (by omega))
  exact ⟨binaryScope,affineScope,affinity,binaryCost.trans (Nat.le_add_left ..),affineCost.trans (Nat.le_add_left ..)⟩

private theorem step_fits {p q : Frames} (old : Fits p q) : Fits p (step q) := by
  by_cases small : size (candidate q) < size q
  · simpa only [step,small,ite_true] using candidate_fits old
  · simpa only [step,small,ite_false] using old

private theorem fit_size {p q : Frames} (fit : Fits p q) : (F q).length ≤ sizeBudget p := by
  have b := fit.binarySize
  have g := fit.affineSize
  change (encPair C G q).length ≤ (encPair C G p).length + (2 * binaryBudget p + affineBudget p)
  rw [length_encPair,length_encPair]
  omega

theorem iterate_size (p : Frames) (n : Nat) : (F ((step^[n]) p)).length ≤ sizeBudget p := by
  apply fit_size
  induction n with
  | zero => exact initial_fits p
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_fits ih

private theorem sizeBudget_poly : PolyBounded (fun p => (F p).length) sizeBudget := by
  let names := SharedQuadratic.coordinateNames_poly
  have n : PolyBounded (fun p => (F p).length) labelCount := by
    change PolyBounded (fun p => (F p).length) (fun p => (coordinateNames p).length)
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using ((length_list N).comp names).polyBounded_length
  have len : PolyBounded (fun p => (F p).length) labelBits := names.polyBounded_length
  have rows : PolyBounded (fun p : Frames => (F p).length) (fun p => p.2.length) := by
    simpa [encUnary_apply] using ((length_list encEqn).comp (snd C G)).polyBounded_length
  have affine := rows.mul (((PolyBounded.const 4).mul (n.mul (((PolyBounded.const 2).mul len).add (.const 1)))).add (.const 5))
  have row := (PolyBounded.const 2).mul
    (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul len).add (.const 2))).add (.const 1))
  have count := ((PolyBounded.const 1).add ((PolyBounded.const 2).mul n)).add
    ((PolyBounded.const 4).mul (n.mul n))
  have ordinary := count.mul (((PolyBounded.const 2).mul row).add (.const 1))
  change PolyBounded (fun p => (F p).length) (fun p => sizeBudget p)
  simpa only [sizeBudget,affineBudget,namesBudget,binaryBudget,rowBudget,pow_two] using
    (PolyBounded.self.add (((PolyBounded.const 2).mul ordinary).add affine))

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  let advance : ComputableInPolyTime (fun p : Unit × Frames => step p.2) (encPair encUnit F) F :=
    step_poly.comp (snd encUnit F)
  exact iterateWith (par := fun _ : Frames => ()) (step := fun _ => step)
    (const ()) size_poly id' advance sizeBudget_poly (fun p i _ => iterate_size p i)

theorem decide_core_poly : ComputableInPolyTime decideCore F O := by
  have ordinary : ComputableInPolyTime (fun p : Frames => p.1.eval (fun _ => false)) F B :=
    CNF.computableInPolyTime_eval (fst C G) (const (encIn := encPair F N) (encOut := B) false)
  let affine := XORSAT.computableInPolyTime_solve.comp (snd C G)
  exact ((beq size_poly (const 0)).ite ((optionSome B).comp (bool_and' ordinary affine)) BranchReplay.solve_poly).of_enc_eq
    (fun p => by simp [decideCore,Function.comp_apply])

private theorem try_reduced_poly : ComputableInPolyTime tryReduced F O := by
  let short := allWithInput (test := fun (_ : Frames) r => binaryCheck r) (fst C G)
    (SharedQuadratic.binaryCheck_poly.comp (snd F R))
  exact short.ite (decide_core_poly.comp reduce_poly) (const none)

theorem solve_poly : ComputableInPolyTime solve F O :=
  (optionElimWithInput (body := fun (_ : Frames) b => some b) try_reduced_poly BranchReplay.solve_poly
    ((optionSome B).comp (snd F B))).of_enc_eq (fun p => by cases h : tryReduced p <;> simp [solve,h])

theorem P_eq_NP_of_fixed_core_solver (decider : Frames → Bool) (time : ComputableInPolyTime decider F B)
    (exactOnCore : ∀ p,Thin p.1 → step p = p → (decider p = true ↔ SharedJoinHardness.Joint p))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply SharedJoinHardness.P_eq_NP_of_compiled_frame_solver (decider ∘ reduce) (time.comp reduce_poly) _ enc
  intro f _
  let p := SharedJoinHardness.summarize (SharedJoinHardness.encode f)
  have thin : Thin p.1 := SharedBinary.frame_binary 1 _
  have coreThin := (iterate_exact thin (size p)).1
  exact (exactOnCore (reduce p) coreThin (reduce_fixed p)).trans (reduce_exact thin)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Frontier
