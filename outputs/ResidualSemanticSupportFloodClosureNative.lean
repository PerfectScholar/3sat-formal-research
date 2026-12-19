import ResidualSemanticSupportFloodClosure

/-! Charge the entire repeated boundary search using one bound on the encoded states. -/
namespace CanonicalResidual.SemanticSupport.FloodClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ForcedFlood (Plan guards)
open TwoTerminal (Names)

set_option maxHeartbeats 480000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev encPlan := encPair Ns C
private abbrev Ps := encList encPlan
private abbrev Q := encPair C Ps

theorem collision_poly : ComputableInPolyTime collision R encBool := by
  let atom := snd R L
  exact anyWithInput id' (contains (fst R L) (atom.fst'.prod (bool_not.comp atom.snd')))

private theorem invalid_poly : ComputableInPolyTime invalid C encBool :=
  bool_or' Probe.emptyRow_poly (collision_poly.comp (flatten L))

theorem restrictList_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.restrictList p.2) (encPair C R) C :=
  foldl_of_bounded_growth (snd C R) (fst C R) TwoTerminal.restrict_poly (growth := 0) fun f l => by
    simpa only [Nat.add_zero,ProjectionWidth.RelativeBorder.Minimum.bits] using
      ProjectionWidth.RelativeBorder.ForcedBatch.restrict_one_bits f l

theorem commit_poly : ComputableInPolyTime (fun p : CNF Nat × List Plan => commit p.1 p.2) Q C := by
  let packet := fst Q C
  let g := snd Q C
  have names := (CNF.computableInPolyTime_distinctVars N).comp g
  have cut := ForcedFlood.removed_poly.comp (names.prod packet.snd')
  have outer := TwoTerminal.outsideRows_poly.comp (packet.fst'.prod cut)
  have pinned := restrictList_poly.comp (outer.prod ((flatten L).comp g))
  have act := (invalid_poly.comp g).ite (const ([[]] : CNF Nat)) pinned
  have data : ComputableInPolyTime (fun p : CNF Nat × List Plan => (p,guards p.2))
      Q (encPair Q C) := id'.prod (ForcedFlood.guards_poly.comp (snd C Ps))
  exact (act.comp data).of_enc_eq (fun _ => rfl)

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) C C := by
  have pack : ComputableInPolyTime (fun f : CNF Nat => (f,ForcedFlood.plans k f)) C Q :=
    id'.prod (ForcedFlood.plans_poly k)
  exact (Probe.emptyRow_poly.ite (const ([[]] : CNF Nat)) (commit_poly.comp pack)).of_enc_eq (fun _ => rfl)

theorem saturate_poly (k : Nat) : ComputableInPolyTime (saturate k) C C := by
  have names := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have fuel : ComputableInPolyTime (fun f : CNF Nat => f.numVars+1) C encUnary :=
    (unary_succ.comp names).of_enc_eq fun f => by
      change encUnary (f.numVars + 1) = encUnary (f.distinctVars.length + 1)
      rw [CNF.length_distinctVars]
  have run := (iterate_spec fuel id' (advance_poly k)
    (fun f _ g => (C g).length ≤ (C f).length) (fun _ => le_rfl)
    (fun _ _ g _ h => (advance_encoding k g).trans h)
    (size := fun f => (C f).length) PolyBounded.self (fun _ _ _ _ h => h)).1
  exact run.of_enc_eq (fun _ => rfl)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (ForcedFlood.solve k f).orElse (fun _ => ForcedFlood.solve k (saturate k f))

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases prior : ForcedFlood.solve k f with
  | none =>
    have h' : ForcedFlood.solve k (saturate k f) = some b := by simpa [solve,prior] using h
    exact (ForcedFlood.solve_sound h').trans (saturate_sat k f)
  | some d => exact ForcedFlood.solve_sound (prior.trans (by simpa [solve,prior] using h))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C (encOption encBool) := by
  have old := ForcedFlood.solve_poly k
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) old
    (old.comp (saturate_poly k)) ((optionSome encBool).comp (snd C encBool))
  exact run.of_enc_eq fun f => by cases prior : ForcedFlood.solve k f <;> simp [solve,prior]

theorem solve_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : ForcedFlood.solve k f = some b) :
    solve k f = some b := by simp [solve,old]

theorem saturate_width (k : Nat) {f : CNF Nat} {w : Nat} (wide : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ saturate k f, r.length ≤ w := by
  unfold saturate
  generalize f.numVars+1 = n
  induction n with
  | zero => exact wide
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width k ih

private def widthCheck (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

private theorem widthCheck_iff (f : CNF Nat) : widthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthCheck,List.all_eq_true]

def prepareThree (k : Nat) (f : CNF Nat) : CNF Nat :=
  if widthCheck f then saturate k f else [[]]

theorem prepareThree_poly (k : Nat) : ComputableInPolyTime (prepareThree k) C C := by
  have check : ComputableInPolyTime widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact (check.ite (saturate_poly k) (const ([[]] : CNF Nat))).of_enc_eq (fun _ => rfl)

theorem prepareThree_fixed (k : Nat) (f : CNF Nat) :
    (∀ r ∈ prepareThree k f, r.length ≤ 3) ∧ advance k (prepareThree k f) = prepareThree k f := by
  unfold prepareThree
  split
  · rename_i good
    exact ⟨saturate_width k ((widthCheck_iff f).mp good),saturate_fixed k f⟩
  · exact ⟨by simp,rfl⟩

theorem prepareThree_exact (k : Nat) (f : CNF Nat) : (prepareThree k f).Satisfiable ↔ f ∈ ThreeSAT := by
  change (prepareThree k f).Satisfiable ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases good : widthCheck f = true
  · simpa [prepareThree,good] using saturate_sat k f
  · simp [prepareThree,good,CNF.Satisfiable,CNF.eval_cons]

def FixedThreeSAT (k : Nat) : Set (CNF Nat) :=
  {f | (∀ r ∈ f, r.length ≤ 3) ∧ advance k f = f ∧ f.Satisfiable}

theorem fixedThreeSAT_hard (k : Nat) : NPHard encCNF (FixedThreeSAT k) := by
  apply ThreeSAT_npHard.trans ⟨prepareThree k,prepareThree_poly k,?_⟩
  intro f
  change f ∈ ThreeSAT ↔
    (∀ r ∈ prepareThree k f, r.length ≤ 3) ∧
      advance k (prepareThree k f) = prepareThree k f ∧ (prepareThree k f).Satisfiable
  have fixed := prepareThree_fixed k f
  rw [and_iff_right fixed.1,and_iff_right fixed.2]
  exact (prepareThree_exact k f).symm

theorem P_eq_NP_of_fixed_solver (k : Nat) (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, (∀ r ∈ f, r.length ≤ 3) → advance k f = f → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ prepareThree k)
    (native.comp (prepareThree_poly k)) _ enc
  intro f
  have fixed := prepareThree_fixed k f
  exact (correct _ fixed.1 fixed.2).trans (prepareThree_exact k f)

end CanonicalResidual.SemanticSupport.FloodClosure
