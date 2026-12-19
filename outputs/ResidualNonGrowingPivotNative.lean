import ResidualNonGrowingPivot
import ResidualGuardSupportSourceNative

namespace CanonicalResidual.NonGrowingPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev N := encNat
private abbrev I := encPair C N

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  (AutarkyProfile.dedup_poly R).comp
    (FourLiteralCollapse.normal_poly.comp GuardSupport.SourceProjection.tidy_poly)

theorem allowed_poly : ComputableInPolyTime allowed I encBool := by
  let size := length_list R
  let count := unary_mul' (size.comp (BoundedPivot.phase_poly false))
    (size.comp (BoundedPivot.phase_poly true))
  exact unary_le' count (size.comp BoundedPivot.localRows_poly)

theorem pick_poly : ComputableInPolyTime pick C (encOption N) :=
  findWithInput (test := fun f v => allowed (f,v))
    (CNF.computableInPolyTime_distinctVars N) allowed_poly

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun f v => normalize (BoundedPivot.output (f,v)))
    pick_poly id' (normalize_poly.comp BoundedPivot.output_poly)

private def invariant (f : CNF Nat) (_ : Nat) (g : CNF Nat) : Prop :=
  g.length ≤ f.length ∧ g.flatten ⊆ f.flatten ∧ ∀ r ∈ g,r.Nodup

private theorem initial (f : CNF Nat) : invariant f 0 (normalize f) :=
  ⟨normalize_length f,normalize_subset_literals f,fun _ => normalize_row_nodup f⟩

private theorem preserve {f g : CNF Nat} {i : Nat} (h : invariant f i g) :
    invariant f (i+1) (step g) :=
  ⟨(step_length g).trans h.1,(fun _ used => h.2.1 (step_literals g used)),step_row_nodup h.2.2⟩

/-- Workspace bound based on the original bit length, even if intermediate rows widen. -/
def storage (f : CNF Nat) : Nat :=
  let n := (C f).length
  n * (2 * (n * (2*n+1)) + 1)

private theorem storage_poly : PolyBounded (fun f => (C f).length) storage := by
  have n : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length) := .self
  have row := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  exact n.mul (((PolyBounded.const 2).mul row).add (.const 1))

theorem storage_of_rows {f g : CNF Nat} (count : g.length ≤ f.length)
    (literals : g.flatten ⊆ f.flatten) (unique : ∀ r ∈ g,r.Nodup) :
    (C g).length ≤ storage f := by
  let n := (C f).length
  have slots : f.flatten.length ≤ n := by
    simpa only [List.length_flatten] using GuardSupport.Folding.slots_le_bytes f
  have litBits (r : Clause Nat) (hr : r ∈ g) (l : Literal Nat) (hl : l ∈ r) :
      (L l).length ≤ n := by
    obtain ⟨old,ho,inside⟩ := List.mem_flatten.mp
      (literals (List.mem_flatten.mpr ⟨r,hr,hl⟩))
    exact (length_le_encList_of_mem L inside).trans (length_le_encList_of_mem R ho)
  have rowBits (r : Clause Nat) (hr : r ∈ g) : (R r).length ≤ n*(2*n+1) := by
    have sub : r.toFinset ⊆ f.flatten.toFinset := by
      intro l hl
      exact List.mem_toFinset.mpr (literals (List.mem_flatten.mpr
        ⟨r,hr,List.mem_toFinset.mp hl⟩))
    have width : r.length ≤ f.flatten.length := by
      rw [← List.toFinset_card_of_nodup (unique r hr)]
      exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    exact (length_encList_le L r (litBits r hr)).trans
      (Nat.mul_le_mul_right (2*n+1) (width.trans slots))
  exact (length_encList_le R g rowBits).trans
    (Nat.mul_le_mul_right (2*(n*(2*n+1))+1) (count.trans (length_le_length_encList R f)))

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have names := (CNF.computableInPolyTime_distinctVars N).comp normalize_poly
  have rounds := (length_list N).comp names
  exact (iterate_spec rounds normalize_poly step_poly invariant initial
    (fun _ _ _ _ h => preserve h) storage_poly
    (fun _ _ _ _ h => storage_of_rows h.1 h.2.1 h.2.2)).1

theorem prepare_storage (f : CNF Nat) : (C (prepare f)).length ≤ storage f := by
  have names := (CNF.computableInPolyTime_distinctVars N).comp normalize_poly
  have rounds := (length_list N).comp names
  have h := (iterate_spec rounds normalize_poly step_poly invariant initial
    (fun _ _ _ _ h => preserve h) storage_poly
    (fun _ _ _ _ h => storage_of_rows h.1 h.2.1 h.2.2)).2 f
  exact storage_of_rows h.1 h.2.1 h.2.2

/-- A solver for all residual fixed points at arbitrary width would close the bridge. -/
theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ f, pick f = none → (ask f = true ↔ f.Satisfiable))
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc := by
  let width (f : CNF Nat) := f.all fun r => decide (r.length ≤ 3)
  have widthNative : ComputableInPolyTime width C encBool :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  let run (f : CNF Nat) := if width f then ask (prepare f) else false
  have program : ComputableInPolyTime run C encBool :=
    widthNative.ite (native.comp prepare_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider run program _ enc
  intro f
  have fits : width f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [width,List.all_eq_true]
  change run f = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← fits]
  by_cases yes : width f = true
  · simpa [run,yes] using (correct (prepare f) (prepare_fixed f)).trans (prepare_sat f)
  · simp [run,yes]

end CanonicalResidual.NonGrowingPivot

#print axioms CanonicalResidual.NonGrowingPivot.prepare_sat
#print axioms CanonicalResidual.NonGrowingPivot.prepare_fixed
#print axioms CanonicalResidual.NonGrowingPivot.prepare_poly
#print axioms CanonicalResidual.NonGrowingPivot.prepare_storage
#print axioms CanonicalResidual.NonGrowingPivot.P_eq_NP_of_fixed_solver
