import ResidualUnitBankAdaptiveScopeProjection

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SameScopeTrim (scope equalScope consequence fetch cache)

set_option maxHeartbeats 1500000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev T := encPair (encList N) (encList (encList B))
private abbrev EC := encList (encPair R T)
private abbrev Q := encPair (encPair C R) N

private theorem shared_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Clause Nat) × Nat => shared p.1.1 p.1.2 p.2) Q B := by
  let input := fst Q R
  let row := snd Q R
  have equal := SameScopeTrim.compare_scopes_poly.comp (input.fst'.snd'.prod row)
  have names := (map (fst N B)).comp row
  have check := bool_and' (bool_not.comp equal) (contains names input.snd')
  exact anyWithInput (test := fun (p : (CNF Nat × Clause Nat) × Nat) (q : Clause Nat) =>
    !equalScope p.1.2 q && (scope q).contains p.2)
    (fst (encPair C R) N).fst' check

private theorem boundary_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => boundaryClause p.1 p.2) (encPair C R) R :=
  filterWithInput (test := fun (p : CNF Nat × Clause Nat) (l : Literal Nat) => shared p.1 p.2 l.1) (snd C R)
    (shared_poly.comp ((fst (encPair C R) L).prod (snd (encPair C R) L).fst'))

theorem project_poly : ComputableInPolyTime project C C := by
  let context := encPair C EC
  let input := fst context R
  let row := snd context R
  have checked := SameScopeTrim.table_consequence_poly.comp
    ((SameScopeTrim.fetch_cached_poly.comp (input.snd'.prod row)).prod
      (boundary_poly.comp (input.fst'.prod row)))
  have filtered := filterWithInput
    (test := fun (p : CNF Nat × SameScopeTrim.Cache) r =>
      consequence (fetch p.2 r) (boundaryClause p.1 r)) (fst C EC) checked
  have output := mapWithInput (f := fun (p : CNF Nat × SameScopeTrim.Cache) r => boundaryClause p.1 r)
    filtered (boundary_poly.comp (input.fst'.prod row))
  exact output.comp (id'.prod SameScopeTrim.cache_poly)

theorem project_size (f : CNF Nat) : (C (project f)).length ≤ (C f).length :=
  (length_encList_map_le _ _ fun _ _ => length_encList_sublist _ List.filter_sublist).trans
    (length_encList_sublist _ List.filter_sublist)

def prepare (f : CNF Nat) : CNF Nat := project^[f.distinctVars.length] f

theorem prepare_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    (prepare f).Satisfiable ↔ f.Satisfiable := by
  have each (k : Nat) (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
      (project^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (ih _ (project_width width)).trans (project_sat f width)
  exact each _ f width

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ prepare f,r.length ≤ 3 := by
  have each (k : Nat) : ∀ r ∈ project^[k] f,r.length ≤ 3 := by
    induction k with
    | zero => exact width
    | succ k ih => rw [Function.iterate_succ_apply']; exact project_width ih
  exact each _

theorem prepare_eq_of_bound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {n : Nat}
    (enough : f.numVars ≤ n) : project (project^[n] f) = project^[n] f := by
  induction n generalizing f with
  | zero =>
    change project f = f
    by_contra neq
    have lt := project_change_decreases width neq
    omega
  | succ n ih =>
    by_cases eq : project f = f
    · rw [Function.iterate_fixed eq,eq]
    · have lt := project_change_decreases width eq
      rw [Function.iterate_succ_apply]
      exact ih (project_width width) (by omega)

theorem prepare_is_core {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : IsCore (prepare f) :=
  (project_fixed_iff (prepare_width width)).mp (prepare_eq_of_bound width (by simp [CNF.length_distinctVars]))

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have rounds : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.length) C encUnary :=
    (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  exact (iterate_spec rounds id' project_poly
    (fun f _ s => (C s).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ s _ h => (project_size s).trans h)
    (size := fun f => (C f).length)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem width_iff (f : CNF Nat) : NAE.SharedSelectors.widthCheck f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [NAE.SharedSelectors.widthCheck,List.all_eq_true]

theorem width_poly : ComputableInPolyTime NAE.SharedSelectors.widthCheck C B :=
  allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))

theorem P_eq_NP_of_shared_scope_core (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → IsCore f → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider
    (fun f => if NAE.SharedSelectors.widthCheck f then ask (prepare f) else false)
    (width_poly.ite (native.comp prepare_poly) (const false)) _ enc
  intro f
  change (if NAE.SharedSelectors.widthCheck f then ask (prepare f) else false) = true ↔
    (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  by_cases h : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff f).mp h
    rw [h,and_iff_right width]
    change ask (prepare f) = true ↔ f.Satisfiable
    exact (correct _ (prepare_width width) (prepare_is_core width)).trans (prepare_sat width)
  · have no := ((width_iff f).not).mp h
    simp [h,no]


/-- Run the certified projection before trying the existing terminal classes. -/
def tryProjected (f : CNF Nat) : Option Bool :=
  let g := f.unitPropagate
  if NAE.SharedSelectors.widthCheck g then leaf (prepare g) else none

theorem try_projected_exact {f : CNF Nat} {b : Bool} (found : tryProjected f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases small : NAE.SharedSelectors.widthCheck f.unitPropagate = true
  · have hit : leaf (prepare f.unitPropagate) = some b := by simpa [tryProjected,small] using found
    exact (leaf_exact hit).trans ((prepare_sat ((width_iff _).mp small)).trans (CNF.satisfiable_unitPropagate_iff _))
  · simp [tryProjected,small] at found

theorem try_projected_poly : ComputableInPolyTime tryProjected C (encOption B) :=
  (width_poly.ite (leaf_poly.comp prepare_poly) (const none)).comp Probe.unit_poly

def solveByProjection (fs : Banks) : Option Bool :=
  if fits fs then (tryProjected (fastObstruction fs)).map (fun b => !b) else none

theorem solve_by_projection_exact {fs : Banks} {b : Bool} (found : solveByProjection fs = some b) :
    Barrier.UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  unfold solveByProjection at found
  split at found
  · rename_i ready
    have shape := (fits_iff _).mp ready
    obtain ⟨value,answer,rfl⟩ := Option.map_eq_some_iff.mp found
    have after : (fastObstruction fs).Satisfiable ↔ (Barrier.obstruction fs).Satisfiable :=
      exists_congr (fun a => by rw [fastObstruction_eval shape a])
    have wide : ∀ g ∈ fs,∀ r ∈ g,r.length ≤ 2 := fun g hg r hr => by rw [(shape g hg).2.1 r hr]; decide
    have decideFor := (try_projected_exact answer).trans
      (after.trans ((Barrier.obstruction_exact shape).trans (not_congr (Barrier.reverse_iff_representable wide))))
    have flip : (!value = true) ↔ ¬ (value = true) := by cases value <;> simp
    exact ⟨shape,flip.trans ((not_congr decideFor).trans not_not)⟩
  · simp at found

theorem solve_by_projection_poly :
    ComputableInPolyTime solveByProjection Barrier.encBanks (encOption B) :=
  fits_poly.ite (optionMapWithInput (f := fun (_ : Banks) b => !b)
    (try_projected_poly.comp fastObstruction_poly) (bool_not.comp (snd Barrier.encBanks B))) (const none)

def solveWithProjection (d : Nat) (fs : Banks) : Option Bool :=
  (solveByProjection fs).orElse (fun _ => SwitchBarrier.MixedCore.solveWithScopes d fs)

theorem solve_with_projection_exact {d : Nat} {fs : Banks} {b : Bool}
    (found : solveWithProjection d fs = some b) :
    Barrier.UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  cases h : solveByProjection fs with
  | none => exact SwitchBarrier.MixedCore.solve_with_scopes_exact (by simpa [solveWithProjection,h] using found)
  | some r => exact solve_by_projection_exact (by simpa [solveWithProjection,h] using found : solveByProjection fs = some b)

theorem solve_with_projection_retains {d : Nat} {fs : Banks} {b : Bool}
    (old : SwitchBarrier.MixedCore.solveWithScopes d fs = some b) : solveWithProjection d fs = some b := by
  cases h : solveByProjection fs with
  | none => simpa [solveWithProjection,h] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((solve_by_projection_exact h).2.trans (SwitchBarrier.MixedCore.solve_with_scopes_exact old).2.symm)
    simp [solveWithProjection,h,same]

theorem solve_with_projection_poly (d : Nat) :
    ComputableInPolyTime (solveWithProjection d) Barrier.encBanks (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly solve_by_projection_poly (SwitchBarrier.MixedCore.solve_with_scopes_poly d)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection
