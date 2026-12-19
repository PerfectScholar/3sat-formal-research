import ResidualUnitBankAdaptiveScopeWindow

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows)
open SameScopeTrim (words value)

set_option maxHeartbeats 1500000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev W := encList B
private abbrev Q := encPair C K
private abbrev Z := encPair Q (encPair W W)
private abbrev V := encPair Z N

theorem border_poly : ComputableInPolyTime border Q K :=
  ThreePortEdges.boundary_poly.comp (TwoTerminal.localRows_poly.prod (snd C K))

private theorem blended_poly : ComputableInPolyTime
    (fun p : (Query × (List Bool × List Bool)) × Nat =>
      blend p.1.1.2 (border p.1.1) p.1.2.1 p.1.2.2 p.2) V B := by
  let data := fst Z N
  let v := snd Z N
  let inside := data.fst'.snd'
  let outside := border_poly.comp data.fst'
  let inner := data.snd'.snd'
  let outer := data.snd'.fst'
  have localValue := SameScopeTrim.value_poly.comp ((inside.prod inner).prod v)
  have externalValue := SameScopeTrim.value_poly.comp ((outside.prod outer).prod v)
  exact (contains inside v).ite localValue externalValue

private theorem eval_words_poly : ComputableInPolyTime
    (fun p : Query × (List Bool × List Bool) =>
      (localRows p.1.1 p.1.2).eval (blend p.1.2 (border p.1) p.2.1 p.2.2)) Z B :=
  CNF.computableInPolyTime_eval (encV := N)
    (σ := fun (p : Query × (List Bool × List Bool)) => blend p.1.2 (border p.1) p.2.1 p.2.2)
    (TwoTerminal.localRows_poly.comp (fst Q (encPair W W))) blended_poly

private theorem allowed_poly : ComputableInPolyTime
    (fun p : Query × List Bool => allowed p.1 p.2) (encPair Q W) B := by
  let data := fst (encPair Q W) W
  let inner := snd (encPair Q W) W
  have check := eval_words_poly.comp (data.fst'.prod (data.snd'.prod inner))
  exact anyWithInput
    (test := fun (p : Query × List Bool) inner => (localRows p.1.1 p.1.2).eval
      (blend p.1.2 (border p.1) p.2 inner))
    (const (encOut := encList W) words) check

private theorem deny_poly : ComputableInPolyTime (fun p : Names × List Bool => deny p.1 p.2) (encPair K W) R := by
  let data := fst (encPair K W) N
  let v := snd (encPair K W) N
  exact mapWithInput (f := fun (p : Names × List Bool) v => (v,!(value p.1 p.2 v)))
    (fst K W) (v.prod (bool_not.comp SameScopeTrim.value_poly))

theorem summary_poly : ComputableInPolyTime summary Q C := by
  let data := fst Q W
  let word := snd Q W
  have reject := filterWithInput (test := fun (q : Query) w => !allowed q w)
    (const (encOut := encList W) words) (bool_not.comp allowed_poly)
  exact mapWithInput (f := fun q w => deny (border q) w) reject
    (deny_poly.comp ((border_poly.comp data).prod word))

theorem contract_poly : ComputableInPolyTime contract Q C :=
  listAppend' TwoTerminal.outsideRows_poly summary_poly

private theorem triple_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Nat => [p.1.1,p.1.2,p.2].dedup) (encPair (encPair N N) N) K := by
  let data := fst (encPair N N) N
  let z := snd (encPair N N) N
  exact (AutarkyProfile.dedup_poly N).comp (cons' data.fst' (cons' data.snd' (cons' z (const []))))

theorem catalogue_poly : ComputableInPolyTime catalogue C (encList K) := by
  let M := encPair C N
  let A := encPair M N
  let data := fst A N
  let z := snd A N
  let x := data.fst'.snd'
  let y := data.snd'
  have ns := CNF.computableInPolyTime_distinctVars N
  have finals := mapWithInput
    (f := fun (p : (CNF Nat × Nat) × Nat) z => [p.1.2,p.2,z].dedup)
    (ns.comp (fst M N).fst') (triple_poly.comp ((x.prod y).prod z))
  have middle := flatMapWithInput
    (f := fun (p : CNF Nat × Nat) y => p.1.distinctVars.map (fun z => [p.2,y,z].dedup))
    (ns.comp (fst C N)) finals
  exact flatMapWithInput
    (f := fun (f : CNF Nat) x => f.distinctVars.flatMap (fun y => f.distinctVars.map (fun z => [x,y,z].dedup)))
    ns middle

theorem find_poly : ComputableInPolyTime find C (encOption K) := by
  have fit : ComputableInPolyTime fitsWindow Q B :=
    unary_le' ((length_list N).comp border_poly) (const 3)
  exact findWithInput (test := fun (f : CNF Nat) s => fitsWindow (f,s)) catalogue_poly fit

theorem step_poly : ComputableInPolyTime step C C := by
  have search := optionElimWithInput (body := fun (f : CNF Nat) s => contract (f,s)) find_poly id' contract_poly
  exact (beq ScopeProjection.project_poly id').ite search ScopeProjection.project_poly

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem prepare_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    (prepare f).Satisfiable ↔ f.Satisfiable := by
  have each (k : Nat) (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
      (step^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (ih _ (step_width width)).trans (step_sat width)
  exact each _ f width

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ prepare f,r.length ≤ 3 := by
  have each (k : Nat) : ∀ r ∈ step^[k] f,r.length ≤ 3 := by
    induction k with
    | zero => exact width
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_width ih
  exact each _

theorem prepare_rows_bound (f : CNF Nat) : (prepare f).length ≤ f.length + 8 * f.numVars := by
  have each (n : Nat) : (step^[n] f).length ≤ f.length + 8 * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_rows_bound _).trans (by omega)
  simpa only [prepare,CNF.length_distinctVars] using each f.distinctVars.length

theorem prepare_eq_of_bound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {n : Nat}
    (enough : f.numVars ≤ n) : step (step^[n] f) = step^[n] f := by
  induction n generalizing f with
  | zero =>
    change step f = f
    by_contra neq
    have lt := step_changes_decrease width neq
    omega
  | succ n ih =>
    by_cases eq : step f = f
    · rw [Function.iterate_fixed eq,eq]
    · have lt := step_changes_decrease width eq
      rw [Function.iterate_succ_apply]
      exact ih (step_width width) (by omega)

theorem prepare_core {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ScopeProjection.IsCore (prepare f) ∧ NoWindow (prepare f) :=
  (step_fixed_iff (prepare_width width)).mp (prepare_eq_of_bound width (by simp [CNF.length_distinctVars]))

private def growth (f : CNF Nat) : Nat := 8 * (24 * (C f).length + 31)

private theorem name_size {f : CNF Nat} {v : Nat} (here : v ∈ f.distinctVars) : (N v).length ≤ (C f).length := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp here)
  calc
    _ ≤ (L (v,b)).length := length_le_encPair_left N B _
    _ ≤ (R r).length := SizedListEncoding.length_elem_le r _ hl
    _ ≤ (C f).length := SizedListEncoding.length_elem_le (encL := encList R) f r hr

private theorem summary_size {base : CNF Nat} {q : Query} (live : q.1.distinctVars ⊆ base.distinctVars)
    (small : (border q).length ≤ 3) : (C (summary q)).length ≤ growth base := by
  have rows (r : Clause Nat) (hr : r ∈ summary q) :
      (R r).length ≤ 3 * (4 * (C base).length + 5) := by
    have bounds := summary_row hr
    have lit (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2 * (C base).length + 2 := by
      have hv := (ThreePortEdges.mem_boundary.mp (bounds.2 l hl)).1
      obtain ⟨s,hs,b,here⟩ := CNF.mem_vars.mp hv
      have orig := live (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,(TwoTerminal.mem_local.mp hs).1,b,here⟩))
      have bits := name_size orig
      change (encPair N B l).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have cap := length_encList_le L r lit
    exact cap.trans ((Nat.mul_le_mul_right _ (bounds.1.le.trans small)).trans (by omega))
  have total := length_encList_le R (summary q) rows
  exact total.trans (by simpa only [growth,show
    2 * (3 * (4 * (C base).length + 5)) + 1 = 24 * (C base).length + 31 by omega]
    using (Nat.mul_le_mul_right (2 * (3 * (4 * (C base).length + 5)) + 1) (summary_count q)))

private theorem step_size {base f : CNF Nat} (live : f.distinctVars ⊆ base.distinctVars) :
    (C (step f)).length ≤ (C f).length + growth base := by
  by_cases before : ScopeProjection.project f = f
  · cases h : find f with
    | none => simp [step,before,h]
    | some s =>
      have old : (C (outsideRows f s)).length ≤ (C f).length :=
        length_encList_sublist R List.filter_sublist
      have new := summary_size (q := (f,s)) live (find_found h).2.2.2.2
      simpa [step,before,h,contract,encCNF,encList_append,List.length_append] using Nat.add_le_add old new
  · simpa [step,before] using (ScopeProjection.project_size f).trans (Nat.le_add_right ..)

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have grows : PolyBounded (fun f : CNF Nat => (C f).length) growth :=
    (PolyBounded.const 8).mul (((PolyBounded.const 24).mul .self).add (.const 31))
  exact (iterate_spec count id' step_poly
    (fun f i g => g.distinctVars ⊆ f.distinctVars ∧ (C g).length ≤ (C f).length + i * growth f)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun f i g _ h => ⟨fun _ v => h.1 (step_names g v),by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (step_size h.1).trans (Nat.add_le_add_right h.2 (growth f))⟩)
    (PolyBounded.self.add (count.polyBounded.mul grows))
    (fun _ _ _ hi h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1

theorem P_eq_NP_of_no_small_windows (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → ScopeProjection.IsCore f → NoWindow f →
      (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply ScopeProjection.P_eq_NP_of_shared_scope_core (fun f => ask (prepare f)) (native.comp prepare_poly) _ enc
  intro f width _
  exact (correct _ (prepare_width width) (prepare_core width).1 (prepare_core width).2).trans (prepare_sat width)


/-- Evaluate the terminal solver on the region-reduced formula. -/
def run (f : CNF Nat) : Option Bool :=
  let g := f.unitPropagate
  if NAE.SharedSelectors.widthCheck g then leaf (prepare g) else none

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) : b = true ↔ f.Satisfiable := by
  by_cases ok : NAE.SharedSelectors.widthCheck f.unitPropagate = true
  · have result : leaf (prepare f.unitPropagate) = some b := by simpa [run,ok] using found
    exact (leaf_exact result).trans ((prepare_sat ((ScopeProjection.width_iff _).mp ok)).trans
      (CNF.satisfiable_unitPropagate_iff _))
  · simp [run,ok] at found

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  (ScopeProjection.width_poly.ite (leaf_poly.comp prepare_poly) (const none)).comp Probe.unit_poly

def runBank (fs : Banks) : Option Bool :=
  if fits fs then (run (fastObstruction fs)).map (fun b => !b) else none

theorem run_bank_exact {fs : Banks} {b : Bool} (found : runBank fs = some b) :
    Barrier.UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  unfold runBank at found
  split at found
  · rename_i ready
    have shape := (fits_iff _).mp ready
    obtain ⟨value,answer,rfl⟩ := Option.map_eq_some_iff.mp found
    have after : (fastObstruction fs).Satisfiable ↔ (Barrier.obstruction fs).Satisfiable :=
      exists_congr (fun a => by rw [fastObstruction_eval shape a])
    have wide : ∀ g ∈ fs,∀ r ∈ g,r.length ≤ 2 :=
      fun g hg r hr => by rw [(shape g hg).2.1 r hr]; decide
    have truth := (run_exact answer).trans (after.trans ((Barrier.obstruction_exact shape).trans
      (not_congr (Barrier.reverse_iff_representable wide))))
    have flip : (!value = true) ↔ ¬ (value = true) := by cases value <;> simp
    exact ⟨shape,flip.trans ((not_congr truth).trans not_not)⟩
  · simp at found

theorem run_bank_poly : ComputableInPolyTime runBank Barrier.encBanks (encOption B) :=
  fits_poly.ite (optionMapWithInput (f := fun (_ : Banks) b => !b)
    (run_poly.comp fastObstruction_poly) (bool_not.comp (snd Barrier.encBanks B))) (const none)

def runWithWindows (d : Nat) (fs : Banks) : Option Bool :=
  (runBank fs).orElse (fun _ => ScopeProjection.solveWithProjection d fs)

theorem run_with_windows_exact {d : Nat} {fs : Banks} {b : Bool}
    (found : runWithWindows d fs = some b) :
    Barrier.UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  cases h : runBank fs with
  | none => exact ScopeProjection.solve_with_projection_exact (by simpa [runWithWindows,h] using found)
  | some r => exact run_bank_exact (by simpa [runWithWindows,h] using found : runBank fs = some b)

theorem run_with_windows_retains {d : Nat} {fs : Banks} {b : Bool}
    (old : ScopeProjection.solveWithProjection d fs = some b) : runWithWindows d fs = some b := by
  cases h : runBank fs with
  | none => simpa [runWithWindows,h] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((run_bank_exact h).2.trans (ScopeProjection.solve_with_projection_exact old).2.symm)
    simp [runWithWindows,h,same]

theorem run_with_windows_poly (d : Nat) :
    ComputableInPolyTime (runWithWindows d) Barrier.encBanks (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly run_bank_poly (ScopeProjection.solve_with_projection_poly d)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeWindow
