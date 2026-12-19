import ResidualUnitBankAdaptiveSymbolicBlock

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SymbolicBlock

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1500000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev Q := encPair C K
private abbrev O := encPair K C

private theorem fold_take_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query => fold p.1 (p.2.take k)) Q C := by
  induction k with
  | zero => exact fst C K
  | succ k ih =>
    let names := snd C K
    let empty := (listIsEmpty' N).comp names
    let hd := listHeadDWithInput names (const 0)
    let tail := (listTail N).comp names
    have next := WidthThreeProjection.candidate_poly.comp ((fst C K).prod hd)
    have move := ih.comp (next.prod tail)
    exact (empty.ite (fst C K) move).of_enc_eq (fun ⟨f,s⟩ => by cases s <;> rfl)

theorem compile_poly : ComputableInPolyTime compile Q C := fold_take_poly 3

theorem offer_poly : ComputableInPolyTime (fun p : Query => offer p.1 p.2) Q (encOption O) := by
  let packed := encPair K C
  let result := ((optionSome O).comp (id' (encIn := packed)))
  have done : ComputableInPolyTime
      (fun p : Names × CNF Nat => if NAE.SharedSelectors.widthCheck p.2 then some p else none)
      packed (encOption O) :=
    (ScopeProjection.width_poly.comp (snd K C)).ite result (const none)
  exact done.comp ((snd C K).prod compile_poly)

theorem pick_poly : ComputableInPolyTime pick C (encOption O) :=
  findSome_poly (encC := C) (encO := O) (offer := offer) ScopeWindow.catalogue_poly offer_poly

theorem step_poly : ComputableInPolyTime step C C := by
  have finish := optionElimWithInput (body := fun (_ : CNF Nat) (a : Offer) => a.2) pick_poly id'
    (snd C O).snd'
  exact (beq ScopeWindow.step_poly id').ite finish ((AutarkyProfile.dedup_poly R).comp ScopeWindow.step_poly)

def safeStep (f : CNF Nat) : CNF Nat := if NAE.SharedSelectors.widthCheck f then step f else f

theorem safe_step_names (f : CNF Nat) : (safeStep f).distinctVars ⊆ f.distinctVars := by
  by_cases ok : NAE.SharedSelectors.widthCheck f = true
  · simpa [safeStep,ok] using step_names f
  · simp [safeStep,ok]

theorem safe_step_shape (f : CNF Nat) : safeStep f = f ∨
    ((safeStep f).Nodup ∧ ∀ r ∈ safeStep f,r.length ≤ 3) := by
  by_cases ok : NAE.SharedSelectors.widthCheck f = true
  · simpa [safeStep,ok] using step_shape ((ScopeProjection.width_iff _).mp ok)
  · exact Or.inl (by simp [safeStep,ok])

theorem safe_step_poly : ComputableInPolyTime safeStep C C :=
  ScopeProjection.width_poly.ite step_poly id'

def prepare (f : CNF Nat) : CNF Nat := safeStep^[f.distinctVars.length] f

private theorem safe_step_eq {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : safeStep f = step f := by
  simp [safeStep,(ScopeProjection.width_iff _).mpr width]

theorem prepare_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    (prepare f).Satisfiable ↔ f.Satisfiable := by
  have each (k : Nat) (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
      (safeStep^[k] f).Satisfiable ↔ f.Satisfiable := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply,safe_step_eq width]
      exact (ih _ (step_width width)).trans (step_sat width)
  exact each _ f width

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ prepare f,r.length ≤ 3 := by
  have each (k : Nat) : ∀ r ∈ safeStep^[k] f,r.length ≤ 3 := by
    induction k with
    | zero => exact width
    | succ k ih => rw [Function.iterate_succ_apply',safe_step_eq ih]; exact step_width ih
  exact each _

theorem prepare_eq_of_bound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {n : Nat}
    (enough : f.numVars ≤ n) : step (safeStep^[n] f) = safeStep^[n] f := by
  induction n generalizing f with
  | zero =>
    change step f = f
    by_contra neq
    have lt := step_changes_decrease width neq
    omega
  | succ n ih =>
    by_cases eq : step f = f
    · have fixed : safeStep f = f := (safe_step_eq width).trans eq
      rw [Function.iterate_fixed fixed,eq]
    · have lt := step_changes_decrease width eq
      rw [Function.iterate_succ_apply,safe_step_eq width]
      exact ih (step_width width) (by omega)

theorem prepare_core {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ScopeWindow.NoWindow (prepare f) ∧ NoShortBlock (prepare f) :=
  (step_fixed_iff (prepare_width width)).mp (prepare_eq_of_bound width (by simp [CNF.length_distinctVars]))

theorem rounds_shape (f : CNF Nat) (k : Nat) : let g := safeStep^[k] f
    g.distinctVars ⊆ f.distinctVars ∧ (g = f ∨ (g.Nodup ∧ ∀ r ∈ g,r.length ≤ 3)) := by
  induction k with
  | zero => exact ⟨fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let g := safeStep^[k] f
    have names : g.distinctVars ⊆ f.distinctVars := ih.1
    refine ⟨fun _ used => names (safe_step_names g used),?_⟩
    rcases safe_step_shape g with eq | ready
    · rw [eq]
      exact ih.2
    · exact Or.inr ready

private def storageLimit (n : Nat) : Nat := n + WidthThreeProjection.inventory (2*n) * (24*n+31)

private theorem inventory_le {m n : Nat} (bound : m ≤ n) :
    WidthThreeProjection.inventory m ≤ WidthThreeProjection.inventory n := by
  unfold WidthThreeProjection.inventory
  gcongr

theorem storage_poly : PolyBounded (fun f : CNF Nat => (C f).length)
    (fun f => storageLimit (C f).length) := by
  let n : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length) := .self
  let t := (PolyBounded.const 2).mul n
  let q := (PolyBounded.const 1).add (t.mul ((PolyBounded.const 1).add
    (t.mul ((PolyBounded.const 1).add t))))
  exact n.add (q.mul (((PolyBounded.const 24).mul n).add (.const 31)))

theorem storage_of_shape {f g : CNF Nat} (visible : g.distinctVars ⊆ f.distinctVars)
    (shape : g = f ∨ (g.Nodup ∧ ∀ r ∈ g,r.length ≤ 3)) :
    (C g).length ≤ storageLimit (C f).length := by
  let n := (C f).length
  let reserve := BinaryCoreSummary.literals f.distinctVars
  rcases shape with eq | ⟨distinct,width⟩
  · rw [eq]
    exact Nat.le_add_right ..
  · have names : f.distinctVars.length ≤ n := by
      rw [CNF.length_distinctVars]
      exact (List.toFinset_card_le f.vars).trans (SAT.length_vars_le f)
    have signed : reserve.length ≤ 2*n := by
      have len : reserve.length = 2*f.distinctVars.length := by
        simp [reserve,BinaryCoreSummary.literals,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
      exact len ▸ Nat.mul_le_mul_left 2 names
    have listed : g ⊆ ConsequenceClosure.shortWords reserve 3 := by
      intro r hr
      apply ConsequenceClosure.mem_shortWords.mpr
      refine ⟨width r hr,?_⟩
      intro l hl
      exact (BinaryCoreSummary.mem_literals _ _).mpr
        (visible (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)))
    have count : g.length ≤ WidthThreeProjection.inventory (2*n) :=
      (distinct.length_le_of_subset listed).trans
        ((WidthThreeProjection.shortWords_count reserve).le.trans (inventory_le signed))
    have rowBits (r : Clause Nat) (hr : r ∈ g) : (R r).length ≤ 3*(4*n+5) := by
      have lit (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2*n+2 := by
        have hv := visible (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))
        obtain ⟨q,hq,b,hname⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
        have len : (N l.1).length ≤ n :=
          (length_le_encPair_left N B (l.1,b)).trans
            ((length_le_encList_of_mem L hname).trans (length_le_encList_of_mem R hq))
        change (encPair N B l).length ≤ _
        rw [length_encPair]
        simp only [encBool_apply,List.length_singleton]
        omega
      exact (length_encList_le L r lit).trans
        ((Nat.mul_le_mul_right _ (width r hr)).trans (by omega))
    have total := length_encList_le R g rowBits
    rw [show 2*(3*(4*n+5))+1 = 24*n+31 by omega] at total
    exact (total.trans (Nat.mul_le_mul_right (24*n+31) count)).trans (Nat.le_add_left ..)

theorem rounds_storage (f : CNF Nat) (k : Nat) : (C (safeStep^[k] f)).length ≤ storageLimit (C f).length :=
  storage_of_shape (rounds_shape f k).1 (rounds_shape f k).2

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  iterate ((length_list N).comp (CNF.computableInPolyTime_distinctVars N))
    id' safe_step_poly storage_poly (fun f k _ => rounds_storage f k)

theorem P_eq_NP_of_no_short_blocks (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → ScopeWindow.NoWindow f → NoShortBlock f →
      (ask f = true ↔ f.Satisfiable)) {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply ScopeWindow.P_eq_NP_of_no_small_windows (fun f => ask (prepare f)) (native.comp prepare_poly) _ enc
  intro f width _ _
  exact (correct _ (prepare_width width) (prepare_core width).1 (prepare_core width).2).trans (prepare_sat width)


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

def runWithBlocks (d : Nat) (fs : Banks) : Option Bool :=
  (runBank fs).orElse (fun _ => ScopeWindow.runWithWindows d fs)

theorem run_with_blocks_exact {d : Nat} {fs : Banks} {b : Bool}
    (found : runWithBlocks d fs = some b) :
    Barrier.UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  cases h : runBank fs with
  | none => exact ScopeWindow.run_with_windows_exact (by simpa [runWithBlocks,h] using found)
  | some r => exact run_bank_exact (by simpa [runWithBlocks,h] using found : runBank fs = some b)

theorem run_with_blocks_retains {d : Nat} {fs : Banks} {b : Bool}
    (old : ScopeWindow.runWithWindows d fs = some b) : runWithBlocks d fs = some b := by
  cases h : runBank fs with
  | none => simpa [runWithBlocks,h] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((run_bank_exact h).2.trans (ScopeWindow.run_with_windows_exact old).2.symm)
    simp [runWithBlocks,h,same]

theorem run_with_blocks_poly (d : Nat) :
    ComputableInPolyTime (runWithBlocks d) Barrier.encBanks (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly run_bank_poly (ScopeWindow.run_with_windows_poly d)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SymbolicBlock
