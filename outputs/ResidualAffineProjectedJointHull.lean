import ResidualBinaryFrameSharedProjectionNative
import ResidualAffineFrameHullExact
import ResidualAffineBinaryAbsorptionNative

/-! Use every affine consequence of the projected binary frame before testing it against the joint board. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State affineImplies_exact retain retain_exact retain_poly)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineFrameConsequences (hull hull_holds hull_entails_exact)
open PinSummary.ExteriorScope

abbrev Thin (f : CNF Nat) := ∀ r ∈ f, r.length ≤ 2

def board (s : State) : XORSAT.System := s.1 ++ hull (project s)

def residual (s : State) : CNF Nat := retain (board s,project s)

theorem projection_width (s : State) : Thin (project s) := fun _ used => (project_row used).1

theorem board_exact (s : State) (a : Nat → Bool) :
    (board s).Holds a ∧ (project s).eval a = true ↔ s.1.Holds a ∧ (project s).eval a = true := by
  simp only [board,AffineSystem.Holds,List.forall_mem_append]
  exact ⟨fun ⟨⟨old,_⟩,model⟩ => ⟨old,model⟩,
    fun ⟨old,model⟩ => ⟨⟨old,hull_holds (projection_width s) model⟩,model⟩⟩

theorem residual_exact (s : State) (a : Nat → Bool) :
    (board s).Holds a ∧ (residual s).eval a = true ↔ s.1.Holds a ∧ (project s).eval a = true :=
  (and_congr_right (retain_exact (board s, project s) a)).trans (board_exact s a)

private theorem respects_labels {g : XORSAT.System} {a b : Nat → Bool}
    (agrees : GuardedCoreProjection.Agree (XORSAT.labels g) b a) (model : g.Holds a) : g.Holds b := by
  intro r used
  have same : r.vars.map b = r.vars.map a := List.map_inj_left.mpr fun v hv =>
    agrees v (XORSAT.mem_labels.mpr ⟨r,used,hv⟩)
  simpa only [AffineEquation.Holds,same] using model r used

theorem residual_sat {s : State} (thin : Thin s.2) :
    Satisfiable (board s,residual s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,learned,rest⟩
    obtain ⟨old,projected⟩ := (residual_exact s a).mp ⟨learned,rest⟩
    obtain ⟨b,raw,agrees⟩ := (project_exact thin a).mp projected
    exact ⟨b,respects_labels agrees old,raw⟩
  · rintro ⟨a,old,raw⟩
    have projected := (project_exact thin a).mpr ⟨a,raw,fun _ _ => rfl⟩
    obtain ⟨learned,rest⟩ := (residual_exact s a).mpr ⟨old,projected⟩
    exact ⟨a,learned,rest⟩

theorem empty_iff (s : State) : residual s = [] ↔
    ∀ a, (board s).Holds a → (project s).eval a = true := by
  constructor
  · intro empty a learned
    exact (residual_exact s a).mp ⟨learned,by simp [empty]⟩ |>.2
  · intro exactness
    apply List.filter_eq_nil_iff.mpr
    intro r used
    have found := (affineImplies_exact (board s) r).mpr fun a learned =>
      (CNF.eval_eq_true_iff ..).mp (exactness a learned) r used
    simp [found]

theorem maximal {s : State} {g : XORSAT.System}
    (scope : ∀ r ∈ g, r.vars ⊆ (project s).vars)
    (sound : ∀ a, (project s).eval a = true → g.Holds a)
    {r : Clause Nat} (entailed : ∀ a, (s.1 ++ g).Holds a → r.eval a = true) :
    ∀ a, (board s).Holds a → r.eval a = true := by
  intro a both
  have old : s.1.Holds a := fun e he => both e (List.mem_append_left _ he)
  have learned : (hull (project s)).Holds a := fun e he => both e (List.mem_append_right _ he)
  refine entailed a fun e used => (List.mem_append.mp used).elim (old e) (fun he => ?_)
  exact (hull_entails_exact (projection_width s) e (scope e he)).mpr
    (fun b model => sound b model e he) a learned

theorem empty_of_affine_enrichment {s : State} {g : XORSAT.System}
    (scope : ∀ r ∈ g, r.vars ⊆ (project s).vars)
    (sound : ∀ a, (project s).eval a = true → g.Holds a)
    (enough : ∀ a, (s.1 ++ g).Holds a → (project s).eval a = true) :
    residual s = [] := by
  apply (empty_iff s).mpr
  intro a learned
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact maximal scope sound (fun b both => (CNF.eval_eq_true_iff ..).mp (enough b both) r hr) a learned

def decidePrepared (s : State) : Option Bool :=
  if XORSAT.solve s.1 then
    if s.2.isEmpty then some true else none
  else some false

def projectUsing (o : GuardImplicationTable.Oracle) (names : List Nat) : CNF Nat :=
  (BinaryCoreSummary.catalog names).filter (clauseCheck o)

private theorem projected_names (s : State) : (project s).vars ⊆ XORSAT.labels s.1 := by
  intro v hv
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
  exact ((mem_interface s v).mp ((project_row hr).2 (v,b) used)).2

private theorem in_catalog {p : CNF Nat} {e : AffineEquation Nat}
    (h : e ∈ AffineFrameConsequences.catalog p) : e.vars.length ≤ 2 ∧ e.vars ⊆ p.vars := by
  rcases e with ⟨vs,b⟩
  rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨u,rest⟩⟩⟩ <;> cases b <;>
    simp [AffineFrameConsequences.catalog,PhaseJoin.AffineWidthTwo.supports,
      PhaseJoin.AffineWidthTwo.alternatives,List.mem_flatMap,CNF.mem_distinctVars] at h ⊢ <;> exact h

theorem collect_from_original {s : State} (thin : Thin s.2) :
    AffineFrameConsequences.collect (GuardImplicationTable.build s.2,AffineFrameConsequences.catalog (project s)) =
      hull (project s) := by
  change List.filter _ _ = List.filter _ _
  apply List.filter_congr
  intro e he
  have ⟨short,seen⟩ := in_catalog he
  rw [Bool.eq_iff_iff,AffineFrameConsequences.entailsEquation_exact thin short,
    AffineFrameConsequences.entailsEquation_exact (projection_width s) short]
  constructor
  · intro fact a model
    obtain ⟨b,raw,agree⟩ := (project_exact thin a).mp model
    have same : e.vars.map a = e.vars.map b := List.map_inj_left.mpr fun v hv =>
      (agree v (projected_names s (seen hv))).symm
    simpa only [AffineEquation.Holds,same] using fact b raw
  · intro fact a raw
    exact fact a ((project_exact thin a).mpr ⟨a,raw,fun _ _ => rfl⟩)

def prepare (s : State) : State :=
  let o := GuardImplicationTable.build s.2
  let p := projectUsing o (interface s)
  let e := s.1 ++ AffineFrameConsequences.collect (o,AffineFrameConsequences.catalog p)
  (e,retain (e,p))

def attempt (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then decidePrepared (prepare s) else none

theorem prepare_eq {s : State} (thin : Thin s.2) : prepare s = (board s,residual s) := by
  dsimp only [prepare]
  rw [show projectUsing (GuardImplicationTable.build s.2) (interface s) = project s from rfl,
    collect_from_original thin]
  rfl

theorem decide_prepared_exact {s : State} {b : Bool} (hit : decidePrepared s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases sat : XORSAT.solve s.1 = true
  · have empty : s.2 = [] := by
      cases h : s.2 <;> simp_all [decidePrepared]
    have yes : b = true := by simpa [decidePrepared,sat,empty] using hit.symm
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp sat
    exact iff_of_true yes ⟨a,model,by simp [empty]⟩
  · have no : b = false := by simpa [decidePrepared,sat] using hit.symm
    rw [no]
    exact iff_of_false (by decide) fun ⟨a,affine,_⟩ => sat ((XORSAT.solve_eq_true_iff _).mpr ⟨a,affine⟩)

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  unfold attempt at hit
  split at hit
  · rename_i yes
    have thin : Thin s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp yes r used)
    rw [prepare_eq thin] at hit
    exact (decide_prepared_exact hit).trans (residual_sat thin)
  · contradiction

theorem attempt_of_empty {s : State} (thin : Thin s.2) (closed : residual s = []) :
    attempt s = some (XORSAT.solve (board s)) := by
  have width : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun _ hr => decide_eq_true (thin _ hr)
  cases b : XORSAT.solve (board s) <;> simp [attempt,width,prepare_eq thin,closed,decidePrepared,b]

theorem attempt_defined_iff {s : State} (thin : Thin s.2) : (attempt s).isSome = true ↔
    ∀ a, (board s).Holds a → ∃ b, s.2.eval b = true ∧ GuardedCoreProjection.Agree (XORSAT.labels s.1) b a := by
  rw [show (∀ a, (board s).Holds a →
      ∃ b, s.2.eval b = true ∧ GuardedCoreProjection.Agree (XORSAT.labels s.1) b a) ↔ residual s = [] from
    (forall_congr' (fun a => imp_congr_right fun _ => (project_exact thin a).symm)).trans (empty_iff s).symm]
  constructor
  · intro answered
    by_cases live : XORSAT.solve (board s) = true
    · have width : s.2.all AffineBinaryAbsorption.binary = true :=
        List.all_eq_true.mpr fun _ hr => decide_eq_true (thin _ hr)
      cases h : residual s <;> simp_all [attempt,prepare_eq thin,decidePrepared]
    · apply (empty_iff s).mpr
      intro a model
      exact (live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,model⟩)).elim
  · intro closed
    simp [attempt_of_empty thin closed]

private abbrev E := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair E C
private abbrev B := encBool
private abbrev D := encOption B
private abbrev V := encList encNat
private abbrev O := GuardImplicationTable.encOracle
private abbrev R := BatchBinary.encRow
private abbrev Q := PhaseJoin.AffineRows.encEqn

private theorem project_using_poly :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × List Nat => projectUsing p.1 p.2)
      (encPair O V) C := by
  let p := fst (encPair O V) R
  let row := snd (encPair O V) R
  exact filterWithInput (test := fun (x : GuardImplicationTable.Oracle × List Nat) r => clauseCheck x.1 r)
    (GuardPrivate.catalog_poly.comp (snd O V)) (clauseCheck_poly.comp (p.fst'.prod row))

private theorem collect_poly : ComputableInPolyTime AffineFrameConsequences.collect (encPair O E) E := by
  let row := snd (encPair O E) Q
  let clauses := PhaseJoin.Cofactor.AffineHorn.asCNF_poly.comp (cons' row (const []))
  let ask := clauseCheck_poly.comp ((fst (encPair (encPair O E) Q) R).fst'.fst'.prod
    (snd (encPair (encPair O E) Q) R))
  let entails := allWithInput (test := fun (x : (GuardImplicationTable.Oracle × XORSAT.System) × AffineEquation Nat) r =>
    clauseCheck x.1.1 r) clauses ask
  have same (o : GuardImplicationTable.Oracle) (r : Clause Nat) :
      clauseCheck o r = AffineFrameConsequences.entailsRow o r := by
    rcases r with _ | ⟨⟨v,b⟩,_ | ⟨⟨w,c⟩,rt⟩⟩ <;> rfl
  have test : ComputableInPolyTime
      (fun x : (GuardImplicationTable.Oracle × XORSAT.System) × AffineEquation Nat =>
        AffineFrameConsequences.entailsEquation x.1.1 x.2) (encPair (encPair O E) Q) B :=
    entails.of_enc_eq (fun x => by simp only [same,AffineFrameConsequences.entailsEquation,Function.comp_apply])
  exact filterWithInput
    (test := fun (x : GuardImplicationTable.Oracle × XORSAT.System) e => AffineFrameConsequences.entailsEquation x.1 e)
    (snd O E) test

private theorem catalog_poly : ComputableInPolyTime AffineFrameConsequences.catalog C E := by
  let names := (CNF.computableInPolyTime_distinctVars encNat : ComputableInPolyTime CNF.distinctVars C V)
  exact flatMapWithInput (f := fun (_ : CNF Nat) vs => PhaseJoin.AffineWidthTwo.alternatives vs)
    (PhaseJoin.AffineWidthTwo.supports_poly.comp names) (PhaseJoin.AffineWidthTwo.alternatives_poly.comp (snd C V))

theorem prepare_poly : ComputableInPolyTime prepare M M := by
  let input := (fst E C).prod ((GuardImplicationTable.build_poly.comp (snd E C)).prod interface_poly)
  let X := encPair E (encPair O V)
  let projection := project_using_poly.comp (snd E (encPair O V))
  let staged := (id' (encIn := X)).prod projection
  let saved := fst X C
  let projected := snd X C
  let hull := collect_poly.comp (saved.snd'.fst'.prod (catalog_poly.comp projected))
  let joined := (listAppend' saved.fst' hull).prod projected
  exact ((fst E C).prod retain_poly).comp (joined.comp (staged.comp input))

theorem decide_prepared_poly : ComputableInPolyTime decidePrepared M D := by
  let sat := XORSAT.computableInPolyTime_solve.comp (fst E C)
  let empty := (listIsEmpty' BatchBinary.encRow).comp (snd E C)
  exact sat.ite (empty.ite (const (some true)) (const none)) (const (some false))

theorem attempt_poly : ComputableInPolyTime attempt M D := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd E C)
  exact (width.ite (decide_prepared_poly.comp prepare_poly) (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull
