import ResidualPhaseHullSplit

namespace CanonicalResidual.ProjectionWidth.HullSplit

open Cslib.Logic.PL
open Unate (Phases model)
open GuardCover.Symbolic (pivotSides pivot_faces_exact faces_exact)

def query (f : CNF Nat) (r : Clause Nat) : Option Bool :=
  solve (HornHull.absorb (HornHull.reduced f r))

theorem query_exact {f : CNF Nat} {r : Clause Nat} {b : Bool} (pins : Unate.consistent r = true)
    (hit : query f r = some b) :
    b = true ↔ ∃ a : Nat → Bool, f.eval a = true ∧ r.eval a = false := by
  have absorption : (HornHull.absorb (HornHull.reduced f r)).Satisfiable ↔
      (HornHull.reduced f r).Satisfiable :=
    exists_congr fun a => by rw [HornHull.absorb_exact]
  exact (solve_exact hit).trans (absorption.trans ((CNF.satisfiable_unitPropagate_iff _).trans
    (HornHull.restrict_sat f pins)))

def results (p : Phases) (h : CNF Nat) : List (Option Bool) :=
  (HornHull.pins p).map (query h)

def recognize (p : Phases) : Option Bool :=
  if Mixed.binary p then HornHull.verdict (results p (HornHull.hull p)) else none

theorem recognize_exact {p : Phases} {b : Bool} (hit : recognize p = some b) :
    b = true ↔ Unate.WidthThree p := by
  classical
  unfold recognize at hit
  split at hit
  · rename_i pass
    have shape := (Mixed.binary_spec p).mp pass
    have checked (r : Clause Nat) (hr : r ∈ HornHull.pins p) {v : Bool}
        (run : query (HornHull.hull p) r = some v) :
        v = true ↔ ∃ a : Nat → Bool, (HornHull.hull p).eval a = true ∧ r.eval a = false := by
      have pins : HornHull.worthy r = true := (List.mem_filter.mp hr).2
      exact query_exact (Bool.and_eq_true_iff.mp pins).2 run
    unfold HornHull.verdict at hit
    split at hit
    · rename_i witness
      obtain rfl := Option.some.inj hit
      obtain ⟨r,hr,run⟩ := List.mem_map.mp (List.contains_iff_mem.mp witness)
      have bad := (HornHull.hole_iff shape).mpr ⟨r,hr,(checked r hr run).mp rfl⟩
      exact ⟨fun impossible => (Bool.false_ne_true impossible).elim,fun good => (bad good).elim⟩
    · split at hit
      · rename_i safe
        obtain rfl := Option.some.inj hit
        refine ⟨fun _ => ?_,fun _ => rfl⟩
        by_contra missing
        obtain ⟨r,hr,obs⟩ := (HornHull.hole_iff shape).mp missing
        have run := beq_iff_eq.mp (List.all_eq_true.mp safe _ (List.mem_map_of_mem hr))
        exact Bool.false_ne_true ((checked r hr run).mpr obs)
      · contradiction
  · contradiction

theorem recognize_total {p : Phases} (shape : Implicate.Binary p)
    (ready : ∀ r ∈ HornHull.pins p,
      ∀ q ∈ pieces (HornHull.absorb (HornHull.reduced (HornHull.hull p) r)), (classify q).isSome = true) :
    (recognize p).isSome = true := by
  rw [recognize,ite_eq_left ((Mixed.binary_spec p).mpr shape)]
  unfold HornHull.verdict
  split
  · rfl
  · rename_i no
    have every : (results p (HornHull.hull p)).all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro item hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      have solved : (query (HornHull.hull p) r).isSome = true := solve_total (ready r hr)
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp solved
      cases b
      · simp [hb]
      · exact (no (List.contains_iff_mem.mpr (hb ▸ hi))).elim
    rw [ite_eq_left every]
    rfl

def synthesize (p : Phases) : Option (CNF Nat) :=
  if recognize p == some true then some (HornHull.hull p) else none

theorem synthesize_exact {p : Phases} {g : CNF Nat} (found : synthesize p = some g) :
    (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a, g.eval a = true ↔ model p a := by
  unfold synthesize at found
  split at found
  · rename_i hit
    cases Option.some.inj found
    have got := beq_iff_eq.mp hit
    have wide : Implicate.Binary p := (Mixed.binary_spec p).mp (by
      unfold recognize at got
      split at got
      · assumption
      · contradiction)
    have represent := (recognize_exact got).mp rfl
    refine ⟨HornHull.hull_width wide,fun a => (HornHull.hull_covers wide a).trans ?_⟩
    exact ⟨(representable_iff ..).mp represent a,fun good _ _ _ => ⟨a,good,fun _ _ => rfl⟩⟩
  · contradiction

def tryPivot (p : BoundedPivot.Input) : Option (CNF Nat) :=
  (synthesize (pivotSides p)).elim none (fun h => PrimeBasis.cap p ((HornHull.absorb h).dedup))

theorem tryPivot_spec {p : BoundedPivot.Input} {out : CNF Nat} (hit : tryPivot p = some out) :
    (∀ a : Nat → Bool, out.eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true) ∧
    (BinarySubstitution.encCNF out).length ≤ (BinarySubstitution.encCNF p.1).length ∧
    ((∀ c ∈ p.1, c.length ≤ 3) → ∀ c ∈ out, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 ≠ p.2) := by
  cases src : synthesize (pivotSides p) with
  | none => simp [tryPivot,src] at hit
  | some h =>
    have paid : PrimeBasis.cap p ((HornHull.absorb h).dedup) = some out := by simpa [tryPivot,src] using hit
    obtain ⟨rfl,cost⟩ := PrimeBasis.cap_spec.mp paid
    obtain ⟨small,exactRep⟩ := synthesize_exact src
    have actual : h = HornHull.hull (pivotSides p) := by
      unfold synthesize at src
      split at src
      · exact (Option.some.inj src).symm
      · contradiction
    refine ⟨fun a => ?_,cost,?_⟩
    · rw [← BoundedPivot.output_exact p a,pivot_faces_exact p [] a,faces_exact,
        CNF.eval_append,Bool.and_eq_true,AutarkyProfile.dedup_eval,HornHull.absorb_exact,exactRep]
    · intro source c hc
      rcases List.mem_append.mp hc with old | localRow
      · exact ⟨source c (List.mem_filter.mp old).1,fun l hl eq =>
          BoundedPivot.outside_notMem p (eq ▸ CNF.mem_vars.mpr ⟨c,old,l.2,hl⟩)⟩
      · have row : c ∈ h := (List.mem_filter.mp (List.mem_dedup.mp localRow)).1
        refine ⟨small c row,?_⟩
        intro l hl eq
        rw [actual] at row
        obtain ⟨u,hu,tail⟩ := List.mem_flatMap.mp (List.mem_filter.mp row).1
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
        have binary := GuardCover.Symbolic.pivotSides_binary p source
        have name : l.1 ∈ Unate.names (pivotSides p) := Implicate.mem_alphabet.mp
          ((List.mem_append.mp (List.mem_dedup.mp hl)).elim
            ((Implicate.pair_width binary false u hu).2.2 ·)
            ((Implicate.pair_width binary true v (List.mem_filter.mp hv).1).2.2 ·))
        rw [eq] at name
        rcases List.mem_append.mp name with left | right
        · exact CNF.notMem_vars_restrict _ _ _ (CNF.mem_distinctVars.mp left)
        · exact CNF.notMem_vars_restrict _ _ _ (CNF.mem_distinctVars.mp right)

end CanonicalResidual.ProjectionWidth.HullSplit
