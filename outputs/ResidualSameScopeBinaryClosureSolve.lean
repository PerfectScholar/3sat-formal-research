import ResidualSameScopeBinaryClosure
import ResidualSinglePivotSemanticHardness

namespace CanonicalResidual.SameScopeTrim.BinaryClosure

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def wordFits (t : Table) (w : List Bool) : Bool :=
  t.2.any fun v => t.1.all fun n => value t.1 v n == value t.1 w n

def covered (b : CNF Nat) (ts : Tables) : Bool :=
  ts.all fun t => words.all fun w => wordFits t w || !(probe b t w)

theorem wordFits_exact (t : Table) (w : List Bool) : wordFits t w = true ↔ Fits t (value t.1 w) := by
  simp only [wordFits,Fits,Agrees,List.any_eq_true,List.all_eq_true,beq_iff_eq]

private theorem fits_congr {t : Table} {a b : Nat → Bool} (same : ∀ v ∈ t.1,a v = b v) :
    Fits t a ↔ Fits t b := by
  constructor
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v seen => (h v seen).trans (same v seen)⟩
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v seen => (h v seen).trans (same v seen).symm⟩

theorem covered_exact {b : CNF Nat} {ts : Tables} (thin : Binary b) (small : Small ts) :
    covered b ts = true ↔ ∀ a : Nat → Bool,b.eval a = true → Holds ts a := by
  constructor
  · intro yes a model t used
    obtain ⟨w,listed,agree⟩ := words_complete t.1 (small t used) a
    have tried := (probe_exact thin t w).mpr ⟨a,model,agree⟩
    have reaches := List.all_eq_true.mp (List.all_eq_true.mp yes t used) w listed
    have compatible : wordFits t w = true := by simpa [tried] using reaches
    exact (fits_congr agree).mp ((wordFits_exact ..).mp compatible)
  · intro law
    apply List.all_eq_true.mpr
    intro t used
    apply List.all_eq_true.mpr
    intro w _
    cases possible : probe b t w
    · simp
    · obtain ⟨a,model,same⟩ := (probe_exact thin t w).mp possible
      have check := (wordFits_exact ..).mpr ((fits_congr same).mpr (law a model t used))
      simp [check]

theorem uncovered_witness {ts : Tables} (small : Small ts) (miss : covered (scaffold ts) ts = false) :
    ∃ a : Nat → Bool,(scaffold ts).eval a = true ∧ ¬ Holds ts a := by
  classical
  have h : ¬ (∀ a : Nat → Bool,(scaffold ts).eval a = true → Holds ts a) := fun all =>
    Bool.false_ne_true (miss.symm.trans ((covered_exact (scaffold_width ts) small).mpr all))
  push Not at h
  exact h

private def exclude (t : Table) (w : List Bool) (shared : Names) : Clause Nat :=
  shared.map fun n => (n,!(value t.1 w n))

private theorem exclude_false (t : Table) (w : List Bool) (shared : Names) (a : Nat → Bool) :
    (exclude t w shared).eval a = false ↔ ∀ n ∈ shared,a n = value t.1 w n := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no n used
    by_contra bad
    have opposite : a n = !(value t.1 w n) := by
      cases atA : a n <;> cases atW : value t.1 w n <;> simp_all
    exact no ((Clause.eval_eq_true_iff ..).mpr ⟨(n,!(value t.1 w n)),List.mem_map_of_mem used,opposite⟩)
  · intro agrees yes
    obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp used
    change a n = !(value t.1 w n) at on
    rw [agrees n hn] at on
    exact (show ∀ b : Bool, b ≠ !b by decide) _ on

theorem closed_words_agree_on_binary_overlap {ts : Tables} (fixed : step ts = ts) {t u : Table}
    (here : t ∈ ts) (there : u ∈ ts) {shared : Names} (thin : shared.length ≤ 2)
    (inFirst : shared ⊆ t.1) (inSecond : shared ⊆ u.1) {w : List Bool} (kept : w ∈ t.2) :
    ∃ v ∈ u.2,∀ n ∈ shared,value u.1 v n = value t.1 w n := by
  by_contra no
  let r := exclude t w shared
  have entailed (a : Nat → Bool) (good : Fits u a) : r.eval a = true := by
    apply Bool.eq_true_of_ne_false
    intro badly
    obtain ⟨v,used,same⟩ := good
    exact no ⟨v,used,fun n seen =>
      (same _ (inSecond seen)).trans ((exclude_false t w shared a).mp badly n seen)⟩
  have listed : r ∈ binary u := by
    apply local_binary_included (by simpa only [r,exclude,List.length_map] using thin) ?_ ?_ entailed
    · intro l used
      obtain ⟨n,seen,rfl⟩ := List.mem_map.mp used
      exact inSecond seen
    · apply Bool.eq_false_iff.mpr
      intro taut
      have bad := (exclude_false t w shared (value t.1 w)).mpr (fun _ _ => rfl)
      exact Bool.false_ne_true (bad.symm.trans (SignedPropagationSubstitution.tautology_true r _ taut))
  obtain ⟨a,scaffoldModel,same⟩ := closed_word_extends fixed here kept
  have satisfies := (CNF.eval_eq_true_iff ..).mp scaffoldModel r (List.mem_flatMap.mpr ⟨u,there,listed⟩)
  have falseRow := (exclude_false t w shared a).mpr (fun n used => (same n (inFirst used)).symm)
  exact Bool.false_ne_true (falseRow.symm.trans satisfies)

def solveClosed (ts : Tables) : Option Bool :=
  let b := scaffold ts
  if fastTwo b then
    if covered b ts then some true else none
  else some false

theorem solveClosed_exact {ts : Tables} {out : Bool} (small : Small ts) (hit : solveClosed ts = some out) :
    out = true ↔ ∃ a : Nat → Bool,Holds ts a := by
  simp only [solveClosed,fastTwo_same] at hit
  split at hit
  · rename_i satisfiable
    split at hit
    · rename_i all
      have witness := ((TwoSAT.solve_eq_true_iff _).mp satisfiable).2
      have equivalence := (covered_exact (scaffold_width ts) small).mp all
      rw [← Option.some.inj hit]
      exact ⟨fun _ => ⟨witness.choose,equivalence _ witness.choose_spec⟩,fun _ => rfl⟩
    · contradiction
  · rename_i impossible
    rw [← Option.some.inj hit]
    exact iff_of_false Bool.false_ne_true (fun ⟨a,model⟩ =>
      impossible ((TwoSAT.solve_eq_true_iff _).mpr ⟨scaffold_width ts,a,scaffold_sound model⟩))

def run (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solveClosed (close (tables f)) else none

theorem run_exact {f : CNF Nat} {out : Bool} (hit : run f = some out) :
    out = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i valid
    have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using valid
    exact (solveClosed_exact (close_small (tables_small width)) hit).trans
      (exists_congr fun a => (close_exact _ a).trans (tables_exact width a))
  · contradiction

def runRecovered (g : CNF Nat) : Option Bool := (SinglePivotSemantic.recover g).bind run

theorem runRecovered_exact {g : CNF Nat} {out : Bool} (hit : runRecovered g = some out) :
    out = true ↔ ∃ a : Nat → Bool,a 2 = false ∧ g.eval a = true := by
  cases found : SinglePivotSemantic.recover g with
  | none => simp [runRecovered,found] at hit
  | some f =>
    have answer : run f = some out := by simpa [runRecovered,found] using hit
    rw [run_exact answer]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,off,_,pred⟩ := (SinglePivotSemantic.recover_model_exact found a).mp model
      exact ⟨b,off,pred⟩
    · rintro ⟨a,off,model⟩
      exact ⟨_,(SinglePivotSemantic.recover_model_exact found _).mpr ⟨a,off,rfl,model⟩⟩

end CanonicalResidual.SameScopeTrim.BinaryClosure

