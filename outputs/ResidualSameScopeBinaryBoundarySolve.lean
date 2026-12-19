import ResidualSameScopeBinaryBoundary

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2200000

private def forbid (ns : Names) (a : Nat → Bool) : Clause Nat :=
  ns.map fun v => (v,!(a v))

private theorem forbid_false (ns : Names) (a b : Nat → Bool) :
    (forbid ns a).eval b = false ↔ ∀ v ∈ ns,b v = a v := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no v hv
    by_contra different
    have opposite : b v = !(a v) := by cases ha : a v <;> cases hb : b v <;> simp_all
    exact no ((Clause.eval_eq_true_iff ..).mpr ⟨(v,!(a v)),List.mem_map_of_mem hv,opposite⟩)
  · intro same hits
    obtain ⟨lit,used,on⟩ := (Clause.eval_eq_true_iff ..).mp hits
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    change b v = !(a v) at on
    rw [same v hv] at on
    exact (show ∀ x : Bool,x ≠ !x by decide) _ on

theorem binary_fits_of_width_two {t : Table} (small : t.1.length ≤ 2) (a : Nat → Bool) :
    (binary t).eval a = true ↔ Fits t a := by
  refine ⟨?_,binary_sound⟩
  intro model
  by_contra missing
  let cut := forbid t.1 a
  have excludes : ∀ b : Nat → Bool,Fits t b → cut.eval b = true := by
    intro b good
    apply Bool.eq_true_of_ne_false
    intro false
    obtain ⟨w,used,agrees⟩ := good
    exact missing ⟨w,used,fun v hv => (agrees v hv).trans ((forbid_false t.1 a b).mp false v hv)⟩
  have rejected : cut.eval a = false := (forbid_false t.1 a a).mpr (by intros; rfl)
  have listed : cut ∈ binary t := by
    apply local_binary_included (by simpa [cut,forbid] using small) ?_ ?_ excludes
    · intro l used
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact hv
    · apply Bool.eq_false_iff.mpr
      intro taut
      exact Bool.false_ne_true (rejected.symm.trans (SignedPropagationSubstitution.tautology_true cut a taut))
  exact Bool.false_ne_true (rejected.symm.trans ((CNF.eval_eq_true_iff ..).mp model cut listed))

theorem solveClosed_total_of_width_two {ts : Tables} (small : ∀ t ∈ ts,t.1.length ≤ 2) :
    (solveClosed ts).isSome = true := by
  have fits : ∀ a : Nat → Bool,(scaffold ts).eval a = true → Holds ts a := by
    intro a model t used
    apply (binary_fits_of_width_two (small t used) a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_flatMap.mpr ⟨t,used,hr⟩)
  have check := (covered_exact (scaffold_width ts) (fun t ht => Nat.le_trans (small t ht) (by decide))).mpr fits
  cases h : fastTwo (scaffold ts) <;> simp [solveClosed,h,check]

def solvePrepared (ts : Tables) : Option Bool :=
  (solveClosed (reduce ts)).orElse (fun _ => Leaf.solvePrepared (close ts))

theorem solvePrepared_exact {ts : Tables} {out : Bool} (small : Small ts)
    (hit : solvePrepared ts = some out) :
    out = true ↔ ∃ a : Nat → Bool,Holds ts a := by
  unfold solvePrepared at hit
  cases projected : solveClosed (reduce ts) with
  | none =>
    have old : Leaf.solvePrepared (close ts) = some out := by simpa [projected] using hit
    exact (Leaf.solvePrepared_exact (close_fixed ts) (close_small small) old).trans
      (exists_congr fun a => close_exact ts a)
  | some b =>
    have same : some b = some out := by simpa [projected] using hit
    rw [← Option.some.inj same]
    exact (solveClosed_exact (reduce_small small) projected).trans (reduce_sat ts)

theorem solvePrepared_total_of_binary_core {ts : Tables}
    (small : ∀ t ∈ reduce ts,t.1.length ≤ 2) : (solvePrepared ts).isSome = true := by
  have hit := solveClosed_total_of_width_two small
  cases h : solveClosed (reduce ts) <;> simp [h,solvePrepared] at hit ⊢

def run (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solvePrepared (tables f) else none

theorem run_exact {f : CNF Nat} {out : Bool} (hit : run f = some out) :
    out = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i valid
    have width : ∀ r ∈ f,r.length ≤ 3 := by simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using valid
    exact (solvePrepared_exact (tables_small width) hit).trans (exists_congr fun a => tables_exact width a)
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

end CanonicalResidual.SameScopeTrim.BinaryClosure.Boundary

