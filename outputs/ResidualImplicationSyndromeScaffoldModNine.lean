import ModNineDense
import ResidualImplicationSyndromeScaffoldTriangleRefold

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine

open Cslib.Logic.PL
open Barrier (Triple)
open ModNineDense (E)

set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

def bit (b : Bool) : E := if b then 1 else 0
def sum9 (t : Triple) (a : Nat → E) : E := a t.1 + a t.2.1 + a t.2.2
def Models9 (ts : List Triple) (a : Nat → E) : Prop := ∀ t ∈ ts,sum9 t a = 1

def oneAt (v w : Nat) : E := if v = w then 1 else 0

def coeff (t : Triple) (v : Nat) : E := oneAt t.1 v + oneAt t.2.1 v + oneAt t.2.2 v

def compile9 (ts : List Triple) : ModNineDense.Input :=
  let cs := columns ts
  ⟨cs.length,ts.map fun t => ⟨cs.map (coeff t),[],1⟩⟩

theorem compileWidth (ts : List Triple) :
    ModNineDense.Width (compile9 ts).width (ModNineDense.start (compile9 ts)) := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨List.length_map _,rfl⟩

private theorem dot_map (cs : List Nat) (co a : Nat → E) :
    ModNineDense.dot (cs.map co) (cs.map a) = (cs.map fun v => co v * a v).sum := by
  induction cs with
  | nil => rfl
  | cons v tail ih => simp only [List.map_cons,ModNineDense.dot,List.sum_cons,ih]

private theorem one_sum (cs : List Nat) (distinct : cs.Nodup) {v : Nat} (used : v ∈ cs)
    (a : Nat → E) : (cs.map fun w => oneAt v w * a w).sum = a v := by
  have eval (w : Nat) : oneAt v w * a w = if w = v then a w else 0 := by
    by_cases eq : v = w
    · simp [oneAt,eq]
    · simp [oneAt,eq,Ne.symm eq]
  simp_rw [eval]
  rw [← List.sum_toFinset _ distinct]
  simp [used]

theorem dot_row (ts : List Triple) {t : Triple} (ht : t ∈ ts) (a : Nat → E) :
    ModNineDense.dot ((columns ts).map (coeff t)) ((columns ts).map a) = sum9 t a := by
  rw [dot_map]
  have included (v : Nat) (used : v ∈ Barrier.names t) : v ∈ columns ts :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t,ht,used⟩)
  have once : (columns ts).Nodup := List.nodup_dedup _
  simp only [coeff,add_mul,List.sum_map_add,sum9]
  rw [one_sum _ once (included t.1 (by simp [Barrier.names])),
    one_sum _ once (included t.2.1 (by simp [Barrier.names])),
    one_sum _ once (included t.2.2 (by simp [Barrier.names]))]

theorem compileModels (ts : List Triple) (a : Nat → E) :
    ModNineDense.Models (ModNineDense.start (compile9 ts)) ((columns ts).map a) [] ↔ Models9 ts a := by
  unfold ModNineDense.Models Models9
  change (∀ r ∈ ts.map (fun t => (⟨(columns ts).map (coeff t),[],1⟩ : ModNineDense.Row)),_) ↔ _
  simp only [List.forall_mem_map]
  apply forall_congr' fun t => imp_congr_right fun ht => ?_
  simp [ModNineDense.value,ModNineDense.dot,dot_row ts ht]

private theorem lift_values {cs : List Nat} (distinct : cs.Nodup) {vs : List E}
    (fit : vs.length = cs.length) : ∃ a : Nat → E,cs.map a = vs := by
  induction cs generalizing vs with
  | nil => exact ⟨fun _ => 0,(List.eq_nil_of_length_eq_zero fit).symm⟩
  | cons v cs ih =>
    cases vs with
    | nil => simp at fit
    | cons x xs =>
      obtain ⟨fresh,tailDistinct⟩ := List.nodup_cons.mp distinct
      obtain ⟨a,ha⟩ := ih tailDistinct (by simpa using fit)
      refine ⟨Function.update a v x,?_⟩
      simp only [List.map_cons,Function.update_self]
      congr 1
      rw [← ha]
      apply List.map_congr_left
      intro w hw
      have different : w ≠ v := by rintro rfl; exact fresh hw
      exact Function.update_of_ne different _ _

def compatible9 (ts : List Triple) : Bool := ModNineDense.decide (compile9 ts)

theorem compatible9_exact (ts : List Triple) :
    compatible9 ts = true ↔ ∃ a,Models9 ts a := by
  rw [compatible9,ModNineDense.decide_exact _ (compileWidth ts)]
  constructor
  · rintro ⟨vs,back,fit,empty,model⟩
    obtain ⟨a,read⟩ := lift_values (List.nodup_dedup _) fit
    subst vs
    have noBack : back = [] := List.eq_nil_of_length_eq_zero empty
    exact ⟨a,(compileModels ts a).mp (noBack ▸ model)⟩
  · rintro ⟨a,model⟩
    exact ⟨(columns ts).map a,[],List.length_map _,rfl,(compileModels ts a).mpr model⟩

private theorem sum_lower : ∀ x y z : E, x+y+z = 1 →
    ModNineDense.residue x + ModNineDense.residue y + ModNineDense.residue z = 1 := by
  decide +kernel

theorem compatible9_implies_mod3 {ts : List Triple} (yes : compatible9 ts = true) :
    compatible ts = true := by
  obtain ⟨a,model⟩ := (compatible9_exact ts).mp yes
  exact (compatible_exact ts).mpr
    ⟨ModNineDense.residue ∘ a,fun t used => sum_lower _ _ _ (model t used)⟩

private theorem local_boolean : ∀ x y z : Bool,
    fromBool x + fromBool y + fromBool z = 1 → bit x + bit y + bit z = 1 := by decide +kernel

theorem recover9_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    Models9 (recover f) (bit ∘ a) :=
  fun t ht => local_boolean _ _ _ (recover_sound model t ht)

def reject (f : CNF Nat) : Bool := !compatible9 (recover f)

theorem reject_sound {f : CNF Nat} (hit : reject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have yes := (compatible9_exact _).mpr ⟨_,recover9_sound model⟩
  simp [reject,yes] at hit

def fallback (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if reject f then some false else Differences.ZeroSums.decideCNF k cap f

def finish (k cap : Nat) (f g : CNF Nat) : Option Bool :=
  if reject g then some false else TriangleCell.Refold.finish k cap f g

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (TriangleCell.Refold.rawFold f).elim (fallback k cap f) (finish k cap f)

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decideCNF k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases fold : TriangleCell.Refold.rawFold f with
  | none =>
    cases refused : reject f
    · exact Differences.ZeroSums.decideCNF_exact (by simpa [decideCNF,fold,fallback,refused] using hit)
    · have eq : false = b := by simpa [decideCNF,fold,fallback,refused] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (reject_sound refused)
  | some g =>
    cases refused : reject g
    · exact TriangleCell.Refold.decideCNF_exact (by simpa [decideCNF,fold,finish,refused,TriangleCell.Refold.decideCNF] using hit)
    · have eq : false = b := by simpa [decideCNF,fold,finish,refused] using hit
      subst b
      exact iff_of_false Bool.false_ne_true ((reject_sound refused) ∘ (TriangleCell.Refold.rawFold_exact fold).mpr)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : TriangleCell.Refold.decideCNF k cap f = some b) : decideCNF k cap f = some b := by
  have no (h : ¬ f.Satisfiable) : false = b := by
    cases b
    · rfl
    · exact (h ((TriangleCell.Refold.decideCNF_exact old).mp rfl)).elim
  cases fold : TriangleCell.Refold.rawFold f with
  | none =>
    cases refused : reject f
    · simpa [decideCNF,fold,fallback,refused,TriangleCell.Refold.decideCNF] using old
    · simp [decideCNF,fold,fallback,refused,no (reject_sound refused)]
  | some g =>
    cases refused : reject g
    · simpa [decideCNF,fold,finish,refused,TriangleCell.Refold.decideCNF] using old
    · simp [decideCNF,fold,finish,refused,no ((reject_sound refused) ∘ (TriangleCell.Refold.rawFold_exact fold).mpr)]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine
