import ResidualQuarticUnitSimulationEntry
import CslibFrontier.Logics.Propositional.Resolution.Proof

/-! Resolution width of unit propagation and binary refutation under a supplied list of pins. -/
namespace CanonicalResidual.UnitCutWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.LiteralSelector.NAEMotif (neg)
open CanonicalResidual.FourLiteralReturn.BinaryReturn (Lit)

set_option maxHeartbeats 400000

/-- A resolution derivation with the width bound checked at each node. -/
inductive Bounded {V : Type*} [DecidableEq V] (w : Nat) (f : CNF V) : Clause V → Prop
  | input {c} : c ∈ f → c.width ≤ w → Bounded w f c
  | resolve {c d} (v : V) :
      Bounded w f c → Bounded w f d → (v,true) ∈ c → (v,false) ∈ d →
      (c.resolvent d v).width ≤ w → Bounded w f (c.resolvent d v)

/-- Resolution may derive a stronger clause than the one kept by the learner. -/
def Covered (w : Nat) (f : CNF Nat) (r : Clause Nat) : Prop :=
  ∃ c, Bounded w f c ∧ c ⊆ r

private theorem width_le_length (c : Clause Nat) : c.width ≤ c.length := List.toFinset_card_le c

theorem Bounded.isProof {V : Type*} [DecidableEq V] {w : Nat} {f : CNF V} {r : Clause V} (proof : Bounded w f r) :
    ∃ ls, f.IsProof ls ∧ r ∈ ls ∧ ∀ c ∈ ls,c.width ≤ w := by
  induction proof with
  | input used width =>
    exact ⟨[_],CNF.IsProof.nil.mem used,List.mem_singleton_self _,fun _ hc => List.mem_singleton.mp hc ▸ width⟩
  | resolve v _ _ pos neg width ih₁ ih₂ =>
    obtain ⟨ls,proof₁,c,small₁⟩ := ih₁
    obtain ⟨rs,proof₂,d,small₂⟩ := ih₂
    refine ⟨_,(proof₁.append proof₂).resolvent v (List.mem_append_left _ c)
      (List.mem_append_right _ d) pos neg,List.mem_cons_self,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | earlier
    · exact width
    · exact (List.mem_append.mp earlier).elim (small₁ r) (small₂ r)

theorem covered_mono {w : Nat} {f : CNF Nat} {r s : Clause Nat} (covered : Covered w f r) (sub : r ⊆ s) :
    Covered w f s := by
  obtain ⟨c,proof,inside⟩ := covered
  exact ⟨c,proof,fun _ h => sub (inside h)⟩

theorem covered_resolve {w : Nat} {f : CNF Nat} {c d r : Clause Nat} {v : Nat}
    (left : Covered w f c) (right : Covered w f d) (width : r.width ≤ w)
    (fits : c.resolvent d v ⊆ r) : Covered w f r := by
  obtain ⟨p,hp,subp⟩ := left
  obtain ⟨q,hq,subq⟩ := right
  by_cases pos : (v,true) ∈ p
  · by_cases negated : (v,false) ∈ q
    · have sub : p.resolvent q v ⊆ r :=
        fun _ hl => fits (Clause.resolvent_subset_resolvent (fun _ h => subp h) (fun _ h => subq h) _ hl)
      exact ⟨_,.resolve v hp hq pos negated ((Clause.width_le_width (fun _ h => sub h)).trans width),sub⟩
    · exact ⟨q,hq,fun _ h => fits (Clause.subset_resolvent_right (fun _ used => subq used) negated _ h)⟩
  · exact ⟨p,hp,fun _ h => fits (Clause.subset_resolvent_left (fun _ used => subp used) pos _ h)⟩

private theorem guarded_join (guard left right : Clause Nat) (v : Nat) :
    (guard ++ left).resolvent (guard ++ right) v ⊆ guard ++ left.resolvent right v := by
  intro l hl
  rcases Clause.mem_resolvent.mp hl with ⟨hl,off⟩ | ⟨hl,off⟩
  · exact (List.mem_append.mp hl).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (Clause.mem_resolvent.mpr (.inl ⟨h,off⟩))
  · exact (List.mem_append.mp hl).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (Clause.mem_resolvent.mpr (.inr ⟨h,off⟩))

private theorem guarded_width {w tail : Nat} {guard c : Clause Nat}
    (cap : guard.length + tail ≤ w) (short : c.length ≤ tail) : (guard ++ c).width ≤ w :=
  (width_le_length _).trans (by rw [List.length_append]; omega)

private theorem shorter {c : Clause Nat} {l : Lit} (used : l ∈ c) :
    (c.filter (· ≠ l)).length < c.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨l,used,by simp⟩

private theorem width_after_restrict {g : CNF Nat} {b : Nat} (small : ∀ r ∈ g,r.length ≤ b) (u : Lit) :
    ∀ r ∈ g.restrict u.1 u.2,r.length ≤ b := by
  intro r hr
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (small s hs)

private theorem guarded_unit {f g : CNF Nat} {w b : Nat} {guard : Clause Nat}
    (cap : guard.length + (b - 1) ≤ w) (small : ∀ r ∈ g,r.length ≤ b) (explained : ∀ r ∈ g,Covered w f (guard ++ r))
    (u : Lit) (unit : [u] ∈ g) : ∀ r ∈ g.restrict u.1 u.2,Covered w f (guard ++ r) := by
  intro r hr
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  by_cases occurs : (u.1,!u.2) ∈ s
  · have strictly : (s.filter (· ≠ (u.1,!u.2))).length < b :=
      (shorter occurs).trans_le (small s hs)
    have short : (s.filter (· ≠ (u.1,!u.2))).length ≤ b - 1 := by omega
    obtain ⟨v,b⟩ := u
    cases b
    · apply covered_resolve (v := v) (explained s hs) (explained [(v,false)] unit) (guarded_width cap short)
      simp [Clause.resolvent]
    · apply covered_resolve (v := v) (explained [(v,true)] unit) (explained s hs) (guarded_width cap short)
      simp [Clause.resolvent]
  · have same : s.filter (· ≠ (u.1,!u.2)) = s :=
      List.filter_eq_self.mpr (fun _ hl => decide_eq_true fun eq => occurs (eq ▸ hl))
    rw [same]
    exact explained s hs

private theorem guarded_propagate_aux {f : CNF Nat} {w b : Nat} {guard : Clause Nat}
    (cap : guard.length + (b - 1) ≤ w) (fuel : Nat) (g : CNF Nat) (small : ∀ r ∈ g,r.length ≤ b)
    (explained : ∀ r ∈ g,Covered w f (guard ++ r)) :
    ∀ r ∈ (CNF.unitPropagateWithTrailAux fuel g).2,Covered w f (guard ++ r) := by
  induction fuel generalizing g with
  | zero => exact explained
  | succ k ih =>
    cases found : g.findUnit? with
    | none => simpa only [CNF.unitPropagateWithTrailAux,found] using explained
    | some u =>
      simpa only [CNF.unitPropagateWithTrailAux,found] using
        ih (g.restrict u.1 u.2) (width_after_restrict small u)
          (guarded_unit cap small explained u (CNF.mem_of_findUnit?_eq_some found))

private theorem guarded_binary_derivation {f g : CNF Nat} {w : Nat} {guard r : Clause Nat}
    (cap : guard.length + 2 ≤ w) (small : ∀ r ∈ g,r.length ≤ 2)
    (explained : ∀ r ∈ g,Covered w f (guard ++ r)) (proof : g.Derives r) :
    r.length ≤ 2 ∧ Covered w f (guard ++ r) := by
  induction proof with
  | mem used => exact ⟨small _ used,explained _ used⟩
  | @resolvent c d v _ _ pos negated ih₁ ih₂ =>
    have left := shorter pos
    have right := shorter negated
    have thin : (c.resolvent d v).length ≤ 2 := by
      rw [Clause.resolvent,List.length_append]
      exact Nat.add_le_add (Nat.le_of_lt_succ (left.trans_le ih₁.1)) (Nat.le_of_lt_succ (right.trans_le ih₂.1))
    exact ⟨thin,covered_resolve ih₁.2 ih₂.2 (guarded_width cap thin) (guarded_join guard c d v)⟩

theorem binary_refutation_covered {f g : CNF Nat} {w : Nat} {guard : Clause Nat} (cap : guard.length + 2 ≤ w)
    (small : ∀ r ∈ g,r.length ≤ 2) (explained : ∀ r ∈ g,Covered w f (guard ++ r))
    (conflict : ¬ g.Satisfiable) : Covered w f guard := by
  simpa only [List.append_nil] using
    (guarded_binary_derivation cap small explained (CNF.derives_nil_of_not_satisfiable conflict)).2

theorem neg_twice (l : Lit) : neg (neg l) = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

theorem restriction_source {g : CNF Nat} {pins r : Clause Nat} (used : r ∈ g.restrictList pins) :
    ∃ s ∈ g, s ⊆ pins.map neg ++ r := by
  induction pins generalizing g with
  | nil => exact ⟨r,used,by simp⟩
  | cons p ps ih =>
    obtain ⟨mid,hm,sub⟩ := ih used
    obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hm
    refine ⟨s,hs,?_⟩
    intro l hl
    by_cases removed : l = neg p
    · subst l
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub (List.mem_filter.mpr ⟨hl,decide_eq_true removed⟩))

private theorem length_after_pins {g : CNF Nat} {b : Nat} (small : ∀ r ∈ g,r.length ≤ b) (pins : Clause Nat) :
    ∀ r ∈ g.restrictList pins,r.length ≤ b := by
  induction pins generalizing g with
  | nil => exact small
  | cons p ps ih => exact ih (width_after_restrict small p)

/-- The two-SAT instance obtained after restricting by the supplied pins and propagating units. -/
def cutBoard (f : CNF Nat) (pins : Clause Nat) : CNF Nat :=
  HornHull.binaryPart (f.restrictList pins).unitPropagate

def cutReject (f : CNF Nat) (pins : Clause Nat) : Bool := !TwoSAT.solve (cutBoard f pins)

theorem cutReject_iff (f : CNF Nat) (pins : Clause Nat) :
    cutReject f pins = true ↔ ¬ (cutBoard f pins).Satisfiable := by
  have answer := (TwoSAT.solve_eq_true_iff (cutBoard f pins)).trans
    (and_iff_right (Obstruction.binary_width (f.restrictList pins).unitPropagate))
  unfold cutReject
  cases h : TwoSAT.solve (cutBoard f pins) <;> simp [answer.symm,h]

private theorem apply_agree {pins : Clause Nat} {a : Nat → Bool}
    (agrees : ∀ l ∈ pins, a l.1 = l.2) : CNF.applyAssignList pins a = a := by
  induction pins with
  | nil => rfl
  | cons l ls ih =>
    rw [CNF.applyAssignList_cons,ih (fun t ht => agrees t (List.mem_cons_of_mem _ ht)),
      ← agrees l List.mem_cons_self,Function.update_eq_self]

theorem cutReject_entails {f : CNF Nat} {pins : Clause Nat} (bad : cutReject f pins = true)
    {a : Nat → Bool} (model : f.eval a = true) : Clause.eval a (pins.map neg) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro fails
  have agrees (l : Lit) (hl : l ∈ pins) : a l.1 = l.2 := by
    have off := (Clause.eval_eq_false_iff ..).mp fails (neg l) (List.mem_map_of_mem hl)
    simpa [neg] using off
  have restricted : (f.restrictList pins).eval a = true :=
    (CNF.eval_restrictList ..).trans ((apply_agree agrees).symm ▸ model)
  have propagated := ((CNF.eval_unitPropagate_iff _ a).mpr restricted).2
  exact (cutReject_iff _ _).mp bad ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp propagated r (List.mem_filter.mp hr).1⟩

theorem cut_covered {f g : CNF Nat} {w b : Nat} {pins : Clause Nat}
    (small : ∀ r ∈ g,r.length ≤ b) (explained : ∀ r ∈ g,Covered w f r)
    (cap : pins.length + max 2 (b - 1) ≤ w)
    (conflict : cutReject g pins = true) : Covered w f (pins.map neg) := by
  let guard := pins.map neg
  let start := g.restrictList pins
  have n : guard.length = pins.length := List.length_map _
  have unitCap : guard.length + (b - 1) ≤ w := by
    rw [n]
    exact (Nat.add_le_add_left (le_max_right 2 (b - 1)) pins.length).trans cap
  have binaryCap : guard.length + 2 ≤ w := by
    rw [n]
    exact (Nat.add_le_add_left (le_max_left 2 (b - 1)) pins.length).trans cap
  have initial : ∀ r ∈ start,Covered w f (guard ++ r) := by
    intro r hr
    obtain ⟨s,hs,sub⟩ := restriction_source hr
    exact covered_mono (explained s hs) sub
  have propagated : ∀ r ∈ start.unitPropagate,Covered w f (guard ++ r) :=
    guarded_propagate_aux unitCap start.length start (length_after_pins small pins) initial
  have bad : ¬ (cutBoard g pins).Satisfiable := (cutReject_iff _ _).mp conflict
  exact binary_refutation_covered binaryCap (Obstruction.binary_width start.unitPropagate)
    (fun r hr => propagated r (List.mem_filter.mp hr).1) bad

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

attribute [local irreducible] CNF.unitPropagate HornHull.binaryPart in
theorem cutBoard_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => cutBoard p.1 p.2) (encPair C R) C :=
  (ForcedBatch.binary_poly.comp (Probe.unit_poly.comp SemanticSupport.FloodClosure.restrictList_poly)).of_enc_eq
    (fun _ => rfl)

attribute [local irreducible] cutBoard in
theorem cutReject_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => cutReject p.1 p.2)
    (encPair C R) encBool :=
  (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp cutBoard_poly)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.UnitCutWidth

namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution

open Cslib.Logic.PL
open CanonicalResidual.LiteralSelector.NAEMotif (neg)

/-- The pair-cut instance of the bounded derivation. -/
abbrev WidthFour {V : Type*} [DecidableEq V] (f : CNF V) (r : Clause V) : Prop :=
  UnitCutWidth.Bounded 4 f r

abbrev Covered (f : CNF Nat) (r : Clause Nat) : Prop := UnitCutWidth.Covered 4 f r

theorem WidthFour.isProof {V : Type*} [DecidableEq V] {f : CNF V} {r : Clause V} (proof : WidthFour f r) :
    ∃ ls, f.IsProof ls ∧ r ∈ ls ∧ ∀ c ∈ ls,c.width ≤ 4 :=
  UnitCutWidth.Bounded.isProof proof

theorem covered_mono {f : CNF Nat} {r s : Clause Nat} (covered : Covered f r) (sub : r ⊆ s) :
    Covered f s := UnitCutWidth.covered_mono covered sub

theorem covered_resolve {f : CNF Nat} {c d r : Clause Nat} {v : Nat}
    (left : Covered f c) (right : Covered f d) (width : r.width ≤ 4)
    (fits : c.resolvent d v ⊆ r) : Covered f r :=
  UnitCutWidth.covered_resolve left right width fits

theorem binary_refutation_covered {f g : CNF Nat} {guard : Clause Nat} (few : guard.length ≤ 2)
    (small : ∀ r ∈ g,r.length ≤ 2) (explained : ∀ r ∈ g,Covered f (guard ++ r))
    (conflict : ¬ g.Satisfiable) : Covered f guard :=
  UnitCutWidth.binary_refutation_covered (Nat.add_le_add_right few 2) small explained conflict

theorem unit_cut_covered {f g : CNF Nat} {e : Pair} (small : ∀ r ∈ g,r.length ≤ 3)
    (explained : ∀ r ∈ g,Covered f r) (conflict : unitRejects g e = true) :
    Covered f [e.1,e.2] := by
  have guard_eq : (denial e).map neg = [e.1,e.2] := by simp [denial,UnitCutWidth.neg_twice]
  rw [← guard_eq]
  exact UnitCutWidth.cut_covered (pins := denial e) small explained (Nat.le_refl 4) conflict

end CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution
