import ResidualAffinePhaseMaskSignedGramNative

/-! Conditional squared mass gives exact support tests and recovers a support point by pins. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)

abbrev Names := List Nat
abbrev Pins := List (Literal Nat)
abbrev Search := (Table × Equations) × Names

def names (ts : Table) : Names := XORSAT.labels (ts.flatMap Prod.fst)

def Local (ns : Names) (F : Equations) : Prop := ∀ e ∈ F, e.vars ⊆ ns

theorem names_scope {ts : Table} {t : Entry} (ht : t ∈ ts) : Local (names ts) t.1 :=
  fun e he v hv => XORSAT.mem_labels.mpr ⟨e,List.mem_flatMap.mpr ⟨t,ht,he⟩,hv⟩

theorem holds_agree {ns : Names} {F : Equations} {a b : Assignment} (locality : Local ns F)
    (agree : ∀ v ∈ ns, a v = b v) : F.Holds a ↔ F.Holds b := by
  simp only [AffineSystem.Holds]
  apply forall₂_congr
  intro e he
  unfold AffineEquation.Holds
  rw [List.map_congr_left (fun v hv => agree v (locality e he hv))]

theorem value_agree {ts : Table} {ns : Names} {a b : Assignment} (scope : names ts ⊆ ns)
    (agree : ∀ v ∈ ns, a v = b v) : value a ts = value b ts := by
  classical
  unfold value
  congr 1
  apply List.map_congr_left
  intro t ht
  have same := holds_agree (fun e he v hv => scope (names_scope ht e he hv)) agree
  simp only [indicator,same]

def masked (p : Table × Equations) : Table := product (p.1,[(p.2,1)])

def occurs (p : Table × Equations) : Bool := decide (energy (masked p) ≠ 0)

theorem masked_value (F : Equations) (ts : Table) (a : Assignment) :
    value a (masked (ts,F)) = value a ts * indicator F a := by
  simp only [masked,product_value,value_single,mul_one]

theorem occurs_exact {F : Equations} {ts : Table} :
    occurs (ts,F) = true ↔ ∃ a : Assignment, F.Holds a ∧ value a ts ≠ 0 := by
  classical
  rw [occurs,decide_eq_true_eq]
  change ¬energy (masked (ts,F)) = 0 ↔ _
  rw [energy_exact]
  simp only [not_forall]
  apply exists_congr
  intro a
  rw [masked_value]
  by_cases h : F.Holds a <;> simp [indicator,h]

def read (ps : Pins) (v : Nat) : Bool :=
  ((ps.find? (fun p => p.1 == v)).getD (v,false)).2

def pins (ps : Pins) : Equations := ps.map pin

theorem pin_agree {ps : Pins} {a : Assignment} (ok : (pins ps).Holds a) {v : Nat}
    (used : v ∈ ps.map Prod.fst) : read ps v = a v := by
  unfold read
  cases h : ps.find? (fun p => p.1 == v) with
  | none =>
    obtain ⟨l,here,eq⟩ := List.mem_map.mp used
    have absent := List.find?_eq_none.mp h l here
    exact False.elim (absent (by simp [eq]))
  | some l =>
    have hit := List.mem_of_find?_eq_some h
    have eq : l.1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : Literal Nat => p.1 == v) h)
    exact ((AffineClauseVolume.pin_holds a l).mp (ok _ (List.mem_map_of_mem hit))).symm.trans (congrArg a eq)

def choose (p : Table × Equations) (ps : Pins) (v : Nat) : Pins :=
  let no := (v,false)::ps
  if occurs (p.1,pins no ++ p.2) then no else (v,true)::ps

theorem choose_preserves {p : Table × Equations} {ps : Pins}
    (live : occurs (p.1,pins ps ++ p.2) = true) (v : Nat) :
    occurs (p.1,pins (choose p ps v) ++ p.2) = true := by
  by_cases no : occurs (p.1,pins ((v,false)::ps) ++ p.2) = true
  · simp only [choose,no,ite_true]
  · obtain ⟨a,on,nz⟩ := occurs_exact.mp live
    have bit {b : Bool} (val : a v = b) : (pins ((v,b)::ps) ++ p.2).Holds a := by
      have holdsPin : (pin (v,b)).Holds a := (AffineClauseVolume.pin_holds ..).mpr val
      exact (PairHalf.holds_cons ..).mpr ⟨holdsPin,on⟩
    have yes : a v = true := Bool.eq_true_of_not_eq_false (fun h => no (occurs_exact.mpr ⟨a,bit h,nz⟩))
    simpa only [choose,Bool.eq_false_iff.mpr no,Bool.false_eq_true,ite_false] using
      occurs_exact.mpr ⟨a,bit yes,nz⟩

theorem choose_names (p : Table × Equations) (ps : Pins) (v : Nat) :
    (choose p ps v).map Prod.fst = v :: ps.map Prod.fst := by
  dsimp only [choose]
  split <;> rfl

theorem fold_pins {p : Table × Equations} {ps : Pins} (ns : Names)
    (live : occurs (p.1,pins ps ++ p.2) = true) :
    occurs (p.1,pins (ns.foldl (choose p) ps) ++ p.2) = true ∧
      (ns.foldl (choose p) ps).map Prod.fst = ns.reverse ++ ps.map Prod.fst := by
  induction ns generalizing ps with
  | nil => exact ⟨live,by simp⟩
  | cons v ns ih =>
    obtain ⟨still,shape⟩ := ih (choose_preserves live v)
    exact ⟨still,by simpa only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append,choose_names] using shape⟩

def witness (p : Search) : Option Pins :=
  if occurs p.1 then some (p.2.foldl (choose p.1) []) else none

theorem witness_none (p : Search) : witness p = none ↔ ¬ ∃ a : Assignment, p.1.2.Holds a ∧ value a p.1.1 ≠ 0 := by
  rw [← occurs_exact]
  by_cases h : occurs p.1 = true <;> simp [witness,h]

theorem witness_exact {p : Search} {out : Pins} (h : witness p = some out)
    (within : names p.1.1 ⊆ p.2) (known : Local p.2 p.1.2) :
    p.1.2.Holds (read out) ∧ value (read out) p.1.1 ≠ 0 := by
  by_cases live : occurs p.1 = true
  · have eo : p.2.foldl (choose p.1) [] = out := by simpa [witness,live] using h
    have start : occurs (p.1.1,pins [] ++ p.1.2) = true := live
    obtain ⟨more,shape⟩ := fold_pins p.2 start
    rw [eo] at more shape
    obtain ⟨a,on,nz⟩ := occurs_exact.mp more
    obtain ⟨ps,fit⟩ := (holds_append ..).mp on
    have agree (v : Nat) (used : v ∈ p.2) : read out v = a v :=
      pin_agree ps (by simpa [shape] using used)
    exact ⟨(holds_agree known agree).mpr fit,by rwa [value_agree within agree]⟩
  · simp [witness,live] at h

def escape (p : Table × Equations) : Option Eqn :=
  p.2.find? fun e => occurs (p.1,[AffineWidthTwo.negate e])

def Closed (p : Table × Equations) : Prop := ∀ a : Assignment, value a p.1 ≠ 0 → p.2.Holds a

theorem escape_none (p : Table × Equations) : escape p = none ↔ Closed p := by
  rw [escape,List.find?_eq_none]
  constructor
  · intro no a nz e he
    by_contra fail
    exact no e he (occurs_exact.mpr ⟨a,by
      simpa only [AffineSystem.Holds,List.forall_mem_singleton] using (AffineWidthTwo.negate_exact e a).mpr fail,nz⟩)
  · intro all e he hit
    obtain ⟨a,h,nz⟩ := occurs_exact.mp hit
    exact (AffineWidthTwo.negate_exact ..).mp (h _ (List.mem_singleton_self _)) (all a nz e he)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
