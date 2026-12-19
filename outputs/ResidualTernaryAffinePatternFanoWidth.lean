import ResidualTernaryAffinePatternInvariance
import ResidualTernaryGuardFeedbackFano
import ResidualAffineCoordinateSpan
import Mathlib.Tactic.FinCases

/-! The pairwise-compatible projection of Fano keeps full affine span through five names. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.Invariance.FanoWidth

open Cslib.Logic.PL Cslib.Complexity Finset
open CanonicalResidual.NAE (fano)
open PhaseJoin.AffineCoordinateSpan (reaches setBit)

abbrev Vertex := Fin 7
abbrev Bits := Vertex → Bool

private def name (v : Vertex) : Nat := v.val + 1

private theorem injectiveName : Function.Injective name := by
  intro v w eq
  apply Fin.ext
  exact Nat.succ.inj eq

private def active (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 7

private instance (x : Nat) : Decidable (active x) := inferInstanceAs (Decidable (1 ≤ x ∧ x ≤ 7))

private def index (n : Nat) (h : active n) : Vertex := ⟨n-1,by unfold active at h; omega⟩

private theorem name_index (n : Nat) (h : active n) : name (index n h) = n := by
  change n - 1 + 1 = n
  unfold active at h
  omega

private def scatter (w : Bits) (a : Assignment) (n : Nat) : Bool :=
  if h : active n then w (index n h) else a n

private theorem scatter_on (w : Bits) (a : Assignment) (i : Vertex) : scatter w a (name i) = w i := by
  have bound : active (name i) := by unfold active name; omega
  have same : index (name i) bound = i := injectiveName (name_index _ _)
  simp [scatter,bound,same]

private theorem update_on (w : Bits) (a : Assignment) (i : Vertex) (b : Bool) :
    scatter (Function.update w i b) a = setBit (scatter w a) (name i) b := by
  funext n
  by_cases inside : active n
  · let j := index n inside
    have same : name j = n := name_index n inside
    rw [← same,scatter_on]
    by_cases eq : j = i
    · simp [setBit,eq]
    · have away : name j ≠ name i := fun e => eq (injectiveName e)
      simp [setBit,away,eq,scatter_on]
  · have away : n ≠ name i := fun e => inside (e ▸ (show active (name i) by unfold active name; omega))
    simp [scatter,inside,setBit,away]

private def pivot (p q : Vertex) : Vertex := ⟨((Nat.xor (name p) (name q))-1)%7,by omega⟩

private def anchor (p q : Vertex) (b : Bool) : Bits := fun i => if i = pivot p q then b else !b

private def completions (p q : Vertex) (w : Bits) : List Bits :=
  let extend (x y : Bool) := Function.update (Function.update w p x) q y
  [extend false false,extend false true,extend true false,extend true true]

private theorem completions_agree {p q : Vertex} {w t : Bits} (used : t ∈ completions p q w) (i : Vertex)
    (first : i ≠ p) (second : i ≠ q) : t i = w i := by
  simp only [completions,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> simp [first,second]

private def shares (x y : List Bool) : Bool := (x.zipWith (· && ·) y).any id

private theorem shares_map {A : Type} (xs : List A) (p q : A → Bool) :
    shares (xs.map p) (xs.map q) = true ↔ ∃ x ∈ xs, p x = true ∧ q x = true := by
  induction xs with
  | nil => simp [shares]
  | cons x xs ih =>
    simp only [shares,List.map_cons,List.zipWith_cons_cons,List.any_cons,id_eq,Bool.or_eq_true,Bool.and_eq_true,
      List.mem_cons] at *
    rw [ih]
    constructor
    · rintro (h | ⟨y,hy,yes⟩)
      · exact ⟨x,.inl rfl,h⟩
      · exact ⟨y,.inr hy,yes⟩
    · rintro ⟨y,(rfl | hy),yes⟩
      · exact .inl yes
      · exact .inr ⟨y,hy,yes⟩

private def signature (p q : Vertex) (w : Bits) (r : Clause Nat) : List Bool :=
  (completions p q w).map (fun a => r.eval (scatter a (fun _ => false)))

private def viable (p q : Vertex) (w : Bits) : Bool :=
  let tests := fano.map (signature p q w)
  tests.all fun r => tests.all (shares r)

private def familyTest (p q : Vertex) (b : Bool) : Bool :=
  let w := anchor p q b
  viable p q w && ((List.finRange 7).all fun i =>
    i == pivot p q || viable p q (Function.update w i (!(w i))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem table (p q : Vertex) (different : p ≠ q) (b : Bool) : familyTest p q b = true := by
  revert q b
  fin_cases p <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem clause_bounds :
    fano.all (fun r => r.all fun l => decide (active l.1)) = true := by decide +kernel

private theorem row_inside {r : Clause Nat} (seen : r ∈ fano) {l : Literal Nat} (used : l ∈ r) :
    active l.1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp clause_bounds r seen) l used)

private theorem scatter_eval (w : Bits) (a b : Assignment) {r : Clause Nat} (seen : r ∈ fano) :
    r.eval (scatter w a) = r.eval (scatter w b) :=
  Clause.eval_congr (fun l hl => by simp [scatter,row_inside seen hl])

private theorem local_of_table {g : Equations} (taut : ∀ a, g.Holds a) {ns : Names} {p q : Vertex}
    (absentP : name p ∉ ns) (absentQ : name q ∉ ns) {w : Bits} (hit : viable p q w = true)
    (a : Assignment) : Local (g,fano) ns (scatter w a) := by
  refine ⟨⟨_,taut _,fun _ _ => rfl⟩,?_⟩
  intro r hr s hs
  have same : shares (signature p q w r) (signature p q w s) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hit _ (List.mem_map_of_mem hr)) _ (List.mem_map_of_mem hs)
  obtain ⟨t,used,first,second⟩ := (shares_map _ _ _).mp same
  refine ⟨scatter t a,taut _,?_,(scatter_eval t a _ hr).trans first,(scatter_eval t a _ hs).trans second⟩
  intro v hv
  by_cases inside : active v
  · let i := index v inside
    have named : name i = v := name_index v inside
    have hp : i ≠ p := fun eq => absentP (eq ▸ (named ▸ hv))
    have hq : i ≠ q := fun eq => absentQ (eq ▸ (named ▸ hv))
    rw [← named,scatter_on,scatter_on]
    exact completions_agree used i hp hq
  · simp [scatter,inside]

private theorem has_two_missing (ns : Names) (small : ns.length ≤ 5) :
    ∃ p q : Vertex, p ≠ q ∧ name p ∉ ns ∧ name q ∉ ns := by
  let seen := (univ : Finset Vertex).filter fun v => name v ∈ ns
  let missing := (univ : Finset Vertex) \ seen
  have covers : seen.image name ⊆ ns.toFinset := fun n hn => by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have size : seen.card ≤ 5 := by
    have count := (Finset.card_le_card covers).trans ((List.toFinset_card_le ns).trans small)
    rwa [Finset.card_image_of_injective seen injectiveName] at count
  have two : 2 ≤ missing.card := by
    have eq : missing.card = 7-seen.card := by
      simp [missing,Finset.card_sdiff_of_subset (Finset.subset_univ seen)]
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < missing.card)
  have positive : 0 < (missing.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp positive
  obtain ⟨different,hq'⟩ := Finset.mem_erase.mp hq
  refine ⟨p,q,Ne.symm different,?_,?_⟩
  · simpa [missing,seen] using hp
  · simpa [missing,seen] using hq'

theorem spans_through_five {g : Equations} (taut : ∀ a, g.Holds a) (ns : Names) (small : ns.length ≤ 5) :
    Spans (g,fano) ns (fun _ => True) := by
  obtain ⟨p,q,different,absentP,absentQ⟩ := has_two_missing ns small
  intro P closed models target _
  let t := pivot p q
  let w := anchor p q (target (name t))
  let initial := scatter w target
  have family := Bool.and_eq_true_iff.mp (table p q different (target (name t)))
  have base : P initial := models _ (local_of_table taut absentP absentQ family.1 target)
  let names := ((List.finRange 7).filter (· != t)).map name
  apply reaches closed names initial target base
  · intro v outside
    by_cases inside : active v
    · let i := index v inside
      have named : name i = v := name_index v inside
      have eq : i = t := by
        by_contra wrong
        apply outside
        exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp,bne_iff_ne.mpr wrong⟩,named⟩
      rw [← named]
      change scatter w target (name i) = target (name i)
      rw [scatter_on,eq]
      simp [w,anchor,t]
    · exact dite_eq_right inside
  · intro v hv
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp hv
    have away : i ≠ t := bne_iff_ne.mp (List.mem_filter.mp used).2
    have good (b : Bool) : P (setBit initial (name i) b) := by
      have hit : viable p q (Function.update w i b) = true := by
        by_cases current : b = w i
        · subst b
          have same : Function.update w i (w i) = w := Function.update_eq_self _ _
          rw [same]
          exact family.1
        · have bitsDiff (x y : Bool) : x ≠ y → x = !y := by cases x <;> cases y <;> decide
          have opposite : b = !(w i) := bitsDiff b (w i) current
          rw [opposite]
          have read := List.all_eq_true.mp family.2 i (by simp)
          exact (Bool.or_eq_true_iff.mp read).resolve_left (fun yes => away (beq_iff_eq.mp yes))
      rw [show setBit initial (name i) b = scatter (Function.update w i b) target from (update_on w target i b).symm]
      exact models _ (local_of_table taut absentP absentQ hit target)
    exact ⟨initial,good false,good true⟩

theorem no_local_one_outside {f : Form} (unsat : ¬ f.Satisfiable) (ns : Names) (x : Nat)
    (listed : ∀ v ∈ f.vars, v = x ∨ v ∈ ns) (g : Equations) (a : Assignment) :
    ¬ Local (g,f) ns a := by
  let trial (b : Bool) := Function.update a x b
  have fails (b : Bool) : ∃ r ∈ f, r.eval (trial b) = false := by
    by_contra no
    apply unsat
    refine ⟨trial b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases result : r.eval (trial b)
    · exact (no ⟨r,hr,result⟩).elim
    · rfl
  obtain ⟨r,hr,rf⟩ := fails false
  obtain ⟨s,hs,sf⟩ := fails true
  intro local'
  obtain ⟨t,_,same,ry,sy⟩ := local'.2 r hr s hs
  have reads {c : Clause Nat} (hc : c ∈ f) : c.eval t = c.eval (trial (t x)) := by
    apply Clause.eval_congr
    intro l hl
    rcases listed l.1 (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩) with eq | on
    · simp [trial,eq]
    · by_cases eq : l.1 = x
      · simp [trial,eq]
      · exact (same l.1 on).trans (Function.update_of_ne eq _ _).symm
  cases has : t x
  · have bad : r.eval t = false := (reads hr).trans (has.symm ▸ rf)
    exact Bool.noConfusion (bad.symm.trans ry)
  · have bad : s.eval t = false := (reads hs).trans (has.symm ▸ sf)
    exact Bool.noConfusion (bad.symm.trans sy)

private theorem full_unsat : ¬ fano.Satisfiable := Feedback.Pairwise.Fano.unsat_stalled.1

theorem six_names_empty (g : Equations) (a : Assignment) : ¬ Local (g,fano) [1,2,3,4,5,6] a := by
  apply no_local_one_outside full_unsat _ 7 _ g a
  intro v hv
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
  have within := row_inside hr used
  unfold active at within
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

open CanonicalResidual.SemanticSupport
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

set_option maxRecDepth 12000 in
private theorem seed_shape :
    ParityCatalog.extract fano = [] ∧ QuotientParity.recovered fano [] = [] ∧
      SignedSaturation.smallRows fano = [] := by decide +kernel

theorem initial_taut (a : Assignment) : (seed fano).Holds a := by
  have same : seed fano = fromBinary fano.distinctVars [] := by
    simp [seed,seed_shape.1,seed_shape.2.1,seed_shape.2.2]
  rw [same]
  intro e he
  have width : SemanticJointPivot.Binary ([] : Form) := by simp [SemanticJointPivot.Binary]
  exact ((fromBinary_exact width).mp he).2 a rfl

theorem fano_rounds_taut (n : Nat) (a : Assignment) : (rounds fano n).Holds a := by
  apply rounds_taut initial_taut _ n a
  intro g taut e he
  exact spans_through_five taut e.vars ((catalog_width he).trans (by decide))

private theorem all_fano_rounds : StaysTautological fano := by
  intro g taut e he
  exact spans_through_five taut e.vars ((catalog_width he).trans (by decide))

theorem declines : attempt fano = none := by
  have legal : legalize fano = fano := by decide +kernel
  unfold attempt
  rw [legal]
  exact checked_declines initial_taut all_fano_rounds
    (row := [(1,true),(2,true),(3,true)]) (by decide +kernel) (a := fun _ => false) (by decide)

theorem separates :
    ¬ fano.Satisfiable ∧ attempt fano = none ∧ Learning.attempt fano = some false :=
  ⟨full_unsat,declines,Learning.Fano.decides⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.Invariance.FanoWidth
