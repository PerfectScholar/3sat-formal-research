import ResidualSharedXORTwoSATNative
import ResidualSemanticSupportPinnedChoices

/-! Use a shared binary frame to remove an alternative covered by two other loads. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryCover

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open PrivateXORProjection (Loads)
open BoundaryStates (Fits)
open Unate (flip)

local notation "loadFactor" => PrivateXORProjection.factor

abbrev Lit := Literal Nat
abbrev Wide (f : CNF Nat) := ∀ r ∈ f, r.length ≤ 2

def signedScope (names loads : Clause Nat) : Prop :=
  ∀ l ∈ loads, l ∈ names ∧ flip l ∈ names

def liveFalsifiers (p : (CNF Nat × Clause Nat) × Clause Nat) : Clause Nat :=
  (p.2.map flip).filter (ChoicePath.live p.1)

def covered (p : CNF Nat × Loads) : Bool :=
  let left := liveFalsifiers ((p.1,p.2.1),p.2.2.1)
  let right := liveFalsifiers ((p.1,p.2.1),p.2.2.2)
  !(left.any fun l => right.any (ChoicePath.compatible p.1 l))

private theorem flip_fails (a : Nat → Bool) (l : Lit) : Fits a [flip l] ↔ l.eval a = false := by
  have eq := BinaryAffine.pins_miss [l] a
  simpa [Clause.eval_cons] using eq

private theorem shrinkPins {base : CNF Nat} {small large : Clause Nat} (sub : small ⊆ large)
    (h : ∃ a, base.eval a = true ∧ Fits a large) : ∃ a, base.eval a = true ∧ Fits a small := by
  obtain ⟨a,good,done⟩ := h
  exact ⟨a,good,fun l hl => done l (sub hl)⟩

theorem uncovered_exact {base : CNF Nat} {names t u v : Clause Nat} (wide : Wide base)
    (st : signedScope names t) (su : signedScope names u) (sv : signedScope names v) :
    covered (BinaryAffine.summary base names,(t,u,v)) = false ↔
      ∃ a, base.eval a = true ∧ Fits a t ∧ ¬ Fits a u ∧ ¬ Fits a v := by
  let table := BinaryAffine.summary base names
  have scope (l : Lit) (hl : l ∈ names) : flip (flip l) ∈ names := by
    rw [BinaryAffine.flip_involutive]
    exact hl
  have pinScope (l : Lit) (hl : l ∈ t) : flip l ∈ names := (st l hl).2
  have available (w : Clause Nat) (l : Lit) (seen : l ∈ w) (sw : signedScope names w) :
      ChoicePath.live (table,t) (flip l) = true ↔
        ∃ a, base.eval a = true ∧ Fits a (flip l :: t) :=
    CanonicalResidual.SemanticSupport.PinnedChoices.live_iff wide (scope l (sw l seen).1) pinScope
  have paired (l r : Lit) (hl : l ∈ u) (hr : r ∈ v) :
      ChoicePath.compatible table (flip l) (flip r) = true ↔
        ∃ a, base.eval a = true ∧ Fits a [flip l,flip r] := by
    rw [ChoicePath.compatible,Bool.not_eq_true']
    apply ChoicePath.unblocked_iff wide
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact scope _ (su _ hl).1
    · exact scope _ (sv _ hr).1
  have outputScope (l : Lit) (w : Clause Nat) :
      l ∈ liveFalsifiers ((table,t),w) ↔
        ∃ a ∈ w, flip a = l ∧ ChoicePath.live (table,t) l = true := by
    simp only [liveFalsifiers,List.mem_filter,List.mem_map]
    constructor
    · rintro ⟨⟨a,h,eq⟩,run⟩
      exact ⟨a,h,eq,run⟩
    · rintro ⟨a,h,eq,run⟩
      exact ⟨⟨a,h,eq⟩,run⟩
  unfold covered
  change (!(List.any (liveFalsifiers ((table,t),u)) fun l =>
      (liveFalsifiers ((table,t),v)).any (ChoicePath.compatible table l))) = false ↔ _
  rw [Bool.not_eq_false']
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨l,seen,r,seen',edge⟩
    obtain ⟨x,hx,rfl,openX⟩ := (outputScope l u).mp seen
    obtain ⟨y,hy,rfl,openY⟩ := (outputScope r v).mp seen'
    have first := (available u x hx su).mp openX
    have second := (available v y hy sv).mp openY
    have both := (paired x y hx hy).mp edge
    have pins := shrinkPins (List.subset_cons_of_subset _ (List.Subset.refl t)) first
    have models (l : Lit) (hl : l ∈ [flip x,flip y]) : ∃ a, base.eval a = true ∧ Fits a (l::t) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact first
      · exact second
    have pairs : [flip x,flip y].Pairwise (fun l r => ∃ a, base.eval a = true ∧ Fits a [l,r]) := by
      refine List.pairwise_cons.mpr ⟨?_,.cons (by simp) .nil⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact both
    obtain ⟨a,baseOK,fit⟩ := CanonicalResidual.SemanticSupport.PinnedChoices.extend_selected wide pins models pairs
    have breaks (w : Clause Nat) (l : Lit) (listed : l ∈ w) (pinned : flip l ∈ [flip x,flip y]) : ¬ Fits a w := by
      intro good
      have yes : l.eval a = true := (Literal.eval_eq_true_iff ..).mpr (good _ listed)
      have no := (flip_fails a l).mp fun z hz =>
        fit z (List.mem_append_left _ ((List.mem_singleton.mp hz).symm ▸ pinned))
      exact Bool.false_ne_true (no.symm.trans yes)
    exact ⟨a,baseOK,fun l hl => fit l (List.mem_append_right _ hl),
      breaks u x hx (by simp),breaks v y hy (by simp)⟩
  · rintro ⟨a,baseOK,fit,hu,hv⟩
    classical
    have fail (w : Clause Nat) (no : ¬ Fits a w) : ∃ l ∈ w, l.eval a = false := by
      by_contra missing
      apply no
      intro l hl
      apply (Literal.eval_eq_true_iff ..).mp
      cases h : Literal.eval a l
      · exact (missing ⟨l,hl,h⟩).elim
      · rfl
    obtain ⟨x,hx,fx⟩ := fail u hu
    obtain ⟨y,hy,fy⟩ := fail v hv
    have forced (l : Lit) (lost : l.eval a = false) : a (flip l).1 = (flip l).2 :=
      (flip_fails a l).mpr lost _ (by simp)
    have extend (l : Lit) (lost : l.eval a = false) : Fits a (flip l :: t) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact forced l lost
      · exact fit z hz
    have joint : Fits a [flip x,flip y] := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact forced x fx
      · exact forced y fy
    exact ⟨flip x,(outputScope _ _).mpr ⟨x,hx,rfl,(available u x hx su).mpr ⟨a,baseOK,extend x fx⟩⟩,
      flip y,(outputScope _ _).mpr ⟨y,hy,rfl,(available v y hy sv).mpr ⟨a,baseOK,extend y fy⟩⟩,
      (paired x y hx hy).mpr ⟨a,baseOK,joint⟩⟩

theorem covered_exact {base : CNF Nat} {alphabet t u v : Clause Nat} (wide : Wide base)
    (st : signedScope alphabet t) (su : signedScope alphabet u) (sv : signedScope alphabet v) :
    covered (BinaryAffine.summary base alphabet,(t,u,v)) = true ↔
      ∀ a, base.eval a = true → Fits a t → Fits a u ∨ Fits a v := by
  classical
  constructor
  · intro yes a model chosen
    by_contra no
    have lost := (uncovered_exact wide st su sv).mpr
      ⟨a,model,chosen,fun h => no (Or.inl h),fun h => no (Or.inr h)⟩
    rw [yes] at lost
    contradiction
  · intro all
    cases test : covered (BinaryAffine.summary base alphabet,(t,u,v))
    · obtain ⟨a,model,chosen,notU,notV⟩ := (uncovered_exact wide st su sv).mp test
      exact ((all a model chosen).elim notU notV).elim
    · rfl

def trimLoad (p : CNF Nat × Loads) : Loads :=
  let t := p.2.1
  let u := p.2.2.1
  let v := p.2.2.2
  if covered (p.1,(t,u,v)) then (u,v,u)
  else if covered (p.1,(u,t,v)) then (t,v,t)
  else if covered (p.1,(v,t,u)) then (t,u,t)
  else p.2

private theorem factor_holds (ts : Loads) (a : Nat → Bool) :
    loadFactor ts a = true ↔ Fits a ts.1 ∨ Fits a ts.2.1 ∨ Fits a ts.2.2 := by
  simp [PrivateXORProjection.factor,Bool.or_eq_true,List.all_eq_true,Literal.eval_eq_true_iff,Fits,or_assoc]

theorem omit_exact {base : CNF Nat} {alphabet : Clause Nat} {f : Loads}
    (wide : Wide base) (sc : ∀ t ∈ terms f, signedScope alphabet t) {a : Nat → Bool}
    (model : base.eval a = true) :
    loadFactor (trimLoad (BinaryAffine.summary base alphabet,f)) a = true ↔ loadFactor f a = true := by
  have st := sc f.1 (by simp [terms])
  have su := sc f.2.1 (by simp [terms])
  have sv := sc f.2.2 (by simp [terms])
  dsimp only [trimLoad]
  split
  · rename_i valid
    have use := (covered_exact wide st su sv).mp valid a model
    simp only [factor_holds]
    tauto
  · split
    · rename_i valid
      have use := (covered_exact wide su st sv).mp valid a model
      simp only [factor_holds]
      tauto
    · split
      · rename_i valid
        have use := (covered_exact wide sv st su).mp valid a model
        simp only [factor_holds]
        tauto
      · rfl

def literals (s : State) : Clause Nat := (s.2.flatMap terms).flatten

def alphabet (s : State) : Clause Nat := ((literals s) ++ (literals s).map flip).dedup

def relation (s : State) : CNF Nat := BinaryAffine.summary s.1.2 (alphabet s)

def applyTable (p : List Loads × CNF Nat) : List Loads :=
  p.1.map fun f => trimLoad (p.2,f)

def compact (s : State) : State := (s.1,applyTable (s.2,relation s))

theorem alphabet_scope {s : State} {f : Loads} (hf : f ∈ s.2) {t : Clause Nat}
    (ht : t ∈ terms f) : signedScope (alphabet s) t := by
  intro x hx
  have found : x ∈ literals s := List.mem_flatten.mpr ⟨t,List.mem_flatMap.mpr ⟨f,hf,ht⟩,hx⟩
  exact ⟨List.mem_dedup.mpr (List.mem_append_left _ found),
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem found))⟩

theorem compact_exact {s : State} (wide : Wide s.1.2) (a : Nat → Bool) :
    Holds (compact s) a ↔ Holds s a := by
  change (s.1.1.Holds a ∧ s.1.2.eval a = true) ∧
    (∀ f ∈ applyTable (s.2,relation s), loadFactor f a = true) ↔
    (s.1.1.Holds a ∧ s.1.2.eval a = true) ∧ (∀ f ∈ s.2, loadFactor f a = true)
  apply and_congr_right
  intro base
  simp only [applyTable,List.forall_mem_map]
  exact ⟨fun h f hf => (omit_exact wide (fun t => alphabet_scope hf) base.2).mp (h f hf),
    fun h f hf => (omit_exact wide (fun t => alphabet_scope hf) base.2).mpr (h f hf)⟩

def wideCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 2)

theorem wideCheck_exact (f : CNF Nat) : wideCheck f = true ↔ Wide f := by
  simp [wideCheck,Wide,List.all_eq_true]

def solve (s : State) : Option Bool :=
  if wideCheck s.1.2 then
    match Binary.solve (compact s) with
    | some answer => some answer
    | none => Binary.solve s
  else Binary.solve s

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) : b = true ↔ Satisfiable s := by
  by_cases h : wideCheck s.1.2 = true
  · cases tested : Binary.solve (compact s) with
    | none => exact Binary.solve_exact (by simpa [solve,h,tested] using hit)
    | some verdict =>
      have computed : Binary.solve (compact s) = some b := by simpa [solve,h,tested] using hit
      exact (Binary.solve_exact computed).trans (exists_congr (compact_exact ((wideCheck_exact _).mp h)))
  · exact Binary.solve_exact (by simpa only [solve,ite_eq_right h] using hit)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryCover
