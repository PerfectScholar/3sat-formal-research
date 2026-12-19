import ResidualTernaryTripleUnit

/-! Falsifying a short consequence removes just its false literals. A genuinely
three-premise consequence has a one-literal seed and a propagated conflict. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

open Cslib.Logic.PL
open BoundedInputResolution (opposite without)
open TernaryPairs (without_size without_names)

set_option maxHeartbeats 1110000
set_option maxRecDepth 12500

def remaining (q r : Clause Nat) : Clause Nat := r.filter fun l => !q.contains l

theorem remaining_mem {q r : Clause Nat} {x : Literal Nat} :
    x ∈ remaining q r ↔ x ∈ r ∧ x ∉ q := by
  simp [remaining,List.mem_filter]

theorem retained_model {q r : Clause Nat} {a : Nat → Bool} (no : q.eval a = false)
    (on : r.eval a = true) : (remaining q r).eval a = true := by
  obtain ⟨x,hx,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
  refine (Clause.eval_eq_true_iff ..).mpr ⟨x,remaining_mem.mpr ⟨hx,?_⟩,yes⟩
  intro bad
  have impossible := (Clause.eval_eq_true_iff ..).mpr ⟨x,bad,yes⟩
  rw [no] at impossible
  contradiction

noncomputable def graft (q : Clause Nat) (a b : Nat → Bool) : Nat → Bool := by
  classical
  exact fun v => if ∃ sign, (v,sign) ∈ q then a v else b v

theorem graft_falsifies {q : Clause Nat} {a : Nat → Bool} (no : q.eval a = false)
    (b : Nat → Bool) : q.eval (graft q a b) = false := by
  apply (Clause.eval_eq_false_iff ..).mpr
  intro l hl
  have pinned : ∃ c, (l.1,c) ∈ q := ⟨l.2,hl⟩
  simpa only [graft,ite_eq_left pinned] using (Clause.eval_eq_false_iff ..).mp no l hl

theorem graft_model {q r : Clause Nat} {a b : Nat → Bool} (no : q.eval a = false)
    (on : (remaining q r).eval b = true) : r.eval (graft q a b) = true := by
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
  obtain ⟨inR,offQ⟩ := remaining_mem.mp hl
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,inR,?_⟩
  classical
  by_cases pin : ∃ c, (l.1,c) ∈ q
  · obtain ⟨c,hc⟩ := pin
    have pinned : ∃ d, (l.1,d) ∈ q := ⟨c,hc⟩
    have apart : c ≠ l.2 := fun eq => offQ ((Prod.ext rfl eq : (l.1,c) = l) ▸ hc)
    have bit (v w : Bool) : v ≠ w → (!v) = w := by cases v <;> cases w <;> simp
    have flip := bit c l.2 apart
    have read := (Clause.eval_eq_false_iff ..).mp no (l.1,c) hc
    rw [graft,ite_eq_left pinned,← flip]
    exact read
  · simpa only [graft,ite_eq_right pin] using yes

abbrev PairCountermodel (q r s : Clause Nat) : Prop :=
  ∃ a : Nat → Bool, q.eval a = false ∧ r.eval a = true ∧ s.eval a = true

abbrev Concludes (q r s t : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, r.eval a = true → s.eval a = true → t.eval a = true → q.eval a = true

theorem three_entails_iff {q r s t : Clause Nat}
    (shapeR : r.IsExactThreeDistinct) (shapeS : s.IsExactThreeDistinct) (shapeT : t.IsExactThreeDistinct)
    (rs : PairCountermodel q r s) (st : PairCountermodel q s t) (tr : PairCountermodel q t r) :
    Concludes q r s t ↔
      UnitPattern (remaining q r) (remaining q s) (remaining q t) ∨
      UnitPattern (remaining q s) (remaining q t) (remaining q r) ∨
      UnitPattern (remaining q t) (remaining q r) (remaining q s) := by
  have distinct {c : Clause Nat} (shape : c.IsExactThreeDistinct) :
      ((remaining q c).map Prod.fst).Nodup :=
    shape.2.sublist ((List.filter_sublist (l := c) (p := fun l => !q.contains l)).map Prod.fst)
  have two {c d : Clause Nat} (openPair : PairCountermodel q c d) :
      PairOpen (remaining q c) (remaining q d) := by
    obtain ⟨a,bad,hc,hd⟩ := openPair
    exact ⟨a,retained_model bad hc,retained_model bad hd⟩
  rw [← triple_unit_characterization (distinct shapeR) (distinct shapeS) (distinct shapeT)
    (two rs) (two st) (two tr)]
  constructor
  · intro law
    rintro ⟨b,hr,hs,ht⟩
    obtain ⟨a,bad,_,_⟩ := rs
    have yes := law (graft q a b) (graft_model bad hr) (graft_model bad hs) (graft_model bad ht)
    rw [graft_falsifies bad b] at yes
    contradiction
  · intro no a hr hs ht
    cases truth : q.eval a
    · exact (no ⟨a,retained_model truth hr,retained_model truth hs,retained_model truth ht⟩).elim
    · rfl

theorem seed_of_remaining {q r : Clause Nat} (shape : r.IsExactThreeDistinct) (short : q.length ≤ 2)
    {x : Literal Nat} (unit : remaining q r = [x]) : x ∈ r ∧ (without x r).Perm q := by
  have read {l : Literal Nat} (used : l ∈ r) (clear : l ∉ q) : l = x := by
    have ons := remaining_mem.mpr ⟨used,clear⟩
    rw [unit] at ons
    exact List.mem_singleton.mp ons
  have hx : x ∈ r := (remaining_mem.mp (unit.symm ▸ List.mem_singleton_self x)).1
  have included : without x r ⊆ q := by
    intro l used
    obtain ⟨old,apart⟩ := List.mem_filter.mp used
    by_contra clear
    exact (bne_iff_ne.mp apart) (read old clear)
  exact ⟨hx,(List.subperm_of_subset ((without_names shape x).of_map Prod.fst) included).perm_of_length_le
    (by rw [without_size shape hx]; exact short)⟩

theorem remaining_seed {r : Clause Nat} (shape : r.IsExactThreeDistinct)
    {x : Literal Nat} (hx : x ∈ r) : remaining (without x r) r = [x] := by
  have nd := shape.2.of_map Prod.fst
  have withoutX : x ∉ without x r := by simp [without]
  have gone : (remaining (without x r) (without x r)) = [] :=
    List.filter_eq_nil_iff.mpr fun l hl => by simp [hl]
  have rep : r.Perm (x::without x r) := by
    simpa only [without,← nd.erase_eq_filter x] using List.perm_cons_erase hx
  have after := rep.filter fun l => !(without x r).contains l
  change (remaining (without x r) r).Perm ((x :: without x r).filter (fun l => !(without x r).contains l)) at after
  apply List.perm_singleton.mp
  have right : (x :: without x r).filter (fun l => !(without x r).contains l) = [x] := by
    have missing : (without x r).contains x = false :=
      Bool.eq_false_iff.mpr fun on => withoutX (List.contains_iff_mem.mp on)
    simp only [List.filter_cons,missing,Bool.not_false,ite_true]
    change x :: remaining (without x r) (without x r) = [x]
    rw [gone]
  rwa [right] at after

theorem seed_pattern_sound {q r s t : Clause Nat}
    (joins : UnitPattern (remaining q r) (remaining q s) (remaining q t)) :
    Concludes q r s t := by
  intro a hr hs ht
  cases qYes : q.eval a
  · exact (unitPattern_unsat joins ⟨a,retained_model qYes hr,retained_model qYes hs,retained_model qYes ht⟩).elim
  · rfl

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples
