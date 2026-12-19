import ResidualAffineCoverGuardLinear

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append select select_exact)
open DistinctSupports (support)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)

set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

def query (f : CNF Nat) : Query := ([],f.map make)

def Nonzero (f : CNF Nat) : Prop := ∀ c ∈ f,0 ∉ support c

private def toggle (s : Finset Nat) (a : Assignment) : Assignment :=
  fun v => if v ∈ s then !a v else a v

private theorem relative_toggle {s : Finset Nat} (nz : 0 ∉ s) (a : Assignment) (v : Nat) :
    relative (toggle s a) v = if v ∈ s then !(relative a v) else relative a v := by
  unfold relative
  have root : toggle s a 0 = a 0 := by simp [toggle,nz]
  rw [root]
  by_cases present : v ∈ s
  · simp only [toggle,present,ite_true]
    cases a v <;> cases a 0 <;> rfl
  · simp [toggle,present]

private theorem toggle_mix {x y : Nat} (apart : x ≠ y) (a : Assignment) :
    (fun v => toggle {x} a v + toggle {y} a v + toggle {x,y} a v) = a := by
  funext v
  by_cases left : v = x <;> by_cases right : v = y
  · exact (apart (left.symm.trans right)).elim
  · subst v
    simp only [toggle,Finset.mem_singleton,Finset.mem_insert,eq_self,apart,true_or,ite_true,ite_false]
    cases a x <;> rfl
  · subst v
    simp only [toggle,Finset.mem_singleton,Finset.mem_insert,eq_self,Ne.symm apart,false_or,ite_true,ite_false]
    cases a y <;> rfl
  · simp only [toggle,Finset.mem_singleton,Finset.mem_insert,left,right,false_or,ite_false]
    cases a v <;> rfl

theorem rank_stays_large_of_free {h : Equations} {s : Finset Nat} {b : Assignment}
    (board : ∀ a, h.Holds a ↔ Pins s b a) {c : Clause Nat}
    (shape : c.IsExactThreeDistinct) (frees : 1 < (support c \ s).card)
    (nz : 0 ∉ support c) (live : XORSAT.Satisfiable (make c ++ h)) :
    1 < (select h (make c)).length := by
  obtain ⟨a,model⟩ := live
  obtain ⟨pinC,on⟩ := (holds_append ..).mp model
  obtain ⟨x,hx,y,hy,apart⟩ := Finset.one_lt_card.mp frees
  have test (t : Finset Nat) (out : t ⊆ support c \ s) (nonempty : t.Nonempty) :
      h.Holds (toggle t a) ∧ ¬ (make c).Holds (toggle t a) := by
    have root : 0 ∉ t := fun used => nz (Finset.mem_sdiff.mp (out used)).1
    constructor
    · apply (board _).mpr
      intro v hv
      have absent : v ∉ t := fun hit => (Finset.mem_sdiff.mp (out hit)).2 hv
      simpa [relative_toggle root a v,absent] using (board a).mp on v hv
    · obtain ⟨v,used⟩ := nonempty
      intro yes
      have hc := (Finset.mem_sdiff.mp (out used)).1
      have bit := (make_pins shape a).mp pinC v hc
      have bad := (make_pins shape _).mp yes v hc
      simp only [relative_toggle root a v,used,ite_true,bit] at bad
      have neq : ∀ bit : Bool, (!bit) ≠ bit := by decide
      exact neq _ bad
  have xt := test {x} (by simpa using hx) (by simp)
  have yt := test {y} (by simpa using hy) (by simp)
  have xyt := test {x,y} (by simp [Finset.insert_subset_iff,hx,hy]) (by simp)
  by_contra notLarge
  have le : (select h (make c)).length ≤ 1 := by omega
  cases picked : select h (make c) with
  | nil =>
    have none := select_exact h (make c) _ xt.1
    rw [picked] at none
    exact xt.2 (none.mp (by simp [AffineSystem.Holds]))
  | cons eq rest =>
    have nil : rest = [] := by simpa [picked] using le
    subst rest
    have force (m : Assignment) (base : h.Holds m) :
        eq.Holds m ↔ (make c).Holds m := by
      simpa [picked,AffineSystem.Holds] using select_exact h (make c) m base
    have fail (m : Assignment) (base : h.Holds m) (miss : ¬ (make c).Holds m) :
        AffineSystem.Holds [AffineWidthTwo.negate eq] m := by
      simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using fun yes => miss ((force m base).mp yes)
    have mixed := AffineWidthTwo.mix3 (fail _ xt.1 xt.2) (fail _ yt.1 yt.2) (fail _ xyt.1 xyt.2)
    rw [toggle_mix apart] at mixed
    have miss : ¬ eq.Holds a := by simpa [AffineSystem.Holds,AffineWidthTwo.negate_exact] using mixed
    exact miss ((force a on).mpr pinC)

theorem rank_stays_large {h : Equations} {s : Finset Nat} {b : Assignment}
    (board : ∀ a, h.Holds a ↔ Pins s b a) (small : s.card ≤ 1)
    {c : Clause Nat} (shape : c.IsExactThreeDistinct) (size : (support c).card = 3)
    (nz : 0 ∉ support c) (live : XORSAT.Satisfiable (make c ++ h)) :
    1 < (select h (make c)).length := by
  apply rank_stays_large_of_free board shape _ nz live
  have split := Finset.card_sdiff_add_card_inter (support c) s
  have count : ((support c) ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  omega

theorem stable_pins {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} {s : Finset Nat} {b : Assignment}
    (board : ∀ a,h.Holds a ↔ Pins s b a) (small : s.card ≤ 1) :
    AffineCoverClosure.Stable (query f).2 h := by
  intro d hd live
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  exact rank_stays_large board small (CoveredPivot.Linear.exact_three linear c hc) (linear.1 c hc).2 (nz c hc) live

theorem pins_live {s : Finset Nat} {b : Assignment} {h : Equations}
    (nz : 0 ∉ s) (board : ∀ a,h.Holds a ↔ Pins s b a) : XORSAT.Satisfiable h := by
  refine ⟨patch s b (fun _ => false),(board _).mpr ?_⟩
  intro v used
  simp [patch_relative nz,used]

private theorem impossible_open {q : Query} {h : Equations}
    (stable : AffineCoverClosure.Stable q.2 (h ++ q.1)) (live : XORSAT.Satisfiable (h ++ q.1)) :
    impossible q h = false := by
  obtain ⟨a,on⟩ := live
  have kept := AffineCoverClosure.close_greatest (h ++ q.1,q.2) (fun _ h => h) stable a on
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,kept⟩
  simp [impossible,yes]

private theorem self_guard {c : Clause Nat} (a : Assignment) :
    (guard [] (make c,make c)).Holds a ↔ (make c).Holds a :=
  ⟨guard_least [] _ _ (fun _ _ h => h.elim id id) a,
    fun hit => guard_holds [] _ a (by simp [AffineSystem.Holds]) (Or.inl hit)⟩

private theorem self_cut_empty {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    (size : (support c).card = 3) (nz : 0 ∉ support c) :
    AffineCoverEnvelope.blockNeg [] (guard [] (make c,make c)) = [] := by
  let h := guard [] (make c,make c)
  let a := patch (support c) (pattern c) (fun _ => false)
  have hc : (make c).Holds a := (make_pins shape _).mpr (fun v hv => by simp [a,patch_relative nz,hv])
  have live := show XORSAT.Satisfiable (make c ++ []) from ⟨a,by simpa using hc⟩
  have board : ∀ a : Assignment, AffineSystem.Holds [] a ↔ Pins ∅ (fun _ => false) a := by
    intro a
    simp [AffineSystem.Holds,Pins]
  have high := rank_stays_large board (by simp) shape size nz live
  have rank : 1 < (select [] h).length := by
    by_contra small
    have pres : AffineRelativeBasis.Presents [] (make c) (select [] h) :=
      fun a ha => (select_exact [] h a ha).trans (self_guard a)
    have le := AffineRelativeBasis.select_minimal [] (make c) (select [] h) live pres
    omega
  change AffineCoverEnvelope.blockNeg [] h = []
  rw [AffineCoverEnvelope.blockNeg]
  cases found : select [] h with
  | nil => simp [found] at rank
  | cons r rest =>
    cases rest with
    | nil => simp [found] at rank
    | cons next tail => rfl

theorem offer_empty {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {p : Pair} (members : p ∈ pairs (query f).2) : offer (query f) p = [] := by
  obtain ⟨left,right⟩ := (mem_pairs _ _).mp members
  obtain ⟨c,hc,ec⟩ := List.mem_map.mp left
  obtain ⟨d,hd,ed⟩ := List.mem_map.mp right
  have ecx := CoveredPivot.Linear.exact_three linear c hc
  have edx := CoveredPivot.Linear.exact_three linear d hd
  have ep : p = (make c,make d) := Prod.ext ec.symm ed.symm
  subst p
  by_cases same : c = d
  · subst d
    have no := self_cut_empty ecx (linear.1 c hc).2 (nz c hc)
    simp [offer,exclude,query,no]
  · have small := linear.2 c hc d hd same
    have board := pair_guard_exact ecx edx (nz c hc) (nz d hd) small
    have narrow : (shared c d).card ≤ 1 := (Finset.card_filter_le _ _).trans small
    have zero : 0 ∉ shared c d := fun ht => nz c hc ((Finset.mem_inter.mp (Finset.mem_filter.mp ht).1).1)
    have stays : AffineCoverClosure.Stable (query f).2 (guard [] (make c,make d) ++ (query f).1) := by
      simpa [query] using stable_pins linear nz board narrow
    have live : XORSAT.Satisfiable (guard [] (make c,make d) ++ (query f).1) := by
      simpa [query] using pins_live zero board
    have no := impossible_open stays live
    unfold offer exclude
    change (if (AffineCoverEnvelope.blockNeg [] (guard [] (make c,make d))).isEmpty then []
      else if impossible (query f) (guard [] (make c,make d)) then _ else []) = []
    simp [no]

theorem learn_empty {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f) :
    learn (query f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e used
  obtain ⟨p,member,he⟩ := List.mem_flatMap.mp used
  exact List.not_mem_nil (offer_empty linear nz member ▸ he)

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear
