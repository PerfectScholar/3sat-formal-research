import ResidualColourPaletteBoundaryGateWitnessLatentNative

/-! Generate a bounded-width intermediate from one incompatible pair of
witnesses. The intermediate becomes a Horn node, without adding a unit
assumption for it. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1350000

abbrev ClausePair := Clause Nat × Clause Nat
abbrev Pins := Lit × Lit
abbrev PairQuery := Oracle × ClausePair
abbrev Candidate := PairQuery × Pins

def removeLiteral (q : Clause Nat × Lit) : Clause Nat := q.1.filter fun l => l != q.2

def resolvent (q : ClausePair × Pins) : Clause Nat :=
  (removeLiteral (q.1.1,q.2.1) ++ removeLiteral (q.1.2,q.2.2)).dedup

def conflict (p : Oracle × Pins) : Bool := precedes p.1 p.2.1 p.2.2.negate

def emit (q : Candidate) : CNF Nat :=
  if conflict (q.1.1,q.2) then
    let r := resolvent (q.1.2,q.2)
    if r.length ≤ 3 then [r] else []
  else []

def forLeft (q : PairQuery × Lit) : CNF Nat :=
  q.1.2.2.flatMap fun m => emit (q.1,q.2,m)

def forPair (p : PairQuery) : CNF Nat :=
  p.2.1.flatMap fun l => forLeft (p,l)

def forRow (p : (Oracle × CNF Nat) × Clause Nat) : CNF Nat :=
  p.1.2.flatMap fun v => forPair (p.1.1,p.2,v)

def learn (p : Oracle × CNF Nat) : CNF Nat :=
  (p.2.flatMap fun u => forRow (p,u)).dedup

def catalog (p : Oracle × CNF Nat) : CNF Nat := p.2 ++ learn p

theorem mem_resolvent {u v : Clause Nat} {l m x : Lit} :
    x ∈ resolvent ((u,v),l,m) ↔ (x ∈ u ∧ x ≠ l) ∨ (x ∈ v ∧ x ≠ m) := by
  simp [resolvent,removeLiteral]

theorem resolvent_exact {b : CNF Nat} (thin : Binary b) {u v : Clause Nat} {l m : Lit}
    (clash : conflict (build b,l,m) = true) :
    BinarySubclause.Entails (b ++ [u,v]) (resolvent ((u,v),l,m)) := by
  intro a model
  obtain ⟨base,left,right⟩ : b.eval a = true ∧ u.eval a = true ∧ v.eval a = true := by
    simpa [CNF.eval_append,CNF.eval_cons,Bool.and_eq_true] using model
  obtain ⟨p,hp,ap⟩ := (Clause.eval_eq_true_iff ..).mp left
  obtain ⟨q,hq,aq⟩ := (Clause.eval_eq_true_iff ..).mp right
  by_cases first : p = l
  · subst p
    by_cases second : q = m
    · subst q
      have clash' : precedes (build b) l m.negate = true := clash
      have neg := (BinaryClauseMinimum.table_exact thin l m.negate).mp clash' a base ap
      have opposite : a m.1 = !m.2 := neg
      rw [aq] at opposite
      have impossible (bit : Bool) : bit ≠ !bit := by cases bit <;> decide
      exact (impossible _ opposite).elim
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨q,mem_resolvent.mpr (.inr ⟨hq,second⟩),aq⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨p,mem_resolvent.mpr (.inl ⟨hp,first⟩),ap⟩

private theorem emit_mem {q : Candidate} {r : Clause Nat} :
    r ∈ emit q ↔ conflict (q.1.1,q.2) = true ∧
      (resolvent (q.1.2,q.2)).length ≤ 3 ∧ r = resolvent (q.1.2,q.2) := by
  by_cases h : conflict (q.1.1,q.2) = true <;>
    by_cases width : (resolvent (q.1.2,q.2)).length ≤ 3 <;>
    simp [emit,h,width]

theorem learn_iff {p : Oracle × CNF Nat} {r : Clause Nat} :
    r ∈ learn p ↔
      ∃ u ∈ p.2, ∃ v ∈ p.2, ∃ l ∈ u, ∃ m ∈ v, conflict (p.1,l,m) = true ∧
        r.length ≤ 3 ∧ r = resolvent ((u,v),l,m) := by
  simp only [learn,forRow,forPair,forLeft,List.mem_dedup,List.mem_flatMap,emit_mem]
  constructor
  · rintro ⟨u,hu,v,hv,l,hl,m,hm,h,width,rfl⟩
    exact ⟨u,hu,v,hv,l,hl,m,hm,h,width,rfl⟩
  · rintro ⟨u,hu,v,hv,l,hl,m,hm,h,width,rfl⟩
    exact ⟨u,hu,v,hv,l,hl,m,hm,h,width,rfl⟩

theorem learn_width {p : Oracle × CNF Nat} {r : Clause Nat} (mem : r ∈ learn p) : r.length ≤ 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,width,_⟩ := learn_iff.mp mem
  exact width

theorem learn_entailed {b rs : CNF Nat} (thin : Binary b) {r : Clause Nat} (mem : r ∈ learn (build b,rs)) :
    BinarySubclause.Entails (b ++ rs) r := by
  obtain ⟨u,hu,v,hv,l,hl,m,hm,edge,_,rfl⟩ := learn_iff.mp mem
  intro a model
  obtain ⟨base,body⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
  have hLeft := (CNF.eval_eq_true_iff ..).mp body u hu
  have hRight := (CNF.eval_eq_true_iff ..).mp body v hv
  exact resolvent_exact thin edge a (by simp [CNF.eval_append,CNF.eval_cons,base,hLeft,hRight])

theorem learn_false {p : Oracle × CNF Nat} {a : Nat → Bool}
    (off : ∀ r ∈ p.2,r.eval a = false) {d : Clause Nat} (mem : d ∈ learn p) : d.eval a = false := by
  obtain ⟨u,hu,v,hv,l,hl,m,hm,edge,width,rfl⟩ := learn_iff.mp mem
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨q,hq,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
  rcases mem_resolvent.mp hq with ⟨same,_⟩ | ⟨same,_⟩
  · exact Bool.false_ne_true ((off u hu).symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨q,same,value⟩))
  · exact Bool.false_ne_true ((off v hv).symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨q,same,value⟩))

theorem catalog_prefix (p : Oracle × CNF Nat) : p.2.zipIdx ⊆ (catalog p).zipIdx := by
  intro r hr
  unfold catalog
  rw [List.zipIdx_append]
  exact List.mem_append_left _ hr

theorem catalog_false {p : Oracle × CNF Nat} {a : Nat → Bool}
    (off : ∀ r ∈ p.2,r.eval a = false) {d : Clause Nat} (mem : d ∈ catalog p) : d.eval a = false := by
  rcases List.mem_append.mp mem with old | new
  · exact off d old
  · exact learn_false off new

private theorem flatMap_budget {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (localBound : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * k) k]
    exact Nat.add_le_add (localBound x List.mem_cons_self)
      (ih (fun r hr => localBound r (List.mem_cons_of_mem _ hr)))

private theorem emit_count (q : Candidate) : (emit q).length ≤ 1 := by
  unfold emit
  split
  · dsimp only
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem forPair_count (q : PairQuery) : (forPair q).length ≤ q.2.1.length * q.2.2.length := by
  apply flatMap_budget
  intro l hl
  simpa only [forLeft,Nat.mul_one] using
    flatMap_budget q.2.2 (fun m => emit (q,l,m)) 1 (fun m _ => emit_count _)

theorem learn_count {p : Oracle × CNF Nat} (short : ∀ r ∈ p.2,r.length ≤ 3) :
    (learn p).length ≤ p.2.length * p.2.length * 9 := by
  have scan : (p.2.flatMap fun u => forRow (p,u)).length ≤ p.2.length * (p.2.length * 9) := by
    apply flatMap_budget
    intro u hu
    apply flatMap_budget
    intro v hv
    exact (forPair_count _).trans (Nat.mul_le_mul (short u hu) (short v hv))
  rw [Nat.mul_assoc]
  exact (List.dedup_sublist _).length_le.trans scan

theorem horn_models_iff {o : Oracle} {rows : Indexed} (a : Nat → Bool) :
    (rules (o,rows)).eval a = true ↔
      ∀ u ∈ rows, ∀ v ∈ rows, ∀ w ∈ rows,
        entailsTwo (o,u.1,v.1,w.1) = true → a u.2 = true → a v.2 = true → a w.2 = true := by
  constructor
  · intro allowed u hu v hv w hw edge left right
    have h := (CNF.eval_eq_true_iff ..).mp allowed _
      (rule_mem (p := (o,rows)) hu hv hw edge)
    simpa [implication,Clause.eval_cons,Literal.eval,left,right] using h
  · intro closed
    apply (CNF.eval_eq_true_iff ..).mpr
    intro d hd
    obtain ⟨w,hw,fromTarget⟩ := List.mem_flatMap.mp hd
    obtain ⟨u,hu,fromSource⟩ := List.mem_flatMap.mp fromTarget
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp fromSource
    obtain ⟨oldU,originU,rfl⟩ := List.mem_map.mp hu
    obtain ⟨oldV,originV,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    by_cases left : a oldU.2 = true
    · by_cases right : a oldV.2 = true
      · have on := closed oldU originU oldV originV w hw (List.mem_filter.mp hv).2 left right
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(w.2,true),by simp [implication],on⟩
      · exact (Clause.eval_eq_true_iff ..).mpr
          ⟨(oldV.2,false),by simp [implication],Bool.eq_false_iff.mpr right⟩
    · exact (Clause.eval_eq_true_iff ..).mpr
        ⟨(oldU.2,false),List.mem_cons_self,Bool.eq_false_iff.mpr left⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated