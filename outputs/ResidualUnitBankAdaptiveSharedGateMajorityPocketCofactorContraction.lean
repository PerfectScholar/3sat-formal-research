import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorPromiseNative
import ResidualBoundedPivotNative

/-! Simultaneously eliminate private binary-to-ternary links. The last
literal of the binary row and first literal of the ternary row identify
the same unique owner, so the pairs never compete for a row. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit)

set_option maxHeartbeats 880000

abbrev Link := Lit × Lit × Lit × Lit

def start (e : Link) : Clause Nat := [e.2.1,e.1]
def finish (e : Link) : Clause Nat := [e.1.negate,e.2.2.1,e.2.2.2]
def merged (e : Link) : Clause Nat := [e.2.1,e.2.2.1,e.2.2.2]
def name (e : Link) : Nat := e.1.1

def parse (v : Nat) : Clause Nat → Clause Nat → Option Link
  | [a,w], [z,b,c] =>
    if w.1 == v && z == w.negate && a.1 != v && b.1 != v && c.1 != v then some (w,a,b,c) else none
  | _, _ => none

theorem parse_exact (v : Nat) (p n : Clause Nat) (e : Link) : parse v p n = some e ↔
    p = start e ∧ n = finish e ∧ name e = v ∧ ∀ l ∈ merged e,l.1 ≠ v := by
  constructor
  · intro hit
    rcases p with _ | ⟨a,_ | ⟨w,_ | ⟨u,us⟩⟩⟩ <;> simp [parse] at hit
    rcases n with _ | ⟨z,_ | ⟨b,_ | ⟨c,_ | ⟨t,ts⟩⟩⟩⟩ <;> simp at hit
    obtain ⟨⟨⟨⟨⟨hv,hz⟩,ha⟩,hb⟩,hc⟩,rfl⟩ := hit
    subst z
    exact ⟨rfl,rfl,hv,by simp [merged,ha,hb,hc]⟩
  · rintro ⟨rfl,rfl,rfl,off⟩
    simpa [parse,start,finish,merged,name] using off

def identify (f : CNF Nat) (v : Nat) : Option Link :=
  match BoundedPivot.localRows (f,v) with
  | [a,b] => (parse v a b).orElse (fun _ => parse v b a)
  | _ => none

def catalog (f : CNF Nat) : List Link := f.distinctVars.filterMap (identify f)
def names (f : CNF Nat) : List Nat := (catalog f).map name

private theorem local_iff {f : CNF Nat} {r : Clause Nat} {v : Nat} : r ∈ BoundedPivot.localRows (f,v) ↔
    r ∈ f ∧ ∃ l ∈ r,l.1 = v := by
  simp [BoundedPivot.localRows,BoundedPivot.endpoints,PairProjection.localRows,PairProjection.touches,List.any_eq_true]

theorem identify_exact (f : CNF Nat) (v : Nat) (e : Link) : identify f v = some e ↔
    (BoundedPivot.localRows (f,v) = [start e,finish e] ∨
      BoundedPivot.localRows (f,v) = [finish e,start e]) ∧ name e = v ∧ ∀ l ∈ merged e,l.1 ≠ v := by
  constructor
  · intro hit
    unfold identify at hit
    split at hit
    · rename_i p n order
      cases answer : parse v p n with
      | some q =>
        have same : q = e := by simpa [answer] using hit
        subst q
        obtain ⟨rfl,rfl,hv,away⟩ := (parse_exact ..).mp answer
        exact ⟨.inl order,hv,away⟩
      | none =>
        have good : parse v n p = some e := by simpa [answer] using hit
        obtain ⟨rfl,rfl,hv,away⟩ := (parse_exact ..).mp good
        exact ⟨.inr order,hv,away⟩
    · contradiction
  · rintro ⟨ord,hv,away⟩
    have direct : parse v (start e) (finish e) = some e := (parse_exact ..).mpr ⟨rfl,rfl,hv,away⟩
    rcases ord with first | second
    · simp [identify,first,direct]
    · have reverse : parse v (finish e) (start e) = none := by simp [parse,finish]
      simp [identify,second,direct,reverse]

theorem catalog_exact (f : CNF Nat) (e : Link) : e ∈ catalog f ↔ identify f (name e) = some e := by
  constructor
  · intro used
    obtain ⟨v,_,hit⟩ := List.mem_filterMap.mp used
    rwa [(identify_exact ..).mp hit |>.2.1]
  · intro hit
    have both := (identify_exact ..).mp hit |>.1
    have started : start e ∈ BoundedPivot.localRows (f,name e) := by rcases both with h | h <;> simp [h]
    have l : e.1 ∈ start e := by simp [start]
    have inVars := CNF.mem_vars.mpr ⟨_,(local_iff.mp started).1,e.1.2,l⟩
    exact List.mem_filterMap.mpr ⟨name e,CNF.mem_distinctVars.mpr inVars,hit⟩

theorem catalog_rows {f : CNF Nat} {e : Link} (used : e ∈ catalog f) : start e ∈ f ∧ finish e ∈ f := by
  have order := (identify_exact ..).mp ((catalog_exact ..).mp used) |>.1
  have left : start e ∈ BoundedPivot.localRows (f,name e) := by rcases order with h | h <;> simp [h]
  have right : finish e ∈ BoundedPivot.localRows (f,name e) := by rcases order with h | h <;> simp [h]
  exact ⟨(local_iff.mp left).1,(local_iff.mp right).1⟩

private theorem row_owned {f : CNF Nat} {e : Link} (used : e ∈ catalog f) {r : Clause Nat}
    (listed : r ∈ f) {l : Lit} (inRow : l ∈ r) (hit : l.1 = name e) : r = start e ∨ r = finish e := by
  have h := local_iff.mpr ⟨listed,l,inRow,hit⟩
  rcases (identify_exact ..).mp ((catalog_exact ..).mp used) |>.1 with first | second
  · simpa [first] using h
  · simpa [second,or_comm] using h

theorem merged_avoids_names {f : CNF Nat} {e : Link} (used : e ∈ catalog f) {l : Lit} (inside : l ∈ merged e) :
    l.1 ∉ names f := by
  intro selected
  obtain ⟨q,hq,he⟩ := List.mem_map.mp selected
  have headTail : l ∈ start e ∨ l ∈ finish e := by
    simp only [merged,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl <;> simp [start,finish]
  have samePivot : name e = name q := by
    rcases headTail with head | tail
    · rcases row_owned hq (catalog_rows used).1 head he.symm with eq | eq
      · exact congrArg (fun r : Clause Nat => (r.getD 1 (0,false)).1) eq
      · have h := congrArg List.length eq
        simp [start,finish] at h
    · rcases row_owned hq (catalog_rows used).2 tail he.symm with eq | eq
      · have h := congrArg List.length eq
        simp [start,finish] at h
      · exact congrArg (fun r : Clause Nat => (r.getD 0 (0,false)).1) eq
  exact ((identify_exact ..).mp ((catalog_exact ..).mp used)).2.2 l inside (he.symm.trans samePivot.symm)

def mentions (vs : List Nat) (r : Clause Nat) : Bool := r.any fun l => vs.contains l.1
def retained (f : CNF Nat) : CNF Nat := f.filter fun r => !mentions (names f) r

def project (f : CNF Nat) : CNF Nat :=
  let links := catalog f
  f.filter (fun r => !mentions (links.map name) r) ++ links.map merged

private theorem retained_avoids {f : CNF Nat} {r : Clause Nat} (used : r ∈ retained f) {l : Lit} (hl : l ∈ r) :
    l.1 ∉ names f := by
  intro hit
  have yes : mentions (names f) r = true := List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr hit⟩
  simpa [yes] using (List.mem_filter.mp used).2

private theorem same_lit {a b : Nat → Bool} {r : Clause Nat} (same : ∀ l ∈ r,b l.1 = a l.1) : r.eval b = r.eval a := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun hl => by rw [same l hl]

private theorem resolve_sound (e : Link) (a : Nat → Bool) (left : (start e).eval a = true)
    (right : (finish e).eval a = true) : (merged e).eval a = true := by
  obtain ⟨⟨v,s⟩,x,y,z⟩ := e
  cases hs : a v <;> cases s <;>
    simp [start,finish,merged,Literal.eval,Clause.eval_cons,Std.Sat.Literal.negate,hs] at left right ⊢ <;> tauto

private def choose (e : Link) (a : Nat → Bool) : Bool := if e.2.1.eval a then !e.1.2 else e.1.2

private def liftModel (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  (identify f v).elim (a v) (fun e => choose e a)

private theorem lift_agrees (f : CNF Nat) (a : Nat → Bool) {v : Nat} (off : v ∉ names f) :
    liftModel f a v = a v := by
  unfold liftModel
  cases seen : identify f v with
  | none => rfl
  | some e =>
    have eq := (identify_exact ..).mp seen |>.2.1
    have listed := (catalog_exact ..).mpr (eq.symm ▸ seen)
    exact (off (List.mem_map.mpr ⟨e,listed,eq⟩)).elim

private theorem lift_valid {f : CNF Nat} {e : Link} (used : e ∈ catalog f) (a : Nat → Bool)
    (mergeGood : (merged e).eval a = true) :
    (start e).eval (liftModel f a) = true ∧ (finish e).eval (liftModel f a) = true := by
  have yes := (catalog_exact ..).mp used
  have w : liftModel f a (name e) = choose e a := by simp [liftModel,yes]
  have l₀ := lift_agrees f a (merged_avoids_names used (l := e.2.1) (by simp [merged]))
  have l₁ := lift_agrees f a (merged_avoids_names used (l := e.2.2.1) (by simp [merged]))
  have l₂ := lift_agrees f a (merged_avoids_names used (l := e.2.2.2) (by simp [merged]))
  obtain ⟨⟨v,s⟩,x,y,z⟩ := e
  change liftModel f a v = _ at w
  cases h : x.eval a <;> cases s <;>
    simp [start,finish,merged,choose,Clause.eval_cons,Literal.eval,Std.Sat.Literal.negate,w,l₀,l₁,l₂] at h mergeGood ⊢ <;> tauto

theorem project_exact (f : CNF Nat) (a : Nat → Bool) : (project f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ names f,b v = a v) ∧ f.eval b = true := by
  constructor
  · intro good
    refine ⟨liftModel f a,fun _ off => lift_agrees f a off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    have checked := (CNF.eval_eq_true_iff ..).mp good
    cases hit : mentions (names f) r
    · have on : r ∈ retained f := List.mem_filter.mpr ⟨used,by simp [hit]⟩
      rw [same_lit (fun _ hr => lift_agrees f a (retained_avoids on hr))]
      exact checked r (List.mem_append_left _ on)
    · obtain ⟨l,hl,active⟩ := List.any_eq_true.mp hit
      obtain ⟨e,he,hv⟩ := List.mem_map.mp (List.contains_iff_mem.mp active)
      have joint := checked _ (List.mem_append_right _ (List.mem_map_of_mem he))
      obtain ⟨left,right⟩ := lift_valid he a joint
      rcases row_owned he used hl hv.symm with rfl | rfl
      · exact left
      · exact right
  · rintro ⟨b,agrees,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have accepts := (CNF.eval_eq_true_iff ..).mp model
    change r ∈ retained f ++ (catalog f).map merged at used
    rcases List.mem_append.mp used with old | added
    · rw [← same_lit (fun _ hr => agrees _ (retained_avoids old hr))]
      exact accepts r (List.mem_filter.mp old).1
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp added
      rw [← same_lit (fun _ hr => agrees _ (merged_avoids_names he hr))]
      exact resolve_sound e b (accepts _ (catalog_rows he).1) (accepts _ (catalog_rows he).2)

theorem project_sat (f : CNF Nat) : (project f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,good⟩ := (project_exact f a).mp ok
    exact ⟨b,good⟩
  · rintro ⟨b,good⟩
    exact ⟨b,(project_exact f b).mpr ⟨b,fun _ _ => rfl,good⟩⟩

def answer (p : CNF Nat × Pair) : Option Bool := PairCofactor.run (project (cofactor p.1 p.2))

theorem answer_exact {p : CNF Nat × Pair} {b : Bool} (found : answer p = some b) :
    b = true ↔ (cofactor p.1 p.2).Satisfiable :=
  (PairCofactor.run_exact found).trans (project_sat _)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Contraction
