import ResidualPhaseProductZoneDecision

namespace CanonicalResidual.ProjectionWidth.ProductPlan

open Cslib.Logic.PL
open Unate (clause_failed)
open ProductZone (Entry Board Counter formula)
open ConsequenceClosure (signedNames signedNames_mem shortWords mem_shortWords)

abbrev Key := Entry × Clause Nat
abbrev Table := List (Key × Option Bool)

instance : DecidableEq Key := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq

def pins (e : Entry) (r : Clause Nat) : Clause Nat :=
  ((signedNames e.1).filter r.contains).dedup

theorem mem_pins {e : Entry} {r : Clause Nat} {l : Literal Nat} :
    l ∈ pins e r ↔ l ∈ r ∧ l.1 ∈ e.1 := by
  rcases l with ⟨v,b⟩
  simp only [pins,List.mem_dedup,List.mem_filter,signedNames_mem,List.contains_iff_mem]
  exact and_comm

theorem pins_canonical (e : Entry) (r s : Clause Nat) :
    pins e r = pins e s ↔
      ∀ l : Literal Nat, l.1 ∈ e.1 → (l ∈ r ↔ l ∈ s) := by
  constructor
  · intro h l live
    have same : l ∈ pins e r ↔ l ∈ pins e s := by rw [h]
    simpa only [mem_pins,live,and_true] using same
  · intro same
    unfold pins
    congr 1
    apply List.filter_congr
    rintro ⟨v,b⟩ hl
    exact Bool.eq_iff_iff.mpr (by
      simpa only [List.contains_iff_mem] using same (v,b) (signedNames_mem.mp hl))

theorem pins_length (e : Entry) (r : Clause Nat) : (pins e r).length ≤ r.length :=
  (List.nodup_dedup _).length_le_of_subset (fun _ h => (mem_pins.mp h).1)

theorem pins_eval (e : Entry) (r : Clause Nat) (a : Nat → Bool) :
    (pins e r).eval a = (ProductZone.localTarget e r).eval a := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [mem_pins,ProductZone.mem_localTarget]

def requests (es : Board) (r : Clause Nat) : List Key :=
  if Unate.consistent r then (ProductZone.affected es r).map (fun e => (e,pins e r)) else []

theorem requests_members {es : Board} {r : Clause Nat} {q : Key} (h : q ∈ requests es r) :
    Unate.consistent r = true ∧ ∃ e ∈ ProductZone.affected es r, (e,pins e r) = q := by
  unfold requests at h
  split at h
  · exact ⟨‹_›,List.mem_map.mp h⟩
  · exact (List.not_mem_nil h).elim

theorem request_mem {es : Board} {r : Clause Nat} (good : Unate.consistent r = true)
    {e : Entry} (he : e ∈ ProductZone.affected es r) : (e,pins e r) ∈ requests es r := by
  rw [requests,ite_eq_left good]
  exact List.mem_map_of_mem he

def schedule (es : Board) (rs : CNF Nat) : List Key := (rs.flatMap (requests es)).dedup

theorem schedule_mem {es : Board} {rs : CNF Nat} {q : Key} :
    q ∈ schedule es rs ↔ ∃ r ∈ rs, q ∈ requests es r := by
  simp only [schedule,List.mem_dedup,List.mem_flatMap]

theorem requests_count (es : Board) (r : Clause Nat) :
    (requests es r).length ≤ (ProductZone.affected es r).length := by
  unfold requests
  split <;> simp

theorem schedule_count (es : Board) (rs : CNF Nat) :
    (schedule es rs).length ≤ (rs.map fun r => (ProductZone.affected es r).length).sum := by
  have sizes (fs : CNF Nat) :
      (fs.flatMap (requests es)).length ≤ (fs.map fun r => (ProductZone.affected es r).length).sum := by
    induction fs with
    | nil => simp
    | cons r tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (requests_count es r) ih
  exact (List.dedup_sublist _).length_le.trans (sizes rs)

theorem schedule_bound {es : Board} {rs : CNF Nat} (h : ∀ r ∈ rs, r.length ≤ 4) :
    (schedule es rs).length ≤ 4 * rs.length := by
  apply (schedule_count es rs).trans
  induction rs with
  | nil => simp
  | cons r tail ih =>
    have here := (ProductZone.affected_count es r).trans (h r List.mem_cons_self)
    have rest := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem schedule_for_entry_bound {es : Board} {rs : CNF Nat}
    (h : ∀ r ∈ rs, r.length ≤ 4) (e : Entry) :
    ((schedule es rs).filter (fun q => q.1 == e)).length ≤
      (shortWords (signedNames e.1) 4).length := by
  let qs := (schedule es rs).filter (fun q => q.1 == e)
  have noDup : qs.Nodup := by
    unfold qs schedule
    exact (List.nodup_dedup _).filter _
  have subset : qs ⊆ (shortWords (signedNames e.1) 4).map (fun s => (e,s)) := by
    intro q hq
    obtain ⟨inSchedule,same⟩ := List.mem_filter.mp hq
    obtain ⟨r,hr,hq⟩ := schedule_mem.mp inSchedule
    obtain ⟨_,t,_,rfl⟩ := requests_members hq
    have eq : t = e := beq_iff_eq.mp same
    subst e
    have inside : pins t r ⊆ signedNames t.1 := by
      rintro ⟨v,b⟩ hv
      exact signedNames_mem.mpr (mem_pins.mp hv).2
    exact List.mem_map_of_mem (mem_shortWords.mpr ⟨(pins_length t r).trans (h r hr),inside⟩)
  simpa only [List.length_map] using noDup.length_le_of_subset subset

theorem alphabet_count (ls : Clause Nat) :
    (shortWords ls 4).length = 1 + ls.length + ls.length^2 + ls.length^3 + ls.length^4 := by
  rw [ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ,
    ConsequenceClosure.length_shortWords_succ,ConsequenceClosure.length_shortWords_succ]
  simp only [shortWords,List.length_singleton]
  ring

def trial (q : Key) : Option Bool := SharedProduct.probe (q.1.2,q.2)

def solveKeys (qs : List Key) : Table := qs.map fun q => (q,trial q)

theorem solveKeys_count (qs : List Key) : (solveKeys qs).length = qs.length := by
  simp only [solveKeys,List.length_map]

def subsetCheck (r s : Clause Nat) : Bool := r.all s.contains

theorem subsetCheck_exact (r s : Clause Nat) : subsetCheck r s = true ↔ r ⊆ s := by
  simp only [subsetCheck,List.all_eq_true,List.contains_iff_mem]
  rfl

def coversYes (q : Key) (x : Key × Option Bool) : Bool :=
  x.1.1 == q.1 && x.2 == some true && subsetCheck x.1.2 q.2

def coversNo (q : Key) (x : Key × Option Bool) : Bool :=
  x.1.1 == q.1 && x.2 == some false && subsetCheck q.2 x.1.2

def reuse (t : Table) (q : Key) : Option Bool :=
  if t.any (coversYes q) then some true else if t.any (coversNo q) then some false else none

def Certified (t : Table) : Prop :=
  ∀ q b, (q,some b) ∈ t → (b = true ↔ ¬ Counter (formula q.1) q.2)

theorem counter_subset {f : CNF Nat} {r s : Clause Nat} (h : r ⊆ s) :
    Counter f s → Counter f r := by
  rintro ⟨a,ha,bad⟩
  exact ⟨a,ha,clause_failed.mpr (fun l hl => clause_failed.mp bad l (h hl))⟩

theorem solveKeys_correct {qs : List Key} (h : ∀ q ∈ qs, ∀ r ∈ q.1.2.1, r.length ≤ 2) :
    Certified (solveKeys qs) := by
  intro q b found
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (show (q,some b) ∈ qs.map (fun q => (q,trial q)) from found)
  have same : x = q := congrArg Prod.fst eq
  subst x
  have trialHit : trial q = some b := congrArg Prod.snd eq
  exact (SharedProduct.probe_exact (h q hx) trialHit).trans ProductZone.not_counter.symm

private theorem yes_sound {t : Table} (ok : Certified t) {q : Key}
    (hit : t.any (coversYes q) = true) : ¬ Counter (formula q.1) q.2 := by
  obtain ⟨⟨⟨e,r⟩,b⟩,he,flags⟩ := List.any_eq_true.mp hit
  simp only [coversYes,Bool.and_eq_true,beq_iff_eq,subsetCheck_exact] at flags
  rcases flags with ⟨⟨rfl,rfl⟩,inc⟩
  exact fun bad => (ok _ true he).mp rfl (counter_subset inc bad)

private theorem no_sound {t : Table} (ok : Certified t) {q : Key}
    (hit : t.any (coversNo q) = true) : Counter (formula q.1) q.2 := by
  classical
  obtain ⟨⟨⟨e,r⟩,b⟩,he,flags⟩ := List.any_eq_true.mp hit
  simp only [coversNo,Bool.and_eq_true,beq_iff_eq,subsetCheck_exact] at flags
  rcases flags with ⟨⟨rfl,rfl⟩,inc⟩
  apply counter_subset inc
  by_contra no
  exact Bool.false_ne_true ((ok _ false he).mpr no)

theorem reuse_correct {t : Table} (ok : Certified t) {q : Key} {b : Bool}
    (done : reuse t q = some b) : b = true ↔ ¬ Counter (formula q.1) q.2 := by
  unfold reuse at done
  split at done
  · rename_i hit
    cases Option.some.inj done
    exact ⟨fun _ => yes_sound ok hit,fun _ => rfl⟩
  · split at done
    · rename_i hit
      cases Option.some.inj done
      exact ⟨fun wrong => (Bool.false_ne_true wrong).elim,fun no => (no (no_sound ok hit)).elim⟩
    · contradiction

theorem reuse_yes {t : Table} {e : Entry} {r s : Clause Nat}
    (hit : ((e,r),some true) ∈ t) (sub : r ⊆ s) : reuse t (e,s) = some true := by
  have uses : t.any (coversYes (e,s)) = true :=
    List.any_eq_true.mpr ⟨_,hit,by simp [coversYes,(subsetCheck_exact _ _).mpr sub]⟩
  rw [reuse,ite_eq_left uses]

theorem reuse_no {t : Table} (ok : Certified t) {e : Entry} {r s : Clause Nat}
    (hit : ((e,s),some false) ∈ t) (sub : r ⊆ s) : reuse t (e,r) = some false := by
  have uses : t.any (coversNo (e,r)) = true :=
    List.any_eq_true.mpr ⟨_,hit,by simp [coversNo,(subsetCheck_exact _ _).mpr sub]⟩
  have no : ¬ t.any (coversYes (e,r)) = true := fun yes => yes_sound ok yes (no_sound ok uses)
  rw [reuse,ite_eq_right no,ite_eq_left uses]

theorem mem_solveKeys {qs : List Key} {q : Key} (h : q ∈ qs) {b : Bool}
    (done : trial q = some b) : (q,some b) ∈ solveKeys qs :=
  List.mem_map.mpr ⟨q,h,by simp [done]⟩

theorem reuse_keeps_trial {qs : List Key} (ok : Certified (solveKeys qs)) {q : Key} (h : q ∈ qs)
    {b : Bool} (done : trial q = some b) : reuse (solveKeys qs) q = some b := by
  rcases q with ⟨e,r⟩
  cases b
  · exact reuse_no ok (mem_solveKeys h done) (fun _ h => h)
  · exact reuse_yes (mem_solveKeys h done) (fun _ h => h)

end CanonicalResidual.ProjectionWidth.ProductPlan

#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.pins_canonical
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.schedule_bound
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.schedule_for_entry_bound
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.reuse_correct
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.reuse_keeps_trial
