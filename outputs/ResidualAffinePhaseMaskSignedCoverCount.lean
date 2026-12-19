import ResidualAffinePhaseMaskSignedCoverStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineRows (Equations encSystem)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered worlds mem_worlds extend deny)
open DenialRank (covered_append)

abbrev encEntry := encPair encSystem encIntBin
abbrev encTable := encList encEntry

def clip (cap : Nat) (ts : Table) : Option Table :=
  if (encTable ts).length ≤ cap then some ts else none

def carry (cap : Nat) (old : Option Table) (c : Row) : Option Table :=
  old.bind fun ts => clip cap (step ts c)

@[simp] private theorem fold_none (cap : Nat) (xs : CNF Nat) :
    xs.foldl (carry cap) none = none := by
  induction xs with
  | nil => rfl
  | cons c cs ih => exact ih

def bounded (cap : Nat) (q : Query) : Option Table :=
  q.2.foldl (carry cap) (clip cap (start q.1))

theorem bounded_fold (cap : Nat) (ts : Table) (f : CNF Nat) :
    f.foldl (carry cap) (clip cap ts) = some (f.foldl step ts) ↔
      ∀ p : CNF Nat, p.IsPrefix f → (encTable (p.foldl step ts)).length ≤ cap := by
  induction f generalizing ts with
  | nil =>
    simp only [List.foldl_nil,clip,List.prefix_nil,forall_eq]
    split <;> simp_all
  | cons c cs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    by_cases h : (encTable ts).length ≤ cap
    · rw [show carry cap (clip cap ts) c = clip cap (step ts c) by simp [carry,clip,h],ih]
      constructor
      · intro good p prefixP
        cases p with
        | nil => exact h
        | cons v ps =>
          obtain ⟨rfl,below⟩ := List.cons_prefix_cons.mp prefixP
          exact good ps below
      · intro good p prefixP
        exact good (c::p) (List.cons_prefix_cons.mpr ⟨rfl,prefixP⟩)
    · rw [show carry cap (clip cap ts) c = none by simp [clip,h,carry],fold_none]
      simp only [reduceCtorEq,false_iff]
      exact fun good => h (good [] List.nil_prefix)

theorem bounded_exact {cap : Nat} {q : Query} {out : Table} (h : bounded cap q = some out) :
    out = run q.1 q.2 := by
  have replay (ts : Table) (f : CNF Nat) (r : Table) :
      f.foldl (carry cap) (clip cap ts) = some r → r = f.foldl step ts := by
    induction f generalizing ts r with
    | nil => simp [clip,eq_comm]
    | cons c cs ih =>
      by_cases hts : (encTable ts).length ≤ cap
      · rw [List.foldl_cons,List.foldl_cons,show carry cap (clip cap ts) c = clip cap (step ts c) by simp [carry,clip,hts]]
        exact ih (step ts c) r
      · have ec : carry cap (clip cap ts) c = none := by simp [clip,hts,carry]
        simp only [List.foldl_cons,ec,fold_none,reduceCtorEq,false_implies]
  exact replay (start q.1) q.2 out h

theorem bounded_returns {cap : Nat} {q : Query} :
    bounded cap q = some (run q.1 q.2) ↔
      ∀ p : CNF Nat, p.IsPrefix q.2 → (encTable (run q.1 p)).length ≤ cap :=
  bounded_fold cap _ _

def sizeBudget (ts : Table) : Nat := (ts.flatMap Prod.fst).length

def weighted (p : Nat × Entry) : Int :=
  p.2.2 * SmallCoverage.mass p.1 ([],p.2.1)

def total (ts : Table) : Int := (ts.map (fun t => weighted (sizeBudget ts,t))).sum

private theorem term_size {ts : Table} {t : Entry} (hit : t ∈ ts) : t.1.length ≤ sizeBudget ts := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hit
  simp [sizeBudget]
  omega

private theorem terms_scope {s : Finset Nat} {ts : Table} {f : CNF Nat}
    (has : ∀ t ∈ ts, Covered s t.1) (rows : ∀ c ∈ f, Covered s (deny c)) :
    ∀ t ∈ f.foldl step ts, Covered s t.1 := by
  induction f generalizing ts with
  | nil => exact has
  | cons c cs ih =>
    apply ih ?_ (fun r hr => rows r (List.mem_cons_of_mem _ hr))
    intro t ht
    obtain ⟨F,used,eq⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    obtain ⟨key,hkey,rfl⟩ := List.mem_map.mp ((List.eraseDupsBy_sublist _).subset used)
    rw [← eq]
    rcases List.mem_append.mp hkey with keep | add
    · exact has key keep
    · obtain ⟨old,hold,rfl⟩ := List.mem_map.mp (List.mem_filter.mp add).1
      exact covered_append (rows c List.mem_cons_self) (has old hold)

open scoped BigOperators

private theorem indicator_sum (s : Finset Nat) (F : Equations) :
    ∑ a : Bits s, indicator F (extend s a) = ((worlds s F).card : Int) := by
  classical
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one,indicator,← mem_worlds]
  rw [← Finset.sum_filter]
  simp

theorem total_exact {s : Finset Nat} {ts : Table} (scope : ∀ t ∈ ts, Covered s t.1) :
    total ts * ((worlds s []).card : Int) =
      (2 : Int)^sizeBudget ts * ∑ a : Bits s, value (extend s a) ts := by
  classical
  let k := sizeBudget ts
  have aux (ps : Table) (part : ps ⊆ ts) :
      (ps.map (fun t => weighted (k,t))).sum * ((worlds s []).card : Int) =
        (2 : Int)^k * ∑ a : Bits s, value (extend s a) ps := by
    induction ps with
    | nil => simp [value]
    | cons t ps ih =>
      have used := part List.mem_cons_self
      have h := SmallCoverage.mass_exact (F := []) (by simp [Covered]) (scope t used) (term_size used)
      have cast :
          (SmallCoverage.mass k ([],t.1) : Int) * ((worlds s []).card : Int) =
            (2 : Int)^k * ((worlds s t.1).card : Int) := by exact_mod_cast (by simpa using h)
      have sum : (∑ a : Bits s, indicator t.1 (extend s a) * t.2) =
          ((worlds s t.1).card : Int) * t.2 := by rw [← Finset.sum_mul,indicator_sum]
      have values (a : Bits s) : value (extend s a) (t::ps) =
          indicator t.1 (extend s a) * t.2 + value (extend s a) ps := rfl
      rw [List.map_cons,List.sum_cons,add_mul,ih (fun r hr => part (List.mem_cons_of_mem _ hr))]
      simp_rw [values]
      rw [Finset.sum_add_distrib,sum,mul_add]
      have top : weighted (k,t) * ((worlds s []).card : Int) =
          (2 : Int)^k * (((worlds s t.1).card : Int) * t.2) := by
        unfold weighted
        rw [mul_assoc,cast]
        ring
      rw [top]
  exact aux ts (fun _ h => h)

theorem run_total_zero (q : Query) : total (run q.1 q.2) = 0 ↔ ¬ AffineClauseVolume.Satisfiable q := by
  classical
  let e : AffineRows.Eqn := ⟨[],false⟩
  let s := (XORSAT.labels (e::q.1 ++ q.2.flatMap deny)).toFinset
  obtain ⟨base,_,seen⟩ := DenialRank.scope q.1 q.2 e
  have startScope (t : Entry) (used : t ∈ start q.1) : Covered s t.1 := by
    obtain rfl := List.mem_singleton.mp used
    exact base
  have law := total_exact (terms_scope startScope seen)
  change total (run q.1 q.2) * ((worlds s []).card : Int) =
    (2 : Int)^sizeBudget (run q.1 q.2) * ∑ a : Bits s, value (extend s a) (run q.1 q.2) at law
  let models : Finset (Bits s) := Finset.univ.filter fun a => q.1.Holds (extend s a) ∧ q.2.eval (extend s a) = true
  have counted : ∑ a : Bits s, value (extend s a) (run q.1 q.2) = (models.card : Int) := by
    simp_rw [run_value,indicator]
    simp only [models,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all
  rw [counted] at law
  have root : ((worlds s []).card : Int) ≠ 0 := by
    have p : 0 < (worlds s []).card := Finset.card_pos.mpr ⟨fun _ => false,by simp [mem_worlds,AffineSystem.Holds]⟩
    exact_mod_cast p.ne'
  have power : (2 : Int)^sizeBudget (run q.1 q.2) ≠ 0 := pow_ne_zero _ (by decide)
  have zero : total (run q.1 q.2) = 0 ↔ models.card = 0 := by
    constructor
    · intro h
      rw [h,zero_mul] at law
      exact_mod_cast ((mul_eq_zero.mp law.symm).resolve_left power)
    · intro h
      simp only [h,Nat.cast_zero,mul_zero] at law
      exact (mul_eq_zero.mp law).resolve_right root
  rw [zero,Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨extend s a,(Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a,on,ok⟩
    refine ⟨fun v : ↥s => a v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · exact mem_worlds.mp ((DenialRank.read_world base a).mpr on)
    · rwa [SmallCoverage.scope_eval seen]

def decideBounded (cap : Nat) (q : Query) : Option Bool :=
  (bounded cap q).map fun ts => decide (total ts ≠ 0)

theorem decideBounded_exact {cap : Nat} {q : Query} {b : Bool} (h : decideBounded cap q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  unfold decideBounded at h
  obtain ⟨out,hit,eq⟩ := Option.map_eq_some_iff.mp h
  change decide (total out ≠ 0) = b at eq
  rw [← eq,bounded_exact hit,decide_eq_true_eq]
  exact (not_congr (run_total_zero q)).trans not_not

theorem target_coverage {cap : Nat} {F : Equations} {c : Row} {f : CNF Nat} {b : Bool}
    (h : decideBounded cap (deny c ++ F,f) = some b) :
    b = false ↔ SharedCoverMass.CoversTarget F c f := by
  have tested := decideBounded_exact h
  have empty : (¬ AffineClauseVolume.Satisfiable (deny c ++ F,f)) ↔ SharedCoverMass.CoversTarget F c f := by
    constructor
    · intro none a on miss
      apply Bool.eq_false_iff.mpr
      intro yes
      exact none ⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨(AffineClauseVolume.deny_exact ..).mpr miss,on⟩,yes⟩
    · rintro all ⟨a,board,yes⟩
      obtain ⟨miss,on⟩ := (AffineRelativeBasis.holds_append ..).mp board
      exact Bool.false_ne_true ((all a on ((AffineClauseVolume.deny_exact ..).mp miss)).symm.trans yes)
  exact (Bool.eq_false_iff.trans (not_congr tested)).trans empty

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
