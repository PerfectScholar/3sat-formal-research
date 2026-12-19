import ResidualAffineDisjointCoverNative
import ResidualHornSharedProductFactoredTransversalTriangleForestComponentPin

/-! Find a fully covering disjoint family inside a larger, overlapping formula.
    Each step keeps only denials disjoint from everything already selected. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Coverage

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Apart compatibleDenials compatible_false Query totalWeight total_decides weight)

set_option maxRecDepth 19500
set_option maxHeartbeats 5200000

abbrev Cell := Clause Nat × Nat
abbrev Pool := List Cell

def portfolio (q : Query) : Pool :=
  (((q.2.filter fun r => decide (r.length ≤ 3)).map fun r => (r,weight 3 q.1 r)).filter
    fun p => p.2 != 0)

def retained (F : Equations) (r : Clause Nat) (pool : Pool) : Pool :=
  pool.filter fun p => !compatibleDenials (F,(r,p.1))

def after (F : Equations) (pool : Pool) (picked : Cell × Nat) : Pool :=
  retained F picked.1.1 (pool.drop (picked.2+1))

def search (F : Equations) : Nat → Nat → Pool → Option (CNF Nat)
  | 0,need,_ => if need == 0 then some [] else none
  | k+1,need,pool =>
      if need == 0 then some []
      else pool.zipIdx.findSome? fun e =>
        if e.1.2 ≤ need then (search F k (need-e.1.2) (after F pool e)).map (e.1.1::·) else none

def cover (q : Query) : Option (CNF Nat) := search q.1 8 8 (portfolio q)

def refute (q : Query) : Option Bool := (cover q).map fun _ => false

def solveCNF (f : CNF Nat) : Option Bool :=
  (refute ([],f)).orElse fun _ => Projection.Forest.Schedule.Components.Pin.solve f

def WellFormed (F : Equations) (pool : Pool) : Prop :=
  ∀ e ∈ pool,e.1.length ≤ 3 ∧ e.2 = weight 3 F e.1 ∧ 0 < e.2

structure Certificate (F : Equations) (source : CNF Nat) (need : Nat) (rows : CNF Nat) : Prop where
  sublist : rows.Sublist source
  small : ∀ r ∈ rows,r.length ≤ 3
  apart : rows.Pairwise (Apart F)
  full : totalWeight (F,rows) = need

theorem portfolio_mem {q : Query} {e : Cell} :
    e ∈ portfolio q ↔ e.1 ∈ q.2 ∧ e.1.length ≤ 3 ∧ e.2 = weight 3 q.1 e.1 ∧ 0 < e.2 := by
  unfold portfolio
  constructor
  · intro h
    obtain ⟨marks,nonzero⟩ := List.mem_filter.mp h
    obtain ⟨r,eligible,rfl⟩ := List.mem_map.mp marks
    obtain ⟨used,narrow⟩ := List.mem_filter.mp eligible
    exact ⟨used,of_decide_eq_true narrow,rfl,Nat.pos_of_ne_zero (bne_iff_ne.mp nonzero)⟩
  · obtain ⟨r,w⟩ := e
    rintro ⟨used,narrow,eq,positive⟩
    change w = weight 3 q.1 r at eq
    subst w
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,
      List.mem_filter.mpr ⟨used,decide_eq_true narrow⟩,rfl⟩,bne_iff_ne.mpr (Nat.ne_of_gt positive)⟩

theorem retained_mem {F : Equations} {r : Clause Nat} {pool : Pool} {e : Cell} :
    e ∈ retained F r pool ↔ e ∈ pool ∧ Apart F r e.1 := by
  rw [retained,List.mem_filter,compatible_false]

private theorem portfolio_labels (q : Query) :
    (portfolio q).map Prod.fst =
      q.2.filter (fun r => decide (r.length ≤ 3) && weight 3 q.1 r != 0) := by
  simp [portfolio,List.filter_map,List.filter_filter,Function.comp_def,Bool.and_comm]

private theorem total_cons (F : Equations) (r : Clause Nat) (rs : CNF Nat) :
    totalWeight (F,r::rs) = weight 3 F r + totalWeight (F,rs) := rfl

private theorem after_sublist (F : Equations) (pool : Pool) (picked : Cell × Nat) :
    (after F pool picked).Sublist (pool.drop (picked.2+1)) :=
  List.filter_sublist

private theorem after_well_formed {F : Equations} {pool : Pool} (ready : WellFormed F pool)
    (picked : Cell × Nat) : WellFormed F (after F pool picked) :=
  fun _ h => ready _ ((List.drop_sublist _ _).subset ((after_sublist ..).subset h))

private theorem cons_sublist_at {A : Type} {e : A} {tail pool : List A}
    (sub : (e::tail).Sublist pool) :
    ∃ i,(e,i) ∈ pool.zipIdx ∧ tail.Sublist (pool.drop (i+1)) := by
  induction pool with
  | nil => simp at sub
  | cons head rest ih =>
    rcases List.sublist_cons_iff.mp sub with skip | ⟨next,same,remain⟩
    · obtain ⟨i,seen,lower⟩ := ih skip
      refine ⟨i+1,List.mk_mem_zipIdx_iff_getElem?.mpr ?_,?_⟩
      · simpa only [List.getElem?_cons_succ] using List.mk_mem_zipIdx_iff_getElem?.mp seen
      · simpa only [List.drop_succ_cons] using lower
    · obtain ⟨rfl,rfl⟩ := List.cons.inj same
      exact ⟨0,List.mk_mem_zipIdx_iff_getElem?.mpr rfl,remain⟩

private theorem empty_certificate (F : Equations) (source : CNF Nat) : Certificate F source 0 [] :=
  ⟨by simp,by simp,by simp,rfl⟩

theorem search_sound {F : Equations} {pool : Pool} (ready : WellFormed F pool) {k need : Nat} {rows : CNF Nat}
    (hit : search F k need pool = some rows) :
    Certificate F (pool.map Prod.fst) need rows ∧ rows.length ≤ k := by
  induction k generalizing need pool rows with
  | zero =>
    by_cases zero : need = 0
    · subst need
      have eq : [] = rows := by simpa [search] using hit
      subst rows
      exact ⟨empty_certificate ..,Nat.zero_le _⟩
    · simp [search,zero] at hit
  | succ k ih =>
    by_cases zero : need = 0
    · subst need
      have eq : [] = rows := by simpa [search] using hit
      subst rows
      exact ⟨empty_certificate ..,Nat.zero_le _⟩
    simp only [search,beq_iff_eq,ite_eq_right zero] at hit
    obtain ⟨⟨e,i⟩,indexed,offered⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨within,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp indexed)
    have there : e ∈ pool := eq ▸ List.getElem_mem within
    by_cases fits : e.2 ≤ need
    · rw [ite_eq_left fits] at offered
      obtain ⟨tail,recursed,rfl⟩ := Option.map_eq_some_iff.mp offered
      have eqWeight := (ready e there).2.1
      obtain ⟨cert,depth⟩ := ih (need := need-e.2) (after_well_formed ready (e,i)) recursed
      refine ⟨⟨?_,?_,?_,?_⟩,by simpa only [List.length_cons] using Nat.succ_le_succ depth⟩
      · have sub : (e::pool.drop (i+1)).Sublist pool := by
          rw [← eq,← List.drop_eq_getElem_cons within]
          exact List.drop_sublist i pool
        exact ((cert.sublist.trans ((after_sublist F pool (e,i)).map Prod.fst)).cons_cons e.1).trans
          (sub.map Prod.fst)
      · intro r used
        rcases List.mem_cons.mp used with rfl | later
        · exact (ready e there).1
        · exact cert.small r later
      · apply List.pairwise_cons.mpr
        refine ⟨fun r used => ?_,cert.apart⟩
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (cert.sublist.subset used)
        exact (retained_mem.mp hp).2
      · rw [total_cons,← eqWeight,cert.full]
        omega
    · simp [fits] at offered

theorem search_complete {F : Equations} {pool : Pool} (ready : WellFormed F pool)
    {k need : Nat} {rows : CNF Nat} (cert : Certificate F (pool.map Prod.fst) need rows)
    (room : rows.length ≤ k) : ∃ out,search F k need pool = some out := by
  induction k generalizing need pool rows with
  | zero =>
    have nil_ := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)
    subst rows
    have zero : need = 0 := cert.full.symm
    exact ⟨[],by simp [search,zero]⟩
  | succ k ih =>
    by_cases zero : need = 0
    · exact ⟨[],by simp [search,zero]⟩
    cases rows with
    | nil => exact (zero cert.full.symm).elim
    | cons r tail =>
      obtain ⟨marked,ordered,unmark⟩ := List.sublist_map_iff.mp cert.sublist
      cases marked with
      | nil => simp at unmark
      | cons e more =>
        have eq : r::tail = e.1::(more.map Prod.fst) := unmark
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨i,indexed,rest⟩ := cons_sublist_at ordered
        have seen := ordered.subset (show e ∈ e::more from List.mem_cons_self)
        have exactWeight := (ready e seen).2.1
        have total := cert.full
        rw [total_cons,← exactWeight] at total
        have fits : e.2 ≤ need := by omega
        have distinct := List.pairwise_cons.mp cert.apart
        have next : Certificate F ((after F pool (e,i)).map Prod.fst) (need-e.2) (more.map Prod.fst) := by
          refine ⟨?_,fun r hr => cert.small r (List.mem_cons_of_mem _ hr),distinct.2,by omega⟩
          let test (p : Cell) := !compatibleDenials (F,(e.1,p.1))
          have keeps : more.filter test = more := List.filter_eq_self.mpr fun p hp =>
            (compatible_false ..).mpr (distinct.1 p.1 (List.mem_map_of_mem hp))
          have lower := (rest.filter test).map Prod.fst
          rw [keeps] at lower
          exact lower
        obtain ⟨sub,found⟩ := ih (after_well_formed ready (e,i)) next (Nat.le_of_succ_le_succ room)
        have pick : ∃ out,pool.zipIdx.findSome? (fun e_ =>
            if e_.1.2 ≤ need then (search F k (need-e_.1.2) (after F pool e_)).map (e_.1.1::·)
            else none) = some out := by
          generalize hs : pool.zipIdx.findSome? (fun e_ =>
            if e_.1.2 ≤ need then (search F k (need-e_.1.2) (after F pool e_)).map (e_.1.1::·)
            else none) = out
          cases out with
          | some out => exact ⟨out,rfl⟩
          | none =>
            have miss := List.findSome?_eq_none_iff.mp hs (e,i) indexed
            simp [fits,found] at miss
        simpa only [search,beq_iff_eq,ite_eq_right zero] using pick

private theorem portfolio_good (q : Query) : WellFormed q.1 (portfolio q) :=
  fun _ h => (portfolio_mem.mp h).2

theorem cover_sound {q : Query} {rows : CNF Nat} (hit : cover q = some rows) :
    Certificate q.1 q.2 8 rows ∧ rows.length ≤ 8 := by
  obtain ⟨cert,bound⟩ := search_sound (portfolio_good q) hit
  have contents : ((portfolio q).map Prod.fst).Sublist q.2 := by
    rw [portfolio_labels]
    exact List.filter_sublist
  exact ⟨⟨cert.sublist.trans contents,cert.small,cert.apart,cert.full⟩,bound⟩

private theorem positive_mass (F : Equations) (rows : CNF Nat) :
    totalWeight (F,rows.filter (fun r => weight 3 F r != 0)) = totalWeight (F,rows) := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    by_cases zero : weight 3 F r = 0
    · simp [zero,total_cons,ih]
    · simp [zero,total_cons,ih]

private theorem cardinal_le_weight {F : Equations} {rows : CNF Nat}
    (positive : ∀ r ∈ rows,0 < weight 3 F r) : rows.length ≤ totalWeight (F,rows) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r tail ih =>
    have first := positive r List.mem_cons_self
    have rest := ih (fun c h => positive c (List.mem_cons_of_mem _ h))
    rw [total_cons,List.length_cons]
    omega

theorem cover_complete {q : Query} {rows : CNF Nat} (cert : Certificate q.1 q.2 8 rows) :
    ∃ out,cover q = some out := by
  let pos := rows.filter (fun r => weight 3 q.1 r != 0)
  have inside : pos ⊆ rows := fun _ h => List.mem_of_mem_filter h
  have positive (r : Clause Nat) (used : r ∈ pos) : 0 < weight 3 q.1 r :=
    Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp used).2)
  have full : totalWeight (q.1,pos) = 8 := (positive_mass ..).trans cert.full
  have narrow := (cardinal_le_weight positive).trans (Nat.le_of_eq full)
  have newCert : Certificate q.1 ((portfolio q).map Prod.fst) 8 pos := by
    refine ⟨?_,fun r used => cert.small r (inside used),cert.apart.filter _,full⟩
    rw [portfolio_labels]
    let test (r : Clause Nat) := decide (r.length ≤ 3) && weight 3 q.1 r != 0
    have keeps : pos.filter test = pos := List.filter_eq_self.mpr fun r used =>
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (cert.small r (inside used)),
        bne_iff_ne.mpr (Nat.ne_of_gt (positive r used))⟩
    have lower := ((List.filter_sublist : pos.Sublist rows).trans cert.sublist).filter test
    rwa [keeps] at lower
  exact search_complete (portfolio_good q) newCert narrow

theorem cover_iff (q : Query) : (cover q).isSome = true ↔ ∃ rows,Certificate q.1 q.2 8 rows := by
  constructor
  · intro yes
    obtain ⟨rows,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨rows,(cover_sound hit).1⟩
  · rintro ⟨rows,cert⟩
    obtain ⟨out,hit⟩ := cover_complete cert
    simp [hit]

theorem certificate_unsat {F : Equations} {f rows : CNF Nat} (cert : Certificate F f 8 rows) :
    ¬ AffineClauseVolume.Satisfiable (F,f) := by
  rintro ⟨a,board,model⟩
  have part : rows.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (cert.sublist.subset hr))
  have less := (total_decides (F,rows) ⟨a,board⟩ cert.small cert.apart).mpr ⟨a,board,part⟩
  rw [cert.full] at less
  omega

theorem refute_exact {q : Query} {out : Bool} (hit : refute q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q := by
  obtain ⟨g,good,eq⟩ := Option.map_eq_some_iff.mp hit
  subst out
  exact iff_of_false Bool.false_ne_true (certificate_unsat (cover_sound good).1)

theorem solve_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases old : refute ([],f) with
  | none => exact Projection.Forest.Schedule.Components.Pin.solve_exact (by simpa [solveCNF,old] using hit)
  | some b =>
    have eq : b = out := by simpa [solveCNF,old] using hit
    subst out
    simpa [AffineClauseVolume.Satisfiable,CNF.Satisfiable,AffineSystem.Holds] using refute_exact old

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Coverage
