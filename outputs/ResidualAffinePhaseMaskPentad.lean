import ResidualAffinePhaseMaskSmallCoverage

/-! A consequence of a near-tight cover is already visible inside several individual denials. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered bad deny deny_exact extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open DenialRank (Entails RankAtLeast covered_append covered_prepend sums_represent value_zero)
open PairHalf (holds_cons affine_half)

local notation "rejected" => AffineClauseVolume.rejected

def confined (F : Equations) (e : Eqn) (c : Row) : Bool := Quartet.excludes ((F,e),c)

theorem confined_exact (F : Equations) (e : Eqn) (c : Row) :
    confined F e c = true ↔ ∀ a : Assignment, F.Holds a → c.eval a = false → ¬ e.Holds a := by
  simp only [confined,Quartet.excludes,AffineWidthTwo.implies_exact,holds_append,deny_exact,AffineWidthTwo.negate_exact]
  exact ⟨fun h a on no => h a ⟨no,on⟩,fun h a ⟨no,on⟩ => h a on no⟩

private theorem negate_twice (e : Eqn) : AffineWidthTwo.negate (AffineWidthTwo.negate e) = e := by
  cases e with | mk vs b => cases b <;> rfl

private theorem clipped (s : Finset Nat) (F : Equations) (e : Eqn) (c : Row) :
    bad s (AffineWidthTwo.negate e::F) c = worlds s (AffineWidthTwo.negate e::(deny c ++ F)) := by
  classical
  rw [DenialRank.bad_eq_worlds]
  ext a
  simp only [mem_worlds,holds_append,holds_cons]
  tauto

private theorem clipped_bound {s : Finset Nat} {F : Equations} {e : Eqn} {c : Row} {k : Nat}
    (base : Covered s F) (uses : Covered s (deny c)) (names : ∀ v ∈ e.vars, v ∈ s)
    (rank : RankAtLeast F c (k+1)) :
    2^(k+2) * (bad s (AffineWidthTwo.negate e::F) c).card ≤
      (if confined F e c then 2 else 1) * (worlds s F).card := by
  have cap := DenialRank.bad_bound base uses rank
  by_cases conf : confined F e c = true
  · have incl : bad s (AffineWidthTwo.negate e::F) c ⊆ bad s F c := by
      intro a ha
      obtain ⟨board,no⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨mem_worlds.mpr ((holds_cons ..).mp (mem_worlds.mp board)).2,no⟩
    have bound := (Nat.mul_le_mul_left (2^(k+1)) (Finset.card_le_card incl)).trans cap
    simpa [conf,pow_succ (2 : Nat) (k+1),Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_left 2 bound
  · rw [clipped]
    by_cases outside : XORSAT.Satisfiable (AffineWidthTwo.negate e :: (deny c ++ F))
    · have opposite : XORSAT.Satisfiable (e :: (deny c ++ F)) := by
        apply (XORSAT.solve_eq_true_iff _).mp
        by_contra no
        exact conf (by simp [confined,Quartet.excludes,AffineWidthTwo.implies,negate_twice,Bool.eq_false_iff.mpr no])
      have half := affine_half (covered_append uses base) (e := AffineWidthTwo.negate e) names outside
        (by simpa [negate_twice] using opposite)
      rw [DenialRank.bad_eq_worlds,← half] at cap
      simpa [conf,pow_succ (2 : Nat) (k+1),Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cap
    · have zero : worlds s (AffineWidthTwo.negate e :: (deny c ++ F)) = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        exact fun h => outside ((nonempty_worlds
          (covered_prepend (e := AffineWidthTwo.negate e) (covered_append uses base) names)).mp h)
      simp [zero]

private theorem clipped_sum {s : Finset Nat} {F : Equations} {e : Eqn} {f : CNF Nat} {k : Nat}
    (base : Covered s F) (uses : ∀ c ∈ f, Covered s (deny c)) (names : ∀ v ∈ e.vars, v ∈ s)
    (rank : ∀ c ∈ f, RankAtLeast F c (k+1)) :
    2^(k+2) * (rejected s (AffineWidthTwo.negate e::F) f).card ≤
      (f.length + (f.filter (confined F e)).length) * (worlds s F).card := by
  induction f with
  | nil => simp [AffineClauseVolume.rejected]
  | cons c cs ih =>
    have head := clipped_bound base (uses c List.mem_cons_self) names (rank c List.mem_cons_self)
    have rest := ih (fun d hd => uses d (List.mem_cons_of_mem _ hd)) (fun d hd => rank d (List.mem_cons_of_mem _ hd))
    rw [DenialRank.rejected_cons]
    have combine : 2^(k+2) * ((bad s (AffineWidthTwo.negate e::F) c).card +
        (rejected s (AffineWidthTwo.negate e::F) cs).card) ≤
        (if confined F e c then 2 else 1) * (worlds s F).card +
        (cs.length + (cs.filter (confined F e)).length) * (worlds s F).card := by
      rw [Nat.mul_add]
      exact Nat.add_le_add head rest
    have together := (Nat.mul_le_mul_left (2^(k+2)) (Finset.card_union_le ..)).trans combine
    cases good : confined F e c <;>
      simpa [good,Nat.add_mul,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,two_mul] using together

/-- Denials wholly on the violating side contribute up to twice as much as denials that cross it. -/
theorem confinement_lower {F : Equations} {f : CNF Nat} {e : Eqn} (k : Nat)
    (inside : XORSAT.Satisfiable (e::F)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::F))
    (ranks : ∀ c ∈ f, RankAtLeast F c (k+1)) (law : Entails F f e) :
    2^(k+1) ≤ f.length + (f.filter (confined F e)).length := by
  classical
  let s := (XORSAT.labels (e::F ++ f.flatMap deny)).toFinset
  let G := AffineWidthTwo.negate e::F
  obtain ⟨base,names,used⟩ := DenialRank.scope F f e
  have half : 2 * (worlds s G).card = (worlds s F).card :=
    affine_half base names outside (by simpa [negate_twice] using inside)
  have full : rejected s G f = worlds s G := by
    ext a
    refine ⟨fun h => (Finset.mem_filter.mp h).1,fun h => ?_⟩
    have ⟨no,on⟩ := (holds_cons ..).mp (mem_worlds.mp h)
    exact Finset.mem_filter.mpr ⟨h,Bool.eq_false_iff.mpr (fun yes => (AffineWidthTwo.negate_exact ..).mp no (law _ on yes))⟩
  have bound : 2^(k+2) * (rejected s G f).card ≤
      (f.length + (f.filter (confined F e)).length) * (worlds s F).card := clipped_sum base used names ranks
  rw [full,← half,pow_succ (2 : Nat) (k+1),Nat.mul_assoc] at bound
  have someWorld : 0 < (worlds s G).card := Finset.card_pos.mpr ((nonempty_worlds
    (covered_prepend (e := AffineWidthTwo.negate e) base names)).mpr outside)
  exact Nat.le_of_mul_le_mul_right bound (by omega)

theorem head_three {F : Equations} {f : CNF Nat} {e : Eqn} (size : f.length = 5)
    (inside : XORSAT.Satisfiable (e::F)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::F))
    (ranks : ∀ c ∈ f, RankAtLeast F c 3) (law : Entails F f e) :
    ∃ c ∈ f.take 3, confined F e c = true := by
  have enough : 8 ≤ f.length + (f.filter (confined F e)).length := confinement_lower 2 inside outside ranks law
  by_contra none
  have empty : ((f.take 3).filter (confined F e)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨seen,check⟩ := List.mem_filter.mp hc
    exact none ⟨c,seen,check⟩
  have eq : f.filter (confined F e) = (f.drop 3).filter (confined F e) := by
    calc
      _ = ((f.take 3 ++ f.drop 3).filter (confined F e)) := by rw [List.take_append_drop]
      _ = _ := by simp only [List.filter_append,empty,List.nil_append]
  have bound : (f.filter (confined F e)).length ≤ 2 := by
    rw [eq]
    exact (List.length_filter_le ..).trans (by simp [size])
  omega

def candidates (f : CNF Nat) : Equations := (f.take 3).flatMap Quartet.candidates

theorem candidates_count (f : CNF Nat) : (candidates f).length ≤ 24 := by
  have bound (xs : CNF Nat) : (xs.flatMap Quartet.candidates).length ≤ 8 * xs.length := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have head := Quartet.candidates_count c
      omega
  exact (bound (f.take 3)).trans (Nat.mul_le_mul_left 8 (List.length_take_le ..))

def check (p : Query × Eqn) : Bool :=
  XORSAT.solve (p.2 :: p.1.1) && XORSAT.solve (AffineWidthTwo.negate p.2 :: p.1.1) &&
    (SmallCoverage.violationMass 5 p == 0)

theorem check_exact {q : Query} {e : Eqn} (fits : q.2.length ≤ 5) (small : ∀ c ∈ q.2, c.length ≤ 3) :
    check (q,e) = true ↔ XORSAT.Satisfiable (e::q.1) ∧
    XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1) ∧ Entails q.1 q.2 e := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,XORSAT.solve_eq_true_iff,and_assoc]
  exact ⟨fun ⟨on,off,zero⟩ => ⟨on,off,(SmallCoverage.violationMass_zero fits small off).mp zero⟩,
    fun ⟨on,off,law⟩ => ⟨on,off,(SmallCoverage.violationMass_zero fits small off).mpr law⟩⟩

def inspectReady (q : Query) : Option Eqn :=
  if q.2.length == 5 then (candidates q.2).find? (fun e => check (q,e)) else none

def inspect (q : Query) : Option Eqn :=
  if q.2.all (fun c => Quartet.eligible (q.1,c)) then inspectReady q else none

theorem inspectReady_sound {q : Query} {e : Eqn} (small : ∀ c ∈ q.2, c.length ≤ 3)
    (hit : inspectReady q = some e) : Entails q.1 q.2 e := by
  by_cases size : q.2.length = 5
  · have found : (candidates q.2).find? (fun g => check (q,g)) = some e := by
      simpa [inspectReady,size] using hit
    have test : check (q,e) = true := List.find?_some (p := fun g => check (q,g)) found
    exact ((check_exact size.le small).mp test).2.2
  · simp [inspectReady,size] at hit

theorem inspect_sound {q : Query} {e : Eqn} (hit : inspect q = some e) : Entails q.1 q.2 e := by
  by_cases ready : q.2.all (fun c => Quartet.eligible (q.1,c)) = true
  · exact inspectReady_sound (fun c hc => ((Quartet.eligible_exact ..).mp (List.all_eq_true.mp ready c hc)).1.le)
      (by simpa [inspect,ready] using hit)
  · simp [inspect,ready] at hit

theorem inspectReady_complete {q : Query} {e : Eqn} (size : q.2.length = 5)
    (ready : ∀ c ∈ q.2, Quartet.eligible (q.1,c) = true)
    (on : XORSAT.Satisfiable (e::q.1)) (off : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (law : Entails q.1 q.2 e) : (inspectReady q).isSome = true := by
  have ranks (c : Row) (hc : c ∈ q.2) : RankAtLeast q.1 c 3 :=
    fun _ => ((Quartet.eligible_exact ..).mp (ready c hc)).2.2.ge
  obtain ⟨c,first,conf⟩ := head_three size on off ranks law
  obtain ⟨len,live,_⟩ := (Quartet.eligible_exact ..).mp (ready c (List.mem_of_mem_take first))
  have localLaw (a : Assignment) (base : q.1.Holds a) (h : (deny c).Holds a) :
      (AffineWidthTwo.negate e).Holds a :=
    (AffineWidthTwo.negate_exact ..).mpr ((confined_exact ..).mp conf a base ((deny_exact ..).mp h))
  obtain ⟨g,hg,same⟩ := sums_represent live localLaw
  let chosen := AffineWidthTwo.negate g
  have member : chosen ∈ candidates q.2 := by
    apply List.mem_flatMap.mpr
    refine ⟨c,first,?_⟩
    unfold Quartet.candidates
    rw [List.take_of_length_le (by simp [deny,len])]
    exact List.mem_map_of_mem hg
  have eq (a : Assignment) (base : q.1.Holds a) : chosen.Holds a ↔ e.Holds a := by
    rw [show chosen = AffineWidthTwo.negate g from rfl,AffineWidthTwo.negate_exact,← value_zero,same a base,
      value_zero,AffineWidthTwo.negate_exact]
    exact not_not
  have accepted : check (q,chosen) = true := by
    apply (check_exact size.le (fun r hr => ((Quartet.eligible_exact ..).mp (ready r hr)).1.le)).mpr
    refine ⟨?_,?_,fun a base sat => (eq a base).mpr (law a base sat)⟩
    · obtain ⟨a,ha⟩ := on
      obtain ⟨yes,base⟩ := (holds_cons ..).mp ha
      exact ⟨a,(holds_cons ..).mpr ⟨(eq a base).mpr yes,base⟩⟩
    · obtain ⟨a,ha⟩ := off
      obtain ⟨no,base⟩ := (holds_cons ..).mp ha
      exact ⟨a,(holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr
        (fun yes => (AffineWidthTwo.negate_exact ..).mp no ((eq a base).mp yes)),base⟩⟩
  have found : ((candidates q.2).find? (fun e => check (q,e))).isSome = true := by
    cases h : (candidates q.2).find? (fun e => check (q,e)) with
    | none =>
      have no := List.find?_eq_none.mp h chosen member
      simp [accepted] at no
    | some => rfl
  simpa [inspectReady,size] using found

theorem inspect_complete {q : Query} {e : Eqn} (size : q.2.length = 5)
    (ready : ∀ c ∈ q.2, Quartet.eligible (q.1,c) = true)
    (on : XORSAT.Satisfiable (e::q.1)) (off : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (law : Entails q.1 q.2 e) : (inspect q).isSome = true := by
  simpa [inspect,List.all_eq_true.mpr ready] using inspectReady_complete size ready on off law

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad
