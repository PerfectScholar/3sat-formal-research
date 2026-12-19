import ResidualTwoVariableCover
import ResidualUniqueAutarky

/-! Trim the exact two-variable projection to width five on every width-three input. -/
namespace CanonicalResidual.PairProjection.TwoCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def privateName (ends : Nat × Nat) (v : Nat) : Bool := (v == ends.1) || (v == ends.2)

def internal (ends : Nat × Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => privateName ends l.1)

def exterior (ends : Nat × Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => !privateName ends l.1)

def rejects (ends : Nat × Nat) (r : Clause Nat) (s : Phase) : Bool :=
  !(r.contains (ends.1,s.1) || r.contains (ends.2,s.2))

theorem rejects_exact {ends : Nat × Nat} {r : Clause Nat} {s : Phase} :
    rejects ends r s = true ↔ (ends.1,s.1) ∉ r ∧ (ends.2,s.2) ∉ r := by
  simp [rejects]

private theorem private_mem {ends : Nat × Nat} {r : Clause Nat} {l : Literal Nat} (yes : privateName ends l.1 = true) :
    l ∈ internal ends r ↔ l ∈ r := by simp [internal,yes]

private theorem crossing_measures {p : Input} {r : Clause Nat} (seen : r ∈ localRows p) :
    0 < (internal p.2 r).length ∧ (internal p.2 r).length + (exterior p.2 r).length = r.length := by
  have used : r.any (fun l => privateName p.2 l.1) = true := (List.mem_filter.mp seen).2
  obtain ⟨l,inR,inner⟩ := List.any_eq_true.mp used
  refine ⟨List.length_pos_of_mem ((private_mem inner).mpr inR),?_⟩
  have perm := (List.filter_append_perm (fun l : Literal Nat => privateName p.2 l.1) r).length_eq
  simpa only [internal,exterior,List.length_append] using perm

private theorem heavy_unit {p : Input} (different : p.2.1 ≠ p.2.2) {r : Clause Nat} (seen : r ∈ localRows p)
    (width : r.length ≤ 3) (heavy : (exterior p.2 r).length = 2) :
    ∃ major sign, rejects p.2 r = rejectsUnit major sign := by
  have ⟨positive,total⟩ := crossing_measures seen
  have one : (internal p.2 r).length = 1 := by omega
  cases row : internal p.2 r with
  | nil => simp [row] at one
  | cons l ls =>
    have gone : ls = [] := by simpa [row] using one
    subst ls
    have present : l ∈ internal p.2 r := by simp [row]
    have name : l.1 = p.2.1 ∨ l.1 = p.2.2 := by
      simpa [privateName] using (List.mem_filter.mp present).2
    have onFirst (x : Bool) : (p.2.1,x) ∈ r ↔ (p.2.1,x) = l := by
      rw [← private_mem (show privateName p.2 p.2.1 = true by simp [privateName]),row,List.mem_singleton]
    have onSecond (y : Bool) : (p.2.2,y) ∈ r ↔ (p.2.2,y) = l := by
      rw [← private_mem (show privateName p.2 p.2.2 = true by simp [privateName]),row,List.mem_singleton]
    rcases name with h | h
    · refine ⟨true,l.2,?_⟩
      funext s
      apply Bool.eq_iff_iff.mpr
      rw [rejects_exact,onFirst,onSecond]
      simp [rejectsUnit,value,Prod.ext_iff,h,Ne.symm different]
    · refine ⟨false,l.2,?_⟩
      funext s
      apply Bool.eq_iff_iff.mpr
      rw [rejects_exact,onFirst,onSecond]
      simp [rejectsUnit,value,Prod.ext_iff,h,different]

private theorem erase_inner (ends : Nat × Nat) (r : Clause Nat) (x y : Bool)
    (left : (ends.1,x) ∉ r) (right : (ends.2,y) ∉ r) :
    (r.filter (fun l => decide (l ≠ (ends.1,!x)))).filter (fun l => decide (l ≠ (ends.2,!y))) = exterior ends r := by
  rw [List.filter_filter,exterior]
  apply List.filter_congr
  intro l seen
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,privateName,Bool.or_eq_true,beq_iff_eq]
  have notBit (a b : Bool) : a ≠ b → a = !b := by cases a <;> cases b <;> decide
  constructor
  · intro ⟨notRight,notLeft⟩
    rintro (h | h)
    · have b : l.2 ≠ x := by
        intro eq
        have same : l = (ends.1,x) := Prod.ext h eq
        exact left (same ▸ seen)
      exact notLeft (Prod.ext h (notBit _ _ b))
    · have b : l.2 ≠ y := by
        intro eq
        have same : l = (ends.2,y) := Prod.ext h eq
        exact right (same ▸ seen)
      exact notRight (Prod.ext h (notBit _ _ b))
  · intro both
    exact ⟨fun h => both (Or.inr (congrArg Prod.fst h)),fun h => both (Or.inl (congrArg Prod.fst h))⟩

theorem phase_member {p : Input} (different : p.2.1 ≠ p.2.2) {s : Phase} {d : Clause Nat} :
    d ∈ phase p s.1 s.2 ↔ ∃ r ∈ localRows p, rejects p.2 r s = true ∧ exterior p.2 r = d := by
  have keep (r : Clause Nat) : (p.2.2,s.2) ∈ r.filter (fun l => decide (l ≠ (p.2.1,!s.1))) ↔ (p.2.2,s.2) ∈ r := by
    simp [Prod.ext_iff,Ne.symm different]
  unfold phase
  constructor
  · intro member
    obtain ⟨middle,first,noY,same⟩ := CNF.mem_restrict.mp member
    obtain ⟨r,seen,noX,rfl⟩ := CNF.mem_restrict.mp first
    have outY : (p.2.2,s.2) ∉ r := fun h => noY ((keep r).mpr h)
    rw [erase_inner _ _ _ _ noX outY] at same
    exact ⟨r,seen,rejects_exact.mpr ⟨noX,outY⟩,same⟩
  · rintro ⟨r,seen,bad,pos⟩
    obtain ⟨noX,noY⟩ := rejects_exact.mp bad
    let middle := r.filter (fun l => decide (l ≠ (p.2.1,!s.1)))
    apply CNF.mem_restrict.mpr
    refine ⟨middle,CNF.mem_restrict.mpr ⟨r,seen,noX,rfl⟩,fun h => noY ((keep r).mp h),?_⟩
    exact (erase_inner _ _ _ _ noX noY).trans pos

def smallRows (f : CNF Nat) : CNF Nat := (f.map List.dedup).filter (fun r => decide (r.length ≤ 5))

def projectFive (p : Input) : CNF Nat := outsideRows p ++ smallRows (localProjection p)

private theorem disjoin_used {f g : CNF Nat} {c d : Clause Nat} (a : c ∈ f) (b : d ∈ g) :
    c ++ d ∈ disjoin f g := List.mem_flatMap.mpr ⟨c,a,List.mem_map_of_mem b⟩

private theorem outside_list_sum (ends : Nat × Nat) (rs : CNF Nat) :
    (rs.flatMap (exterior ends)).length = (rs.map (fun r => (exterior ends r).length)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.flatMap_cons,ih]

theorem retained_failure (p : Input) (different : p.2.1 ≠ p.2.2) (width : ∀ r ∈ p.1, r.length ≤ 3)
    (a : Nat → Bool) (failed : (localProjection p).eval a ≠ true) :
    ∃ d ∈ smallRows (localProjection p), Clause.eval a d ≠ true := by
  classical
  let active := (localRows p).filter (fun r => !Clause.eval a (exterior p.2 r))
  let weight := fun r => (exterior p.2 r).length
  have covers : Covers (rejects p.2) active := by
    intro s
    have notPhase : (phase p s.1 s.2).eval a ≠ true := fun yes => failed ((localProjection_eval p a).mpr ⟨s.1,s.2,yes⟩)
    have bad : ∃ d ∈ phase p s.1 s.2, Clause.eval a d ≠ true := by
      by_contra no
      exact notPhase ((CNF.eval_eq_true_iff ..).mpr (fun d used => by by_contra h; exact no ⟨d,used,h⟩))
    obtain ⟨d,used,off⟩ := bad
    obtain ⟨r,seen,rej,same⟩ := (phase_member different).mp used
    exact ⟨r,List.mem_filter.mpr ⟨seen,by simp [same,off]⟩,rej⟩
  have limit (r : Clause Nat) (used : r ∈ active) : r.length ≤ 3 :=
    width r (List.mem_filter.mp (List.mem_filter.mp used).1).1
  have cap (r : Clause Nat) (used : r ∈ active) : weight r ≤ 2 := by
    have ⟨pos,total⟩ := crossing_measures (List.mem_filter.mp used).1
    have size := limit r used
    change (exterior p.2 r).length ≤ 2
    omega
  obtain ⟨rs,inside,cost,covered⟩ := five_cover active weight (rejects p.2) cap
    (fun r used h => heavy_unit different (List.mem_filter.mp used).1 (limit r used) h) covers
  have choose (s : Phase) : ∃ c ∈ phase p s.1 s.2, c ⊆ rs.flatMap (exterior p.2) := by
    obtain ⟨r,seen,bad⟩ := covered s
    exact ⟨exterior p.2 r,(phase_member different).mpr ⟨r,(List.mem_filter.mp (inside seen)).1,bad,rfl⟩,
      fun l inC => List.mem_flatMap.mpr ⟨r,seen,inC⟩⟩
  obtain ⟨ff,hff,uf⟩ := choose (false,false)
  obtain ⟨ft,hft,ut⟩ := choose (false,true)
  obtain ⟨tf,htf,vf⟩ := choose (true,false)
  obtain ⟨tt,htt,vt⟩ := choose (true,true)
  let joined := (ff ++ ft) ++ (tf ++ tt)
  have actual : joined ∈ localProjection p := disjoin_used (disjoin_used hff hft) (disjoin_used htf htt)
  have sub : joined.dedup ⊆ rs.flatMap (exterior p.2) := by
    intro l has
    have original := List.mem_dedup.mp has
    change l ∈ (ff ++ ft) ++ (tf ++ tt) at original
    rcases List.mem_append.mp original with left | right
    · exact (List.mem_append.mp left).elim (fun h => uf h) (fun h => ut h)
    · exact (List.mem_append.mp right).elim (fun h => vf h) (fun h => vt h)
  have small : joined.dedup.length ≤ 5 := by
    have upper := (List.nodup_dedup joined).length_le_of_subset sub
    rw [outside_list_sum] at upper
    exact upper.trans cost
  refine ⟨joined.dedup,List.mem_filter.mpr ⟨List.mem_map_of_mem actual,by simp [small]⟩,?_⟩
  intro on
  obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp on
  obtain ⟨r,found,lit⟩ := List.mem_flatMap.mp (sub used)
  have off := (List.mem_filter.mp (inside found)).2
  have yes := (Clause.eval_eq_true_iff ..).mpr ⟨l,lit,value⟩
  simp [yes] at off

theorem projectFive_eq_eval (p : Input) (different : p.2.1 ≠ p.2.2) (width : ∀ r ∈ p.1, r.length ≤ 3)
    (a : Nat → Bool) : (projectFive p).eval a = true ↔ (project p).eval a = true := by
  simp only [projectFive,project,CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro on
    by_contra failed
    obtain ⟨d,used,off⟩ := retained_failure p different width a failed
    exact off ((CNF.eval_eq_true_iff ..).mp on d used)
  · intro on
    apply (CNF.eval_eq_true_iff ..).mpr
    intro d used
    obtain ⟨raw,old,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp on raw old)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr seen,yes⟩

theorem projectFive_exact (p : Input) (different : p.2.1 ≠ p.2.2) (width : ∀ r ∈ p.1, r.length ≤ 3)
    (a : Nat → Bool) : (projectFive p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true :=
  (projectFive_eq_eval p different width a).trans (PairProjection.project_exact p a)

theorem projectFive_width (p : Input) (width : ∀ r ∈ p.1, r.length ≤ 3) :
    ∀ d ∈ projectFive p, d.length ≤ 5 := by
  intro d seen
  rcases List.mem_append.mp seen with prior | fresh
  · exact (width d (List.mem_filter.mp prior).1).trans (by decide)
  · exact of_decide_eq_true (List.mem_filter.mp fresh).2

theorem projectFive_poly : ComputableInPolyTime projectFive encInput encCNF := by
  have first := CrossingProjection.resolve_poly.comp ((phase_poly false false).prod (phase_poly false true))
  have second := CrossingProjection.resolve_poly.comp ((phase_poly true false).prod (phase_poly true true))
  have all := CrossingProjection.resolve_poly.comp (first.prod second)
  have reduced := (ComputableInPolyTime.map (AutarkyProfile.dedup_poly BatchBinary.encLit)).comp all
  have short := unary_le' (length_list BatchBinary.encLit) (const 5)
  have result := listAppend' outsideRows_poly ((filter short).comp reduced)
  exact result.of_enc_eq (fun _ => rfl)

end CanonicalResidual.PairProjection.TwoCover

#print axioms CanonicalResidual.PairProjection.TwoCover.projectFive_exact
#print axioms CanonicalResidual.PairProjection.TwoCover.projectFive_width
#print axioms CanonicalResidual.PairProjection.TwoCover.projectFive_poly
