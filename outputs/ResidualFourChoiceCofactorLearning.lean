import ResidualFourChoiceClauseInputSelection

/-! The conditioned formula depends on the signed literals, not on which
    occurrence supplied them. Publish each refuted pair as a single clause. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (actual)

abbrev Key := Literal Nat × Literal Nat

def Fits (a : Nat → Bool) (p : Key) : Prop :=
  a p.1.1 = p.1.2 ∧ a p.2.1 = p.2.2

def cofactor (f : CNF Nat) (p : Key) : CNF Nat :=
  if literalCompatible p.1 p.2 then
    (f.restrict p.1.1 p.1.2).restrict p.2.1 p.2.2
  else [[]]

theorem cofactor_exact (f : CNF Nat) (p : Key) :
    (cofactor f p).Satisfiable ↔ ∃ a, f.eval a = true ∧ Fits a p := by
  by_cases ok : literalCompatible p.1 p.2 = true
  · rw [cofactor,ite_eq_left ok]
    constructor
    · rintro ⟨a,model⟩
      rw [CNF.eval_restrict,CNF.eval_restrict] at model
      refine ⟨_,model,Function.update_self ..,?_⟩
      by_cases same : p.2.1 = p.1.1
      · rw [same,Function.update_self]
        exact (literalCompatible_exact ..).mp ok same.symm
      · rw [Function.update_of_ne same,Function.update_self]
    · rintro ⟨a,model,left,right⟩
      exact ⟨a,by rw [CNF.eval_restrict_of_eq right,CNF.eval_restrict_of_eq left]; exact model⟩
  · rw [cofactor,ite_eq_right ok]
    constructor
    · rintro ⟨a,model⟩
      simp [CNF.eval_cons] at model
    · rintro ⟨a,_,left,right⟩
      exact (ok ((literalCompatible_exact ..).mpr fun same => left.symm.trans (same ▸ right))).elim

theorem cofactor_swap (f : CNF Nat) (l m : Literal Nat) :
    (cofactor f (l,m)).Satisfiable ↔ (cofactor f (m,l)).Satisfiable := by
  rw [cofactor_exact,cofactor_exact]
  constructor <;> rintro ⟨a,model,one,two⟩ <;> exact ⟨a,model,two,one⟩

private theorem restrict_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (l : Literal Nat) :
    ∀ r ∈ f.restrict l.1 l.2, r.length ≤ 3 := by
  intro r used
  obtain ⟨prior,inF,_,rfl⟩ := CNF.mem_restrict.mp used
  exact (List.length_filter_le _ _).trans (width _ inF)

theorem cofactor_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (p : Key) :
    ∀ r ∈ cofactor f p, r.length ≤ 3 := by
  by_cases ok : literalCompatible p.1 p.2 = true
  · simpa only [cofactor,ite_eq_left ok] using restrict_width (restrict_width width p.1) p.2
  · simp [cofactor,ok]

theorem occurrence_pair_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {i j : Fin (compile f).length} {x y : Choice} {l m : Literal Nat}
    (left : actual f (position i x) = some l) (right : actual f (position j y) = some m)
    (sameRow : i = j → x = y) :
    (∃ w, original (read (compile f)) w ∧ w i = x ∧ w j = y) ↔ (cofactor f (l,m)).Satisfiable := by
  rw [cofactor_exact]
  constructor
  · rintro ⟨w,model,wx,wy⟩
    obtain ⟨a,sat,selects⟩ := model_assignment model
    exact ⟨a,sat,selects i l (by rw [wx,left]),selects j m (by rw [wy,right])⟩
  · rintro ⟨a,sat,hl,hm⟩
    let fix (k : Fin (compile f).length) := if k = i then some x else if k = j then some y else none
    have good (k : Fin (compile f).length) (z : Choice) (hit : fix k = some z) :
        ∃ d, actual f (position k z) = some d ∧ a d.1 = d.2 := by
      by_cases atI : k = i
      · subst k
        have eq : x = z := by simpa [fix] using hit
        subst z
        exact ⟨l,left,hl⟩
      · by_cases atJ : k = j
        · subst k
          have eq : y = z := by simpa [fix,atI] using hit
          subst z
          exact ⟨m,right,hm⟩
        · simp [fix,atI,atJ] at hit
    obtain ⟨w,model,use⟩ := assignment_with_pins width sat fix good
    refine ⟨w,model,use i x (by simp [fix]),use j y ?_⟩
    by_cases same : i = j
    · simp [fix,same,sameRow same]
    · simp [fix,Ne.symm same]

def catalogue (f : CNF Nat) : List (Literal Nat) := f.flatten.dedup

def canonical (l m : Literal Nat) : Bool := (l.1 < m.1) || l == m

def keys (f : CNF Nat) : List Key :=
  let names := catalogue f
  names.flatMap fun l => (names.filter (canonical l)).map (l,·)

theorem keys_member (f : CNF Nat) (p : Key) :
    p ∈ keys f ↔ p.1 ∈ f.flatten ∧ p.2 ∈ f.flatten ∧ canonical p.1 p.2 = true := by
  rcases p with ⟨l,m⟩
  simp [keys,catalogue]

theorem keys_nodup (f : CNF Nat) : (keys f).Nodup := by
  let names := catalogue f
  have unique : names.Nodup := List.nodup_dedup _
  apply List.nodup_flatMap.mpr
  constructor
  · intro l _
    exact (unique.filter _).map (fun _ _ h => congrArg Prod.snd h)
  · apply unique.imp
    intro l m different
    apply List.disjoint_left.mpr
    intro p one two
    obtain ⟨x,_,hitX⟩ := List.mem_map.mp one
    obtain ⟨y,_,hitY⟩ := List.mem_map.mp two
    exact different (congrArg Prod.fst (hitX.trans hitY.symm))

theorem keys_bound (f : CNF Nat) :
    (keys f).length ≤ (catalogue f).length * (catalogue f).length := by
  let names := catalogue f
  have bound (xs : List (Literal Nat)) :
      (xs.flatMap fun l => (names.filter (canonical l)).map (l,·)).length ≤ xs.length * names.length := by
    induction xs with
    | nil => simp
    | cons l xs ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
        have here := List.length_filter_le (canonical l) names
        rw [Nat.add_comm]
        exact Nat.add_le_add ih here
  exact bound names

theorem keys_covers_consistent (f : CNF Nat) {l m : Literal Nat}
    (one : l ∈ f.flatten) (two : m ∈ f.flatten) (ok : literalCompatible l m = true) :
    (l,m) ∈ keys f ∨ (m,l) ∈ keys f := by
  by_cases same : l.1 = m.1
  · have eq : l = m := Prod.ext same ((literalCompatible_exact ..).mp ok same)
    exact .inl ((keys_member ..).mpr ⟨one,two,by simp [canonical,eq]⟩)
  · rcases lt_or_gt_of_ne same with left | right
    · exact .inl ((keys_member ..).mpr ⟨one,two,by simp [canonical,left]⟩)
    · exact .inr ((keys_member ..).mpr ⟨two,one,by simp [canonical,right]⟩)

theorem keys_repeat_singleton (l : Literal Nat) (k : Nat) :
    keys (List.replicate (k+1) [l]) = [(l,l)] := by
  simp [keys,catalogue,List.replicate_dedup (Nat.succ_ne_zero k),canonical]

def opposite (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def denial (p : Key) : Clause Nat :=
  if p.1 == p.2 then [opposite p.1] else [opposite p.1,opposite p.2]

theorem denial_exact (p : Key) (a : Nat → Bool) :
    (denial p).eval a = true ↔ ¬ Fits a p := by
  have sign (l : Literal Nat) : (opposite l).eval a = true ↔ a l.1 ≠ l.2 := by
    cases s : l.2 <;> simp [opposite,Literal.eval,s]
  by_cases same : p.1 = p.2
  · simp [denial,same,Clause.eval_cons,sign,Fits]
  · by_cases left : a p.1.1 = p.1.2 <;>
      simp [denial,same,Clause.eval_cons,sign,Fits,left]

abbrev Oracle := CNF Nat → Option Bool
abbrev Report := Key × Option Bool

def Correct (run : Oracle) : Prop :=
  ∀ f b, run f = some b → (b = true ↔ f ∈ ThreeSAT)

def reports (run : Oracle) (f : CNF Nat) : List Report :=
  (keys f).map fun p => (p,run (cofactor f p))

def affirmed (rs : List Report) : Bool := rs.any fun r => r.2 == some true

def negRows (rs : List Report) : CNF Nat :=
  (rs.filter fun r => r.2 == some false).map fun r => denial r.1

theorem learned_preserves {run : Oracle} (correct : Correct run)
    {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (a : Nat → Bool) :
    (f ++ negRows (reports run f)).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  intro r used
  obtain ⟨q,inList,rfl⟩ := List.mem_map.mp used
  obtain ⟨posted,rejected⟩ := List.mem_filter.mp inList
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp posted
  have off : run (cofactor f p) = some false := beq_iff_eq.mp rejected
  apply (denial_exact p a).mpr
  intro fits
  exact Bool.false_ne_true ((correct _ _ off).mpr
    ⟨cofactor_width width p,(cofactor_exact f p).mpr ⟨a,model,fits⟩⟩)

theorem learned_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (rs : List Report) :
    ∀ c ∈ f ++ negRows rs,c.length ≤ 3 := by
  intro c used
  rcases List.mem_append.mp used with old | new
  · exact width c old
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp new
    unfold denial
    split <;> simp

theorem affirmed_sound {run : Oracle} (correct : Correct run) {f : CNF Nat}
    (yes : affirmed (reports run f) = true) : f.Satisfiable := by
  obtain ⟨q,posted,saw⟩ := List.any_eq_true.mp yes
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp posted
  have answer : run (cofactor f p) = some true := beq_iff_eq.mp saw
  obtain ⟨a,sat,_⟩ := (cofactor_exact f p).mp ((correct _ _ answer).mp rfl).2
  exact ⟨a,sat⟩

def finish (run : Oracle) (f : CNF Nat) (rs : List Report) : Option Bool :=
  if affirmed rs then some true
  else
    let learned := negRows rs
    if learned.isEmpty then run f
    else (run (f ++ learned)).orElse (fun _ => run f)

def solveWith (run : Oracle) (f : CNF Nat) : Option Bool :=
  if widthCheck f then finish run f (reports run f) else some false

theorem solveWith_exact {run : Oracle} (correct : Correct run) : Correct (solveWith run) := by
  intro f b hit
  by_cases yes : widthCheck f = true
  · have width := (widthCheck_exact f).mp yes
    let rs := reports run f
    have ran : finish run f rs = some b := by simpa [solveWith,yes,rs] using hit
    by_cases found : affirmed rs = true
    · have eq : true = b := by simpa [finish,found] using ran
      exact ⟨fun _ => ⟨width,affirmed_sound correct found⟩,fun _ => eq.symm⟩
    · by_cases empty : negRows rs = []
      · exact correct _ _ (by simpa [finish,found,empty] using ran)
      · have notEmpty : (negRows rs).isEmpty = false :=
          Bool.eq_false_of_not_eq_true fun h => empty (List.isEmpty_iff.mp h)
        cases tried : run (f ++ negRows rs) with
        | none => exact correct _ _ (by simpa [finish,found,notEmpty,tried] using ran)
        | some a =>
            have eq : a = b := by simpa [finish,found,notEmpty,tried] using ran
            refine (correct _ _ (eq ▸ tried)).trans ?_
            change ((∀ c ∈ f ++ negRows rs,c.length ≤ 3) ∧ (f ++ negRows rs).Satisfiable) ↔
              ((∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable)
            rw [and_iff_right (learned_width width rs),and_iff_right width]
            exact exists_congr (learned_preserves correct width)
  · have eq : false = b := by simpa [solveWith,yes] using hit
    exact iff_of_false (eq ▸ Bool.false_ne_true) (fun member => yes ((widthCheck_exact f).mpr member.1))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning
