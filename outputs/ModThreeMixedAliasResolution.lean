import ModThreeMixedFeedback

/-! Compare signed affine readings before constructing the masks of two
mixed clauses. Identical readings can share a unit learned by resolution. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.AliasResolution

open Cslib.Logic.PL
open PairMasks (seed)
open CoordinateMasks (coordinates)
open Signatures (Trace trace prepare prepare_exact)

abbrev Keys := Row × Row
abbrev View := Literal Nat × Keys
abbrev Entry := Clause Nat × List View

def orientations : Clause Nat → List (Literal Nat × Literal Nat)
  | [l,r] => [(l,r),(r,l)]
  | _ => []

def views (n : Nat) (base : System) (c : Clause Nat) : List View :=
  (orientations c).map fun p => (p.1,literal n base p.1,literal n base p.2)

def describe (n : Nat) (base : System) (f : CNF Nat) : List Entry :=
  f.map fun c => (c,views n base c)

def index (entries : List Entry) : List Keys := entries.flatMap fun e => e.2.map Prod.snd

def same (r s : Row) : Bool := (r.coeffs == s.coeffs) && (r.rhs == s.rhs)

def compatible (target candidate : Keys) : Bool :=
  same target.1 candidate.1 && same (notRow target.2) candidate.2

def pick (table : List Keys) (rows : List View) : Option (Literal Nat) :=
  rows.findSome? fun p => if table.any (compatible p.2) then some p.1 else none

def replace (table : List Keys) (e : Entry) : Clause Nat :=
  (pick table e.2).elim e.1 fun l => [l]

def install (entries : List Entry) : CNF Nat :=
  let table := index entries
  entries.map (replace table)

def rewriteSide (n : Nat) (base : System) (f : CNF Nat) : CNF Nat := install (describe n base f)

theorem orientation_iff {c : Clause Nat} {l r : Literal Nat} :
    (l,r) ∈ orientations c ↔ c = [l,r] ∨ c = [r,l] := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · simp [orientations]
  · simp [orientations]
  · simp only [orientations,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false,List.cons.injEq,and_true]
    constructor <;> rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp
  · simp [orientations]

theorem same_iff {r s : Row} : same r s = true ↔ r = s := by
  rcases r with ⟨rs,r⟩
  rcases s with ⟨ss,s⟩
  simp [same,Bool.and_eq_true,beq_iff_eq]

theorem compatible_iff {target candidate : Keys} :
    compatible target candidate = true ↔ target.1 = candidate.1 ∧ notRow target.2 = candidate.2 := by
  simp only [compatible,Bool.and_eq_true,same_iff]

theorem pick_spec {n : Nat} {base : System} {f : CNF Nat} {c : Clause Nat} {l : Literal Nat}
    (hit : pick (index (describe n base f)) (views n base c) = some l) :
    ∃ r, (l,r) ∈ orientations c ∧ ∃ d ∈ f,∃ s t,
      (s,t) ∈ orientations d ∧ literal n base l = literal n base s ∧
        notRow (literal n base r) = literal n base t := by
  unfold pick at hit
  obtain ⟨_,e,_,parts,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  have listed : e ∈ views n base c := by rw [parts]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨⟨u,v⟩,seen,rfl⟩ := List.mem_map.mp listed
  change (if (index (describe n base f)).any (compatible (literal n base u,literal n base v))
    then some u else none) = some l at found
  split at found
  · rename_i matched
    have eq : u = l := Option.some.inj found
    subst l
    obtain ⟨k,hk,works⟩ := List.any_eq_true.mp matched
    obtain ⟨p,hp,inMenu⟩ := List.mem_flatMap.mp hk
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨other,used,rfl⟩ := List.mem_map.mp inMenu
    obtain ⟨⟨s,t⟩,shape,rfl⟩ := List.mem_map.mp used
    exact ⟨v,seen,d,hd,s,t,shape,(compatible_iff.mp works).1,(compatible_iff.mp works).2⟩
  · contradiction

def Good (n : Nat) (base : System) (a : List F) (c : Clause Nat) : Prop :=
  value (clause n base c) a ≠ 2

private theorem single_bit : ∀ v : F,v ≠ 2 → (v - 1 ≠ 2 ↔ v = 1) := by decide +kernel

private theorem either_bit : ∀ v w : F,v ≠ 2 → w ≠ 2 → (v+w-1 ≠ 2 ↔ v = 1 ∨ w = 1) := by
  decide +kernel

private theorem opposite_bit : ∀ v : F,v ≠ 2 → (1-v = 1 ↔ v ≠ 1) := by decide +kernel

private theorem one_good {n : Nat} {base : System} (w : Width n base) (a : List F)
    (guard : ∀ r ∈ base,value r a ≠ 2) (l : Literal Nat) :
    Good n base a [l] ↔ value (literal n base l) a = 1 := by
  unfold Good
  rw [signed_clause_value w a (by simp : [l].length ≤ 2)]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
    single_bit _ (literal_boolean n base a l guard)

private theorem two_good {n : Nat} {base : System} (w : Width n base) (a : List F)
    (guard : ∀ r ∈ base,value r a ≠ 2) (l r : Literal Nat) :
    Good n base a [l,r] ↔ value (literal n base l) a = 1 ∨ value (literal n base r) a = 1 := by
  unfold Good
  rw [signed_clause_value w a (by simp : [l,r].length ≤ 2)]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
    either_bit _ _ (literal_boolean n base a l guard) (literal_boolean n base a r guard)

theorem ordered_good {n : Nat} {base : System} (w : Width n base) (a : List F)
    (guard : ∀ r ∈ base,value r a ≠ 2) {c : Clause Nat} {l r : Literal Nat} (h : (l,r) ∈ orientations c) :
    Good n base a c ↔ value (literal n base l) a = 1 ∨ value (literal n base r) a = 1 := by
  rcases orientation_iff.mp h with rfl | rfl
  · exact two_good w a guard l r
  · exact (two_good w a guard r l).trans or_comm

theorem resolves {n : Nat} {base : System} (w : Width n base) (a : List F)
    (guard : ∀ r ∈ base,value r a ≠ 2) {c d : Clause Nat} {l r s t : Literal Nat}
    (first : (l,r) ∈ orientations c) (second : (s,t) ∈ orientations d)
    (shared : literal n base l = literal n base s) (opposed : notRow (literal n base r) = literal n base t) :
    Good n base a c ∧ Good n base a d ↔ Good n base a [l] := by
  rw [ordered_good w a guard first,ordered_good w a guard second,one_good w a guard l,
    ← shared,← opposed,normalized_not_value,opposite_bit _ (literal_boolean n base a r guard)]
  tauto

theorem rewrite_exact {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (a : List F)
    (guard : ∀ r ∈ base,value r a ≠ 2) :
    (∀ c ∈ rewriteSide n base f,Good n base a c) ↔ ∀ c ∈ f,Good n base a c := by
  let table := index (describe n base f)
  simp only [rewriteSide,install,describe,List.forall_mem_map]
  have relation (c : Clause Nat) : replace table (c,views n base c) = c ∨
      ∃ l,replace table (c,views n base c) = [l] ∧ ∃ r,(l,r) ∈ orientations c ∧
        ∃ d ∈ f,∃ s t,(s,t) ∈ orientations d ∧ literal n base l = literal n base s ∧
          notRow (literal n base r) = literal n base t := by
    cases hit : pick table (views n base c) with
    | none => exact Or.inl (by simp only [replace,hit,Option.elim_none])
    | some l => exact Or.inr ⟨l,by simp only [replace,hit,Option.elim_some],pick_spec hit⟩
  constructor
  · intro new c hc
    have here : Good n base a (replace table (c,views n base c)) := new c hc
    rcases relation c with keep | ⟨l,unit,r,hr,_⟩
    · rwa [keep] at here
    · rw [unit,one_good w a guard] at here
      exact (ordered_good w a guard hr).mpr (Or.inl here)
  · intro old c hc
    change Good n base a (replace table (c,views n base c))
    rcases relation c with keep | ⟨l,unit,r,hr,d,hd,s,t,cut,keep,contrary⟩
    · rw [keep]
      exact old c hc
    · rw [unit]
      exact (resolves w a guard hr cut keep contrary).mp ⟨old c hc,old d hd⟩

theorem rewrite_eligible {n : Nat} {base : System} {f : CNF Nat} (input : Eligible n f) :
    Eligible n (rewriteSide n base f) := by
  unfold Eligible rewriteSide install describe
  simp only [List.forall_mem_map]
  intro c used
  let table := index (describe n base f)
  change (replace table (c,views n base c)).length ≤ 2 ∧
    ∀ l ∈ replace table (c,views n base c),l.1 < n
  cases hit : pick table (views n base c) with
  | none => simpa only [replace,hit,Option.elim_none] using input c used
  | some l =>
    have src : l ∈ c := by
      obtain ⟨r,hr,_⟩ := pick_spec hit
      rcases orientation_iff.mp hr with rfl | rfl <;> simp
    simpa only [replace,hit,Option.elim_some,List.length_singleton,List.forall_mem_singleton,
      Nat.one_le_of_lt (by decide : 0 < 2),true_and] using (input c used).2 l src

theorem rewrite_count (n : Nat) (base : System) (f : CNF Nat) : (rewriteSide n base f).length = f.length := by
  simp only [rewriteSide,install,describe,List.length_map]

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (Relative.Feedback.verdict n ps (rewriteSide n (coordinates n ps) f)).orElse
    fun _ => Relative.Feedback.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  let base := coordinates n (trace n sys)
  unfold verdict at hit
  cases found : Relative.Feedback.verdict n (trace n sys) (rewriteSide n base f) with
  | none => exact Relative.Feedback.verdict_exact (by simpa only [base,found,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [base,found,Option.orElse_some,Option.some.injEq] using hit
    subst b
    apply (Relative.Feedback.verdict_exact found).trans
    apply exists_congr
    intro a
    simp only [ModThreeDense.MixedMasks.forms,List.forall_mem_append,List.forall_mem_map]
    exact and_congr_right fun guard => rewrite_exact (PairMasks.coordinate_width n sys) f (seed n a) guard

def solve (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => verdict q.1.width ps q.2)
  else none

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : verdict q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (verdict_exact actual).trans
        (ModThreeDense.MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.AliasResolution
