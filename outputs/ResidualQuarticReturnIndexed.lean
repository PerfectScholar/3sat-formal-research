
import ResidualFourLiteralReturn
import Mathlib.Data.List.Permutation

/-! Find the two clauses completing a return by their signed pairs, before forming any
four-literal resolution row. -/
namespace CanonicalResidual.FourLiteralReturn.Indexed

open Cslib.Logic.PL
open ThreeLiteralClosure (Lit alphabet ordered in_ordered ordered_idem)
open BoundedInputResolution (opposite without join learn)

abbrev View := Lit × Lit × Lit

def View.row (v : View) : Clause Nat := [v.1,v.2.1,v.2.2]

def views : Clause Nat → List View
  | [a,b,c] => [(a,b,c),(b,a,c),(c,b,a),(b,c,a),(c,a,b),(a,c,b)]
  | _ => []

def index (f : CNF Nat) : List View := f.flatMap views

def hasPair (a b : Lit) (v : View) : Bool := v.1 == a && v.2.1 == b

def third (table : List View) (a b : Lit) : Option Lit :=
  (table.find? (hasPair a b)).map (fun v => v.2.2)

def names (a b c d e f : Lit) : List Nat := [a.1,b.1,c.1,d.1,e.1,f.1]

def distinct (a b c d e f : Lit) : Bool := (names a b c d e f).dedup.length == 6

def query (table : List View) (a b : View) : Option (Clause Nat) :=
  if opposite a.1 == b.1 then do
    let c ← third table (opposite a.2.1) b.2.2
    let d ← third table (opposite b.2.1) a.2.2
    if c == d && distinct a.1 a.2.1 b.2.1 a.2.2 b.2.2 c then
      some [a.2.2,b.2.2,c]
    else none
  else none

def collect (table : List View) : CNF Nat :=
  table.flatMap (fun a => table.filterMap (query table a))

def recover (f : CNF Nat) : CNF Nat :=
  ((collect (index f)).map (ordered (alphabet f))).dedup

def enrich (f : CNF Nat) : CNF Nat := f ++ recover f

theorem mem_views {r : Clause Nat} {v : View} : v ∈ views r ↔ r.Perm v.row := by
  obtain ⟨a,b,c⟩ := v
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  · constructor
    · simp [views]
    · intro h
      have bad := h.length_eq
      simp [View.row] at bad
  · constructor
    · simp [views]
    · intro h
      have bad := h.length_eq
      simp [View.row] at bad
  · constructor
    · simp [views]
    · intro h
      have bad := h.length_eq
      simp [View.row] at bad
  · cases tail with
    | nil =>
      have image : (views [x,y,z]).map View.row = ([x,y,z] : Clause Nat).permutations := by
        simp [views,View.row,List.permutations,List.permutationsAux_cons]
      have seen : View.row (a,b,c) ∈ ([x,y,z] : Clause Nat).permutations ↔ [x,y,z].Perm (View.row (a,b,c)) :=
        List.mem_permutations.trans ⟨List.Perm.symm,List.Perm.symm⟩
      rw [← seen,← image,List.mem_map]
      constructor
      · intro h
        exact ⟨(a,b,c),h,rfl⟩
      · rintro ⟨⟨p,q,s⟩,h,eq⟩
        simp only [View.row,List.cons.injEq] at eq
        obtain ⟨rfl,rfl,rfl,_⟩ := eq
        exact h
    | cons t tail =>
      constructor
      · simp [views]
      · intro h
        have bad := h.length_eq
        simp [View.row] at bad

theorem mem_index {f : CNF Nat} {v : View} :
    v ∈ index f ↔ ∃ r ∈ f, r.Perm v.row := by
  simp only [index,List.mem_flatMap,mem_views]

theorem index_bound (f : CNF Nat) : (index f).length ≤ 6 * f.length := by
  have cap (r : Clause Nat) : (views r).length ≤ 6 := by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨t,tail⟩⟩⟩⟩ <;> simp [views]
  induction f with
  | nil => simp [index]
  | cons r f ih =>
    have br := cap r
    change (views r ++ index f).length ≤ 6 * (r :: f).length
    simp only [List.length_append,List.length_cons]
    omega

theorem offers_bound (f : CNF Nat) : (collect (index f)).length ≤ 36 * f.length^2 := by
  let table := index f
  have localBound (vs : List View) :
      (vs.flatMap (fun a => table.filterMap (query table a))).length ≤ vs.length * table.length := by
    induction vs with
    | nil => simp
    | cons a tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have count := List.length_filterMap_le (f := query table a) (l := table)
      omega
  have count : (collect table).length ≤ table.length * table.length := localBound table
  exact count.trans (by
    have bound := index_bound f
    change table.length ≤ 6 * f.length at bound
    calc
      _ ≤ (6 * f.length) * (6 * f.length) := Nat.mul_le_mul bound bound
      _ = _ := by ring)

theorem distinct_iff (a b c d e f : Lit) :
    distinct a b c d e f = true ↔ (names a b c d e f).Nodup := by
  rw [distinct,beq_iff_eq]
  constructor
  · intro h
    have same : (names a b c d e f).dedup = names a b c d e f :=
      (List.dedup_sublist _).eq_of_length (by simpa only [names,List.length_cons,List.length_nil] using h)
    rw [← same]
    exact List.nodup_dedup _
  · intro h
    rw [h.dedup]
    rfl

theorem third_spec {table : List View} {a b c : Lit} (h : third table a b = some c) :
    (a,b,c) ∈ table := by
  unfold third at h
  cases result : table.find? (hasPair a b) with
  | none => simp [result] at h
  | some v =>
    obtain ⟨x,y,z⟩ := v
    rw [result,Option.map_some,Option.some.injEq] at h
    have key := List.find?_some (p := hasPair a b) result
    simp only [hasPair,Bool.and_eq_true,beq_iff_eq] at key
    obtain ⟨rfl,rfl⟩ := key
    change z = c at h
    subst z
    exact List.mem_of_find?_eq_some result

theorem query_spec {table : List View} {a b : View} {out : Clause Nat}
    (h : query table a b = some out) :
    ∃ c, b.1 = opposite a.1 ∧ (opposite a.2.1,b.2.2,c) ∈ table ∧
      (opposite b.2.1,a.2.2,c) ∈ table ∧ (names a.1 a.2.1 b.2.1 a.2.2 b.2.2 c).Nodup ∧
      out = [a.2.2,b.2.2,c] := by
  unfold query at h
  split at h
  · rename_i pair
    cases left : third table (opposite a.2.1) b.2.2 with
    | none => simp [left] at h
    | some c =>
      cases right : third table (opposite b.2.1) a.2.2 with
      | none => simp [left,right] at h
      | some d =>
        rw [left,right] at h
        change (if c == d && distinct a.1 a.2.1 b.2.1 a.2.2 b.2.2 c then
          some [a.2.2,b.2.2,c] else none) = some out at h
        split at h
        · rename_i okay
          obtain ⟨same,unique⟩ := (show c = d ∧ distinct a.1 a.2.1 b.2.1 a.2.2 b.2.2 c = true by
            simpa only [Bool.and_eq_true,beq_iff_eq] using okay)
          subst d
          exact ⟨c,(beq_iff_eq.mp pair).symm,third_spec left,third_spec right,
            (distinct_iff ..).mp unique,(Option.some.inj h).symm⟩
        · contradiction
  · contradiction

theorem mem_recover {f : CNF Nat} {r : Clause Nat} : r ∈ recover f ↔
    ∃ a ∈ index f, ∃ b ∈ index f, ∃ out, query (index f) a b = some out ∧
      ordered (alphabet f) out = r := by
  simp only [recover,collect,List.mem_dedup,List.mem_map,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨out,⟨a,ha,b,hb,h⟩,eq⟩
    exact ⟨a,ha,b,hb,out,h,eq⟩
  · rintro ⟨a,ha,b,hb,out,h,eq⟩
    exact ⟨out,⟨a,ha,b,hb,h⟩,eq⟩

private theorem lit_flip (a : Nat → Bool) (l : Lit) : (opposite l).eval a = !l.eval a := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [opposite,Literal.eval,h]

private theorem result_truth :
    ∀ (x y z p q t : Bool),
    (t || p || x) = true → (!t || q || y) = true →
    (!p || y || z) = true → (!q || x || z) = true → (x || y || z) = true := by
  decide +kernel

private theorem eval_view {f : CNF Nat} {a : Nat → Bool} (h : f.eval a = true) {v : View}
    (seen : v ∈ index f) : (v.1.eval a || v.2.1.eval a || v.2.2.eval a) = true := by
  obtain ⟨r,hr,p⟩ := mem_index.mp seen
  have yes := (CNF.eval_eq_true_iff ..).mp h r hr
  change r.any (Literal.eval a) = true at yes
  rw [p.any_eq (f := Literal.eval a)] at yes
  simpa [View.row,List.any_cons,Bool.or_assoc] using yes

theorem recover_sound {f : CNF Nat} {r : Clause Nat} (hr : r ∈ recover f)
    {a : Nat → Bool} (model : f.eval a = true) : r.eval a = true := by
  obtain ⟨x,hx,y,hy,out,hit,rfl⟩ := mem_recover.mp hr
  obtain ⟨z,flip,first,second,_,rfl⟩ := query_spec hit
  have inAlphabet (v : View) (used : v ∈ index f) : v.row ⊆ alphabet f := by
    obtain ⟨r,hr,perm⟩ := mem_index.mp used
    exact fun _ hl => ThreeLiteralClosure.alphabet_contains hr (perm.mem_iff.mpr hl)
  have sub : [x.2.2,y.2.2,z] ⊆ alphabet f := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact inAlphabet x hx (by simp [View.row])
    · exact inAlphabet y hy (by simp [View.row])
    · exact inAlphabet _ first (by simp [View.row])
  apply (ThreeLiteralClosure.ordered_eval sub a).mpr
  have left := eval_view model hx
  have right := eval_view model hy
  rw [flip,lit_flip] at right
  have thirdLeft := eval_view model first
  have thirdRight := eval_view model second
  simp only [lit_flip] at thirdLeft thirdRight
  simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_assoc] using
    result_truth _ _ _ _ _ _ left right thirdLeft thirdRight

theorem enrich_exact (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = true ↔ f.eval a = true := by
  rw [enrich,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr
    (fun _ hr => recover_sound hr model)⟩⟩

#print axioms mem_index
#print axioms index_bound
#print axioms offers_bound
#print axioms enrich_exact

end CanonicalResidual.FourLiteralReturn.Indexed
