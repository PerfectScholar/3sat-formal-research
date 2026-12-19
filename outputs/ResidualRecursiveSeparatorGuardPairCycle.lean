import ResidualRecursiveSeparatorGuardPairs
import ResidualRecursiveSeparatorGuardQuotientFamily

/-! Disjoint positive triples can require an arbitrarily large conflict core. -/
namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.Cycle

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open GuardQuotient (table)
open DepthExamples (guards triple)

def colors : List Nat := [0,1,2]

def code (i c : Nat) : Nat := 3*i+c

def deny (u v : Nat) : Clause Nat := [(u,false),(v,false)]

theorem deny_exact (a : Nat → Bool) (u v : Nat) :
    (deny u v).eval a = true ↔ ¬ (a u = true ∧ a v = true) := by
  cases hu : a u <;> cases hv : a v <;> simp [deny,Clause.eval_cons,Literal.eval,hu,hv]

def edges (i j : Nat) (equal : Bool) : CNF Nat :=
  colors.flatMap fun x =>
    (colors.filter fun y => (x == y) == equal).map fun y => deny (code i x) (code j y)

def frame (n : Nat) : CNF Nat :=
  ((List.range n).flatMap fun i => edges i (i+1) false) ++ edges n 0 true

def query (n : Nat) : Query := (frame n,guards (n+1),([],[],[],[]))

private theorem mem_colors {v : Nat} : v ∈ colors ↔ v < 3 := by
  simp only [colors,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem edge_row {i j : Nat} {equal : Bool} {r : Clause Nat} (hr : r ∈ edges i j equal) :
    ∃ x ∈ colors,∃ y ∈ colors,(x == y) = equal ∧ r = deny (code i x) (code j y) := by
  obtain ⟨x,hx,whereAt⟩ := List.mem_flatMap.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp whereAt
  exact ⟨x,hx,y,(List.mem_filter.mp hy).1,beq_iff_eq.mp (List.mem_filter.mp hy).2,rfl⟩

private theorem edge_mem {i j x y : Nat} {equal : Bool} (hx : x ∈ colors) (hy : y ∈ colors)
    (matchFlag : (x == y) = equal) : deny (code i x) (code j y) ∈ edges i j equal :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr matchFlag⟩,rfl⟩⟩

theorem frame_binary (n : Nat) : Context.Binary (frame n) := by
  intro r hr
  have shape : ∃ i j equal,r ∈ edges i j equal := by
    rcases List.mem_append.mp hr with step | closes
    · obtain ⟨i,_,inEdge⟩ := List.mem_flatMap.mp step
      exact ⟨i,i+1,false,inEdge⟩
    · exact ⟨n,0,true,closes⟩
  obtain ⟨i,j,e,live⟩ := shape
  obtain ⟨x,_,y,_,_,rfl⟩ := edge_row live
  simp [deny]

private theorem choose {a : Nat → Bool} {i : Nat} (hit : (triple i).eval a = true) :
    ∃ c ∈ colors,a (code i c) = true := by
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp hit
  simp [triple] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨0,by simp [colors],value⟩
  · exact ⟨1,by simp [colors],value⟩
  · exact ⟨2,by simp [colors],value⟩

private theorem full_no_model (n : Nat) :
    ¬ ∃ a,(frame n).eval a = true ∧ (guards (n+1)).eval a = true := by
  rintro ⟨a,base,all⟩
  have choice (i : Nat) (bound : i ≤ n) := choose ((CNF.eval_eq_true_iff ..).mp all (triple i)
    (List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le bound))))
  obtain ⟨c,hc,start⟩ := choice 0 (Nat.zero_le _)
  have keep (i : Nat) (bound : i ≤ n) : a (code i c) = true := by
    induction i with
    | zero => exact start
    | succ i ih =>
      obtain ⟨d,hd,active⟩ := choice (i+1) bound
      by_cases eq : c = d
      · simpa only [eq] using active
      · apply False.elim
        have bad : deny (code i c) (code (i+1) d) ∈ frame n :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),edge_mem hc hd (by simp [eq])⟩)
        have checked := (CNF.eval_eq_true_iff ..).mp base _ bad
        exact (deny_exact ..).mp checked ⟨ih (by omega),active⟩
  have closes : deny (code n c) (code 0 c) ∈ frame n :=
    List.mem_append_right _ (edge_mem hc hc (by simp))
  exact (deny_exact ..).mp ((CNF.eval_eq_true_iff ..).mp base _ closes) ⟨keep n le_rfl,start⟩

theorem unsatisfiable (n : Nat) : ¬ ∃ a,Guarded.Holds (query n) a :=
  fun ⟨a,b,g,_⟩ => full_no_model n ⟨a,b,g⟩

def omission (h : Nat) (v : Nat) : Bool :=
  Decidable.decide (v/3 ≠ h ∧ v%3 = (if v/3 < h then 0 else 1))

theorem omit_code {h i c : Nat} (hc : c ∈ colors) :
    omission h (code i c) = true ↔ i ≠ h ∧ c = (if i < h then 0 else 1) := by
  have small : c < 3 := mem_colors.mp hc
  have div : (3*i+c)/3 = i := by omega
  have rem : (3*i+c)%3 = c := by omega
  simp only [omission,code,div,rem,decide_eq_true_eq]

theorem omit_frame {n h : Nat} (bound : h ≤ n) : (frame n).eval (omission h) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp hr with step | closes
  · obtain ⟨i,_,whereAt⟩ := List.mem_flatMap.mp step
    obtain ⟨x,hx,y,hy,notEq,rfl⟩ := edge_row whereAt
    apply (deny_exact ..).mpr
    rintro ⟨one,two⟩
    obtain ⟨live,xc⟩ := (omit_code hx).mp one
    obtain ⟨next,yc⟩ := (omit_code hy).mp two
    have eq : x = y := by
      rw [xc,yc]
      by_cases before : i < h
      · simp [before,show i+1 < h by omega]
      · simp [before,show ¬ i+1 < h by omega]
    simp [eq] at notEq
  · obtain ⟨x,hx,y,hy,eqBit,rfl⟩ := edge_row closes
    apply (deny_exact ..).mpr
    rintro ⟨one,two⟩
    obtain ⟨_,xc⟩ := (omit_code hx).mp one
    obtain ⟨root,yc⟩ := (omit_code hy).mp two
    have no : ¬ n < h := by omega
    have yes : 0 < h := by omega
    simp [xc,yc,no,yes] at eqBit

theorem omit_guard (h i : Nat) (active : i ≠ h) : (triple i).eval (omission h) = true := by
  by_cases left : i < h
  · exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(code i 0,true),by simp [triple,code],(omit_code (by simp [colors])).mpr ⟨active,by simp [left]⟩⟩
  · exact (Clause.eval_eq_true_iff ..).mpr
      ⟨(code i 1,true),by simp [triple,code],(omit_code (by simp [colors])).mpr ⟨active,by simp [left]⟩⟩

theorem omit_selected (h : Nat) : (triple h).eval (omission h) ≠ true := by
  intro sat
  obtain ⟨c,hc,hit⟩ := choose sat
  exact ((omit_code hc).mp hit).1 rfl

theorem proper_fragment {n : Nat} {g : CNF Nat} (sub : g ⊆ guards (n+1))
    {h : Nat} (bound : h ≤ n) (absent : triple h ∉ g) :
    (frame n).eval (omission h) = true ∧ g.eval (omission h) = true := by
  refine ⟨omit_frame bound,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub hr)
  exact omit_guard h i (fun eq => absent (eq ▸ hr))

private theorem triple_injective : Function.Injective triple := by
  intro i j eq
  have hi := congrArg (fun r : Clause Nat => (r.headD (0,false)).1) eq
  change 3*i = 3*j at hi
  omega

theorem guards_nodup (m : Nat) : (guards m).Nodup :=
  List.Nodup.map triple_injective List.nodup_range

theorem guards_inequivalent {n : Nat} {r s : Clause Nat}
    (hr : r ∈ guards (n+1)) (hs : s ∈ guards (n+1)) (ne : r ≠ s) :
    ¬ ∀ a,(frame n).eval a = true → r.eval a = s.eval a := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  intro same
  have within : j ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have diff : i ≠ j := fun eq => ne (congrArg triple eq)
  exact omit_selected j ((same (omission j) (omit_frame within)).symm.trans (omit_guard j i diff))

theorem merge_unchanged (n : Nat) : GuardQuotient.merge (query n) = query n :=
  GuardQuotient.merge_eq_self_of_distinct (q := query n) (frame_binary n) (guards_nodup (n+1))
    (fun _ hr _ hs ne => guards_inequivalent hr hs ne)

theorem every_color_possible {n : Nat} (pos : 0 < n) (i : Nat) {color : Nat} (hc : color ∈ colors) :
    ∃ a,(frame n).eval a = true ∧ (triple i).eval a = true ∧ a (code i color) = true ∧
      ∀ other ∈ colors,other ≠ color → a (code i other) = false := by
  let a (v : Nat) := Decidable.decide (v = code i color)
  have chosen : (code i color,true) ∈ triple i := by
    simp [colors] at hc
    rcases hc with rfl | rfl | rfl <;> simp [triple,code]
  have active : a (code i color) = true := by simp [a]
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,(Clause.eval_eq_true_iff ..).mpr
    ⟨(code i color,true),chosen,active⟩,active,?_⟩
  · intro r hr
    have shape : ∃ j k e,j ≠ k ∧ r ∈ edges j k e := by
      rcases List.mem_append.mp hr with step | closes
      · obtain ⟨j,_,atEdge⟩ := List.mem_flatMap.mp step
        exact ⟨j,j+1,false,by omega,atEdge⟩
      · exact ⟨n,0,true,by omega,closes⟩
    obtain ⟨j,k,e,away,inside⟩ := shape
    obtain ⟨x,hx,y,hy,_,rfl⟩ := edge_row inside
    have ax := mem_colors.mp hx
    have ay := mem_colors.mp hy
    apply (deny_exact ..).mpr
    rintro ⟨left,right⟩
    have eq : code j x = code k y := (of_decide_eq_true left).trans (of_decide_eq_true right).symm
    unfold code at eq
    omega
  · intro other _ ne
    simp [a,code,ne]

theorem fragment_below_count {n : Nat} {g : CNF Nat} (sub : g ⊆ guards (n+1))
    (small : g.length < n+1) : ∃ a,(frame n).eval a = true ∧ g.eval a = true := by
  have missing : ¬ guards (n+1) ⊆ g := by
    intro all
    have le := (guards_nodup (n+1)).length_le_of_subset all
    rw [DepthExamples.row_count] at le
    omega
  have notAll : ¬ ∀ r,r ∈ guards (n+1) → r ∈ g := missing
  push Not at notAll
  obtain ⟨r,hr,no⟩ := notAll
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hr
  exact ⟨omission h,proper_fragment sub (by have := List.mem_range.mp hh; omega) no⟩

theorem escapes_pairs {n : Nat} (large : 2 ≤ n) : refutes (query n,table (query n)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have phase : ([] : Clause Nat) ∈ terms (query n).2.2 := List.mem_cons_self
  have check := List.all_eq_true.mp hit [] phase
  rcases (phaseBlocked_exact (frame_binary n) phase).mp check with no | ⟨r,hr,s,hs,no⟩
  · exact no ⟨omission 0,omit_frame (Nat.zero_le n),by simp [BoundaryStates.Fits]⟩
  · have sub : ([r,s] : CNF Nat) ⊆ guards (n+1) := by
      intro t ht
      simp at ht
      rcases ht with rfl | rfl
      · exact hr
      · exact hs
    obtain ⟨a,base,live⟩ := fragment_below_count sub (by simp; omega)
    exact no ⟨a,base,by simp [BoundaryStates.Fits],(CNF.eval_eq_true_iff ..).mp live _ (by simp),
      (CNF.eval_eq_true_iff ..).mp live _ (by simp)⟩

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.Cycle
