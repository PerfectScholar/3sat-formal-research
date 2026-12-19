import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrence

namespace CanonicalResidual.NAE.LowOccurrence.ThreeArm

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def source : Formula :=
  [[(6,true),(0,true),(1,true)],[(6,true),(2,true),(3,true)],[(6,true),(4,true),(5,true)]]

def boundary (a : Nat → Bool) : Prop :=
  ∃ b, source.evalNAE (assignAt a 6 b) = true

def witness (i : Fin 3) (x : Nat) : Bool :=
  if i = 0 then x == 2 || x == 3 || x == 5
  else if i = 1 then x == 3 || x == 4 || x == 5
  else x == 1 || x == 4 || x == 5

def repairs (i : Fin 3) : List Nat :=
  if i = 0 then [0,1,2,3] else if i = 1 then [0,1,4,5] else [2,3,4,5]

private def flipAt (a : Nat → Bool) (x : Nat) : Nat → Bool := assignAt a x (!(a x))

private theorem witnesses_invalid : ∀ i : Fin 3, ¬ boundary (witness i) := by
  unfold boundary
  decide +kernel

private theorem witnesses_repaired :
    ∀ i : Fin 3, ∀ x ∈ repairs i, boundary (flipAt (witness i) x) := by
  unfold boundary
  decide +kernel

private theorem const_of_rejected {a : Nat → Bool} {r : Row} (no : ¬ Mix a r)
    {l m : Lit} (hl : l ∈ r) (hm : m ∈ r) : l.eval a = m.eval a := by
  by_contra diff
  cases left : l.eval a <;> cases right : m.eval a
  · exact diff (left.trans right.symm)
  · have neg : Literal.eval (fun x => !(a x)) l = true := by
      simp only [Literal.eval_complement,left,Bool.not_false]
    exact no ⟨(Clause.eval_eq_true_iff ..).mpr ⟨m,hm,by simpa [Literal.eval] using right⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using neg⟩⟩
  · have neg : Literal.eval (fun x => !(a x)) m = true := by
      simp only [Literal.eval_complement,right,Bool.not_false]
    exact no ⟨(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using left⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,by simpa [Literal.eval] using neg⟩⟩
  · exact diff (left.trans right.symm)

private theorem rejections_agree_or_flip {r : Row} {a b : Nat → Bool}
    (noA : ¬ Mix a r) (noB : ¬ Mix b r) {x y : Nat}
    (hx : x ∈ r.map Prod.fst) (hy : y ∈ r.map Prod.fst)
    (agree : a x = b x) : a y = b y := by
  obtain ⟨l,hl,atX⟩ := List.mem_map.mp hx
  obtain ⟨m,hm,atY⟩ := List.mem_map.mp hy
  have agreeX : Literal.eval a l = Literal.eval b l := by simp [Literal.eval,atX,agree]
  have agreeY := (const_of_rejected noA hl hm).symm.trans
    (agreeX.trans (const_of_rejected noB hl hm))
  have : (a y == m.2) = (b y == m.2) := by simpa [Literal.eval,atY] using agreeY
  cases ay : a y <;> cases by' : b y <;> cases sign : m.2 <;>
    simp [ay,by',sign] at this ⊢

private theorem rejecting_row_of_witness {g : Formula}
    (rep : ∀ a, g.evalNAE a = true ↔ boundary a) (i : Fin 3) :
    ∃ r ∈ g, ¬ Mix (witness i) r ∧ ∀ x ∈ repairs i, x ∈ r.map Prod.fst := by
  have no : g.evalNAE (witness i) ≠ true := fun h => witnesses_invalid i ((rep _).mp h)
  have found : ∃ r ∈ g, ¬ Mix (witness i) r := by
    classical
    by_contra none
    push Not at none
    exact no ((models_iff _ _).mpr none)
  obtain ⟨r,used,bad⟩ := found
  refine ⟨r,used,bad,fun x hx => ?_⟩
  have fixed := (models_iff _ _).mp ((rep _).mpr (witnesses_repaired i x hx)) r used
  by_contra missing
  have agree : ∀ y ∈ CNF.vars ([r] : Formula), witness i y = flipAt (witness i) x y := by
    intro y hy
    have notX : y ≠ x := fun same => missing (by simpa [vars_cons,same] using hy)
    simp [flipAt,assignAt,notX]
  have good : CNF.evalNAE (flipAt (witness i) x) [r] = true :=
    (models_iff _ _).mpr (fun s hs => (List.mem_singleton.mp hs).symm ▸ fixed)
  have before : CNF.evalNAE (witness i) [r] = true := (CNF.evalNAE_congr agree).trans good
  exact bad ((models_iff _ _).mp before r List.mem_cons_self)

private theorem hit_le_literal_count (f : Formula) (x : Nat) :
    (hitRows f x).length ≤ f.vars.count x := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons r tail ih =>
    rw [vars_cons,List.count_append]
    by_cases used : carries x r = true
    · have one : 0 < (r.map Prod.fst).count x := List.count_pos_iff.mpr (List.contains_iff_mem.mp used)
      simp only [hitRows,List.filter_cons,used,ite_true,List.length_cons] at *
      omega
    · simp only [hitRows,List.filter_cons,used,Bool.false_eq_true,ite_false] at *
      omega

private theorem count_of_two_rows {f : Formula} {r s : Row} (hr : r ∈ f) (hs : s ∈ f)
    (distinct : r ≠ s) {x : Nat} (hx : x ∈ r.map Prod.fst) (hy : x ∈ s.map Prod.fst) :
    2 ≤ f.vars.count x := by
  have rows : ([r,s] : Formula).Subperm (hitRows f x) := by
    apply List.subperm_of_subset (by simp [distinct])
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact mem_hitRows.mpr ⟨hr,List.contains_iff_mem.mpr hx⟩
    · exact mem_hitRows.mpr ⟨hs,List.contains_iff_mem.mpr hy⟩
  exact rows.length_le.trans (hit_le_literal_count f x)

/-- Any signed NAE formula expressing the entire projected relation must
duplicate each surviving name. The proof applies to arbitrary widths and
allows repeated literals and rows. -/
theorem linear_projection_lower_bound (g : Formula)
    (rep : ∀ a, g.evalNAE a = true ↔ boundary a) :
    3 ≤ g.length ∧ ∀ x < 6, 2 ≤ g.vars.count x := by
  obtain ⟨r,hr,missR,scopeR⟩ := rejecting_row_of_witness rep 0
  obtain ⟨s,hs,missS,scopeS⟩ := rejecting_row_of_witness rep 1
  obtain ⟨t,ht,missT,scopeT⟩ := rejecting_row_of_witness rep 2
  have rs : r ≠ s := by
    intro same
    subst s
    have eq : witness 0 2 = witness 1 2 :=
      rejections_agree_or_flip missR missS (scopeR 0 (by decide)) (scopeR 2 (by decide)) rfl
    exact Bool.false_ne_true eq.symm
  have rt : r ≠ t := by
    intro same
    subst t
    have eq : witness 0 2 = witness 2 2 :=
      rejections_agree_or_flip missR missT (scopeR 0 (by decide)) (scopeR 2 (by decide)) rfl
    exact Bool.false_ne_true eq.symm
  have st : s ≠ t := by
    intro same
    subst t
    have eq : witness 1 1 = witness 2 1 :=
      rejections_agree_or_flip missS missT (scopeS 4 (by decide)) (scopeS 1 (by decide)) rfl
    exact Bool.false_ne_true eq
  constructor
  · have three : ([r,s,t] : Formula).Subperm g :=
      List.subperm_of_subset (by simp [rs,rt,st]) (by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption)
    exact three.length_le
  · intro x small
    have candidates : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl
    · exact count_of_two_rows hr hs rs (scopeR 0 (by decide)) (scopeS 0 (by decide))
    · exact count_of_two_rows hr hs rs (scopeR 1 (by decide)) (scopeS 1 (by decide))
    · exact count_of_two_rows hr ht rt (scopeR 2 (by decide)) (scopeT 2 (by decide))
    · exact count_of_two_rows hr ht rt (scopeR 3 (by decide)) (scopeT 3 (by decide))
    · exact count_of_two_rows hs ht st (scopeS 4 (by decide)) (scopeT 4 (by decide))
    · exact count_of_two_rows hs ht st (scopeS 5 (by decide)) (scopeT 5 (by decide))

theorem linear_projection_twelve_literals (g : Formula)
    (rep : ∀ a, g.evalNAE a = true ↔ boundary a) : 12 ≤ g.vars.length := by
  have counts := (linear_projection_lower_bound g rep).2
  have sub : ([0,0,1,1,2,2,3,3,4,4,5,5] : List Nat).Subperm g.vars := by
    apply List.subperm_iff_count.mpr
    intro x
    by_cases inside : x < 6
    · have bound := counts x inside
      have candidates : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
      rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl <;> exact bound
    · have missing : x ∉ ([0,0,1,1,2,2,3,3,4,4,5,5] : List Nat) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      rw [List.count_eq_zero_of_not_mem missing]
      exact Nat.zero_le _
  exact sub.length_le

theorem linear_projection_bound_is_sharp :
    (∀ a, (projectByPairs source 6).evalNAE a = true ↔ boundary a) ∧
    (projectByPairs source 6).length = 3 ∧ (projectByPairs source 6).vars.length = 12 := by
  refine ⟨fun a => project_by_pairs_exact ?_ ?_ 6 a,by decide,by decide⟩
  · unfold DistinctNames source
    decide
  · unfold Wide source
    decide

#print axioms linear_projection_lower_bound
#print axioms linear_projection_twelve_literals
#print axioms linear_projection_bound_is_sharp

end CanonicalResidual.NAE.LowOccurrence.ThreeArm

