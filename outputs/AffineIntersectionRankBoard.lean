import AffineIntersectionRankClauses

/-! Transport the intersection bound to affine boards by subtracting a board model. -/
namespace AffineIntersectionRank.Clauses

open AffineScopeJoin AffinePivotDefect AffineVolumeSAT Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

def shiftLiteral (H : Submodule F₂ V) (a : Witness V) (l : V × F₂) : (V ⧸ H) × F₂ :=
  (H.mkQ l.1,l.2-a l.1)

def shiftFormula (H : Submodule F₂ V) (a : Witness V) (f : ClauseSet V) : ClauseSet (V ⧸ H) :=
  f.map fun c => c.map (shiftLiteral H a)

def lift (H : Submodule F₂ V) (a : Witness V) (d : Witness (V ⧸ H)) : Witness V :=
  a + d.comp H.mkQ

theorem lift_injective (H : Submodule F₂ V) (a : Witness V) : Function.Injective (lift H a) := by
  intro d e same
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := H.mkQ_surjective v
  have atU := LinearMap.congr_fun same u
  change a u + d (H.mkQ u) = a u + e (H.mkQ u) at atU
  exact add_left_cancel atU

theorem lift_on_board (H : Submodule F₂ V) (a : Witness V) (d : Witness (V ⧸ H)) :
    (lift H a d).comp H.subtype = a.comp H.subtype := by
  ext v
  have zero : H.mkQ v.val = 0 := (AffineBatchProjection.quotient_eq_zero H v.val).mpr v.property
  change a v.val + d (H.mkQ v.val) = a v.val
  rw [zero,map_zero,add_zero]

theorem lift_covers_board (H : Submodule F₂ V) (a x : Witness V)
    (onBoard : x.comp H.subtype = a.comp H.subtype) :
    ∃ d : Witness (V ⧸ H), lift H a d = x := by
  have hk : H ≤ LinearMap.ker (x-a) := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (LinearMap.congr_fun onBoard (⟨v,hv⟩ : H))
  refine ⟨H.liftQ (x-a) hk,?_⟩
  ext v
  change a v + (x v - a v) = x v
  abel

theorem shifted_literal_exact (H : Submodule F₂ V) (a : Witness V)
    (d : Witness (V ⧸ H)) (l : V × F₂) :
    d (shiftLiteral H a l).1 = (shiftLiteral H a l).2 ↔ lift H a d l.1 = l.2 := by
  change d (H.mkQ l.1) = l.2-a l.1 ↔ a l.1 + d (H.mkQ l.1) = l.2
  rw [eq_sub_iff_add_eq,add_comm (a l.1)]

theorem shifted_rejection_exact (H : Submodule F₂ V) (a : Witness V)
    (d : Witness (V ⧸ H)) (c : Clause V) :
    Rejects (c.map (shiftLiteral H a)) d ↔ Rejects c (lift H a d) := by
  simp only [Rejects,List.forall_mem_map]
  exact forall₂_congr fun l _ => not_congr (shifted_literal_exact H a d l)

theorem shifted_sat (H : Submodule F₂ V) (a : Witness V)
    (d : Witness (V ⧸ H)) (f : ClauseSet V) :
    Satisfied (shiftFormula H a f) d ↔ Satisfied f (lift H a d) := by
  simp only [shiftFormula,Satisfied,List.forall_mem_map]
  apply forall₂_congr
  intro c _
  constructor
  · rintro ⟨l,hl,eq⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact ⟨v,hv,(shifted_literal_exact H a d v).mp eq⟩
  · rintro ⟨l,hl,eq⟩
    exact ⟨_,List.mem_map_of_mem hl,(shifted_literal_exact H a d l).mpr eq⟩

theorem shifted_width (H : Submodule F₂ V) (a : Witness V) (f : ClauseSet V) (k : Nat)
    (width : ∀ c ∈ f,c.length ≤ k) : ∀ c ∈ shiftFormula H a f,c.length ≤ k := by
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  simpa only [List.length_map] using width r hr

theorem board_reduced_exact (H : Submodule F₂ V) (a : Witness V) (f : ClauseSet V) :
    (∃ d : Section (LiveScope (shiftFormula H a f)), Decides (shiftFormula H a f) d) ↔
      ∃ x : Witness V, x.comp H.subtype = a.comp H.subtype ∧ Satisfied f x := by
  rw [reduced_exact]
  constructor
  · rintro ⟨d,ok⟩
    exact ⟨_,lift_on_board H a d,(shifted_sat H a d f).mp ok⟩
  · rintro ⟨x,board,sat⟩
    obtain ⟨d,rfl⟩ := lift_covers_board H a x board
    exact ⟨d,(shifted_sat H a d f).mpr sat⟩

theorem board_reduced_three_le [FiniteDimensional F₂ V] (H : Submodule F₂ V)
    [Fintype (Witness (V ⧸ H))] (a : Witness V) (f : ClauseSet V) (width : ∀ c ∈ f,c.length ≤ 3) :
    Nat.card (Section (LiveScope (shiftFormula H a f))) ≤
      (rejectionIntersections (shiftFormula H a f)).card ^ 24 :=
  reduced_three_le _ (shifted_width H a f 3 width)

theorem board_polynomial_profile_budget [FiniteDimensional F₂ V] (H : Submodule F₂ V)
    [Fintype (Witness (V ⧸ H))] (a : Witness V) (f : ClauseSet V) (width : ∀ c ∈ f,c.length ≤ 3)
    (n d : Nat) (keys : (rejectionIntersections (shiftFormula H a f)).card ≤ (n+1)^d) :
    Nat.card (Section (LiveScope (shiftFormula H a f))) ≤ (n+1)^(d*24) := by
  rw [Nat.pow_mul]
  exact (board_reduced_three_le H a f width).trans (Nat.pow_le_pow_left keys 24)

end AffineIntersectionRank.Clauses

#print axioms AffineIntersectionRank.Clauses.board_reduced_exact
#print axioms AffineIntersectionRank.Clauses.board_reduced_three_le
