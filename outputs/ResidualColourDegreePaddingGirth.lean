import ResidualColourDegreePaddingTemplate

namespace CanonicalResidual.ColourApexFold

structure ShortCycleFree (g : Graph) : Prop where
  noLoop : SquareParityPadding.Loopless g
  noTriangle : ∀ {a b c}, adjacent g a b = true → adjacent g b c = true → adjacent g c a = true → False
  noSquare : ∀ {a b c d}, a ≠ c → b ≠ d → adjacent g a b = true → adjacent g b c = true →
    adjacent g c d = true → adjacent g d a = true → False

private theorem normalized_idempotent (g : Graph) : PairQuotient.normalize (PairQuotient.normalize g) =
    PairQuotient.normalize g := by
  change (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent (PairQuotient.normalize g) e.1 e.2)) =
    (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent g e.1 e.2))
  apply congrArg (fun es => (g.1,es))
  apply List.filter_congr
  intro e present
  obtain ⟨x,y,_⟩ := PairQuotient.mem_pool.mp present
  exact PairQuotient.normalize_adjacent x y

private theorem opposite_distinct {g : Graph} {a b c d : Nat}
    (used : (a,b,c,d) ∈ SquareParity.squares g) : a ≠ c ∧ b ≠ d := by
  obtain ⟨x,_,rest⟩ := List.mem_flatMap.mp used
  obtain ⟨y,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨z,hz,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have xz : x < z := of_decide_eq_true (List.mem_filter.mp hz).2
  have last := (List.mem_filter.mp hq).2
  simp only [SquareParity.closes,Bool.and_eq_true_iff] at last
  exact ⟨xz.ne,(of_decide_eq_true last.1.1.1).ne⟩

theorem ShortCycleFree.normalized_fixed {g : Graph} (free : ShortCycleFree g) :
    let h := PairQuotient.normalize g
    OrientationFeedback.run h = some h := by
  have source {a b : Nat} (ha : a ∈ (PairQuotient.normalize g).1) (hb : b ∈ (PairQuotient.normalize g).1)
      (edge : adjacent (PairQuotient.normalize g) a b = true) : adjacent g a b = true :=
    (PairQuotient.normalize_adjacent (g := g) ha hb).symm.trans edge
  apply OrientationFeedback.fixed_without_faces _ (normalized_idempotent g)
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨v,hv,self⟩ := List.any_eq_true.mp yes
    have loop := (adjacent_iff.mp (source hv hv self)).elim id id
    exact free.noLoop (v,v) loop rfl
  · apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,b,c⟩ used
    obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp used
    obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp rest
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    obtain ⟨vMem,_⟩ := List.mem_filter.mp hv
    obtain ⟨wMem,uw⟩ := List.mem_filter.mp hw
    obtain ⟨wNear,_⟩ := List.mem_filter.mp wMem
    obtain ⟨entryV,uv⟩ := mem_shadows.mp vMem
    obtain ⟨entryW,vw⟩ := mem_shadows.mp wNear
    exact free.noTriangle (source hu entryV uv) (source entryV entryW vw)
      ((adjacent_symm _ _ _).trans (source hu entryW uw))
  · apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,b,c,d⟩ used
    obtain ⟨ha,hb,hc,hd,ab,bc,cd,da⟩ := SquareParity.square_facts used
    obtain ⟨ac,bd⟩ := opposite_distinct used
    exact free.noSquare ac bd (source ha hb ab) (source hb hc bc) (source hc hd cd) (source hd ha da)

theorem neighbours_normalized {g : Graph} {x : Nat} (hx : x ∈ g.1) :
    TwoPortProjection.Discovery.neighbours (PairQuotient.normalize g) x =
      TwoPortProjection.Discovery.neighbours g x := by
  apply List.filter_congr
  intro y used
  rw [PairQuotient.normalize_adjacent hx (List.mem_dedup.mp used)]

namespace DegreePaddingTemplate

theorem dimensions (d : Nat) : (graph d).1.length = 2*span d ∧ (graph d).2.length = span d*d := by
  have rows (xs : List Nat) :
      (xs.flatMap fun x => (List.range d).map fun i => (x,right d x i)).length = xs.length*d := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  exact ⟨List.length_range,by simpa only [graph,edges,List.length_range] using rows (List.range (span d))⟩

theorem short_cycle_free (d : Nat) : ShortCycleFree (graph d) :=
  ⟨graph_loopless d,no_triangle,no_square⟩

theorem joint_fixed (cap : Nat) :
    let h := PairQuotient.normalize (graph (cap+2))
    OrientationFeedback.run h = some h ∧ TwoPortProjection.Discovery.step cap h = some h := by
  refine ⟨(short_cycle_free (cap+2)).normalized_fixed,?_⟩
  apply TwoPortProjection.Discovery.degree_forces_fixed
  intro x used
  have hg : x ∈ (graph (cap+2)).1 := used
  rw [neighbours_normalized hg]
  exact min_degree (cap+2) x hg

theorem joint_fixed_colourable (cap : Nat) : Colourable (PairQuotient.normalize (graph (cap+2))) 3 :=
  (PairQuotient.normalize_exact _ 3).mpr ⟨_,proper_from_root (cap+2) 0⟩

end DegreePaddingTemplate

end CanonicalResidual.ColourApexFold
