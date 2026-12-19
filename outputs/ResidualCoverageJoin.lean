import ResidualCoverageMask
import ResidualSplitNativeProjection

/-! One bridge clause joins two copies without repairing their coverage deficit. -/
namespace CanonicalResidual.CoverageJoin

open Cslib.Logic.PL Finset Phase Separator

def even : Nat ↪ Nat := ⟨fun v => 2*v, by intro a b h; change 2*a = 2*b at h; omega⟩
def odd : Nat ↪ Nat := ⟨fun v => 2*v+1, by intro a b h; change 2*a+1 = 2*b+1 at h; omega⟩
def bridge : Row := {(0,true),(1,true),(3,true)}

def joined (g : Key) : Key := rename even g ∪ (rename odd g ∪ {bridge})

theorem vars_rename (e : Nat ↪ Nat) (g : Key) : vars (rename e g) = (vars g).map e := by
  ext v
  constructor
  · intro used
    obtain ⟨r,hr,s,h⟩ := mem_vars.mp used
    obtain ⟨source,known,rfl⟩ := mem_rename.mp hr
    obtain ⟨l,hl,eq⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨l.1,mem_vars.mpr ⟨source,known,l.2,hl⟩,congrArg Prod.fst eq⟩
  · intro used
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp used
    obtain ⟨r,hr,s,lit⟩ := mem_vars.mp hx
    exact mem_vars.mpr ⟨r.map (litMap e),mem_rename.mpr ⟨r,hr,rfl⟩,s,(mem_mapped_lit e x s).mpr lit⟩

theorem vars_union (g h : Key) : vars (g ∪ h) = vars g ∪ vars h := by
  ext v
  simp only [mem_vars,Finset.mem_union]
  constructor
  · rintro ⟨r,side | side,s,lit⟩
    · exact Or.inl ⟨r,side,s,lit⟩
    · exact Or.inr ⟨r,side,s,lit⟩
  · rintro (⟨r,side,s,lit⟩ | ⟨r,side,s,lit⟩)
    · exact ⟨r,Or.inl side,s,lit⟩
    · exact ⟨r,Or.inr side,s,lit⟩

theorem even_odd_disjoint (g : Key) : Disjoint ((vars g).map even) ((vars g).map odd) := by
  apply Finset.disjoint_left.mpr
  intro v left right
  obtain ⟨a,_,eq⟩ := Finset.mem_map.mp left
  obtain ⟨b,_,other⟩ := Finset.mem_map.mp right
  change 2*a = v at eq
  change 2*b+1 = v at other
  omega

theorem vars_joined (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g) :
    vars (joined g) = (vars g).map even ∪ (vars g).map odd := by
  have bracket : vars ({bridge} : Key) = {0,1,3} := by decide
  rw [joined,vars_union,vars_union,vars_rename,vars_rename,bracket,← Finset.union_assoc]
  apply Finset.union_eq_left.mpr
  intro v used
  simp only [Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨0,zero,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨0,zero,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨1,one,rfl⟩)

private theorem names_in_rename {g : Key} {r : Row} {e : Nat ↪ Nat} (found : r ∈ rename e g) :
    Obligation.names r ⊆ (vars g).map e := by
  intro v seen
  obtain ⟨s,lit⟩ := Obligation.mem_names.mp seen
  exact (vars_rename e g) ▸ (mem_vars.mpr ⟨r,found,s,lit⟩)

theorem scoped_joined (g : Key) :
    CoverageMask.Scoped (joined g) ((vars g).map even) ((vars g).map odd) {0,1,3} := by
  intro r seen
  change r ∈ rename even g ∪ (rename odd g ∪ {bridge}) at seen
  rcases Finset.mem_union.mp seen with left | rest
  · exact Or.inl (names_in_rename left)
  rcases Finset.mem_union.mp rest with right | middle
  · exact Or.inr (Or.inl (names_in_rename right))
  obtain rfl := Finset.mem_singleton.mp middle
  exact Or.inr (Or.inr (by decide))

private theorem two_sizes (n : Nat) (large : 18 ≤ n) : 2*n+1 < 2^(n-5) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 18+k.succ-5 = (18+k-5)+1 by omega,pow_succ]
    omega

theorem vars_joined_card (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g) :
    (vars (joined g)).card = 2*(vars g).card := by
  rw [vars_joined g zero one,Finset.card_union_of_disjoint (even_odd_disjoint g),
    Finset.card_map,Finset.card_map]
  omega

private theorem bridge_too_small (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g)
    (large : 18 ≤ (vars g).card) :
    TailCoverage.cap (joined g) + 5 < (vars g).card := by
  have bound : 2^TailCoverage.cap (joined g) ≤ 2*(vars g).card+1 := by
    rw [TailCoverage.cap,vars_joined_card g zero one]
    exact Nat.log2_self_le (by omega)
  have strict := two_sizes _ large
  by_contra h
  have order : (vars g).card-5 ≤ TailCoverage.cap (joined g) := by omega
  have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) order
  omega

private theorem big_sides (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g) (large : 18 ≤ (vars g).card) :
    TailCoverage.cap (joined g) + ({0,1,3} : Finset Nat).card + 2 < (vars (joined g) ∩ (vars g).map even).card ∧
    TailCoverage.cap (joined g) + ({0,1,3} : Finset Nat).card + 2 < (vars (joined g) ∩ (vars g).map odd).card := by
  have cap := bridge_too_small g zero one large
  rw [vars_joined g zero one,Finset.inter_eq_right.mpr Finset.subset_union_left,
    Finset.inter_eq_right.mpr Finset.subset_union_right,Finset.card_map,Finset.card_map]
  have k : ({0,1,3} : Finset Nat).card = 3 := by decide
  omega

theorem queries_skip (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g) (large : 18 ≤ (vars g).card)
    (p : Nat × Nat) (active : p.1 ∈ vars (joined g)) :
    TailCoverage.query (TailCoverage.cap (joined g)) (joined g) p = none := by
  obtain ⟨L,R⟩ := big_sides g zero one large
  exact CoverageMask.skip _ p _ _ _ (even_odd_disjoint g) (scoped_joined g)
    (vars_joined g zero one).le active L R

theorem no_signed_edges (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g)
    (large : 18 ≤ (vars g).card) (s : Bool) : SignedPlan.edges (joined g) s = ∅ := by
  obtain ⟨L,R⟩ := big_sides g zero one large
  exact CoverageMask.no_signed _ _ _ _ (even_odd_disjoint g) (scoped_joined g)
    (vars_joined g zero one).le L R s

theorem rename_broadcast {g : Key} {a b : Nat} {s : Bool} (e : Nat ↪ Nat)
    (broadcast : SignedBroadcast g a b s) : SignedBroadcast (rename e g) (e a) (e b) s := by
  refine ⟨fun h => broadcast.1 (e.injective h),?_,?_,?_⟩
  · rw [vars_rename]; exact Finset.mem_map.mpr ⟨a,broadcast.2.1,rfl⟩
  · rw [vars_rename]; exact Finset.mem_map.mpr ⟨b,broadcast.2.2.1,rfl⟩
  · intro v live noA noB
    rw [vars_rename] at live
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp live
    exact mem_rename.mpr ⟨_,broadcast.2.2.2 w hw (fun eq => noA (congrArg e eq))
      (fun eq => noB (congrArg e eq)),by simp [busRow,litMap]; rfl⟩

theorem absorbs_broadcast {f g : Key} {inside : Finset Nat} {a b x : Nat} {s : Bool}
    (included : g ⊆ f) (wire : SignedBroadcast g a b s) (large : 2 < (vars g).card)
    (closed : IsBoundary f ∅ inside) (starts : x ∈ vars g) (enters : x ∈ inside) :
    vars g ⊆ inside := by
  have small : ({a,b} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨w,live,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt large)
  have wa : w ≠ a := fun eq => missing (Finset.mem_insert.mpr (Or.inl eq))
  have wb : w ≠ b := fun eq => missing (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr eq)))
  have nearby := included (wire.2.2.2 w live wa wb)
  have aIn : a ∈ inside := by
    by_cases first : x = a
    · exact first ▸ enters
    by_cases last : x = b
    · exact extend_inside closed nearby (p := (b,true)) (q := (a,true))
        (by simp [busRow]) (by simp [busRow]) (last ▸ enters) (by simp)
    exact extend_inside closed (included (wire.2.2.2 x starts first last)) (p := (x,s)) (q := (a,true))
      (by simp [busRow]) (by simp [busRow]) enters (by simp)
  intro v used
  by_cases first : v = a
  · exact first.symm ▸ aIn
  by_cases last : v = b
  · exact last.symm ▸ extend_inside closed nearby (p := (a,true)) (q := (b,true))
      (by simp [busRow]) (by simp [busRow]) aIn (by simp)
  exact extend_inside closed (included (wire.2.2.2 v used first last)) (p := (a,true)) (q := (v,s))
    (by simp [busRow]) (by simp [busRow]) aIn (by simp)

theorem one_component_of_link {f g h : Key} {a b c d : Nat} {s t : Bool}
    (left : g ⊆ f) (right : h ⊆ f) (names : vars f = vars g ∪ vars h)
    (wireL : SignedBroadcast g a b s) (wireR : SignedBroadcast h c d t)
    (largeL : 2 < (vars g).card) (largeR : 2 < (vars h).card)
    {r : Row} (link : r ∈ f) {p q : Literal Nat}
    (hp : p ∈ r) (hq : q ∈ r) (pLive : p.1 ∈ vars g) (qLive : q.1 ∈ vars h) :
    Components.blocks f = {vars f} := by
  have whole (v : Nat) (active : v ∈ vars f) : component f ∅ v = vars f := by
    let inside := component f ∅ v
    have closed : IsBoundary f ∅ inside := Components.closed_at active
    have start : v ∈ inside := component_seed _ _ _
    have absorbL : ∀ x ∈ vars g, x ∈ inside → vars g ⊆ inside :=
      fun _ hx => absorbs_broadcast left wireL largeL closed hx
    have absorbR : ∀ x ∈ vars h, x ∈ inside → vars h ⊆ inside :=
      fun _ hx => absorbs_broadcast right wireR largeR closed hx
    have filled : vars g ⊆ inside ∧ vars h ⊆ inside := by
      rcases Finset.mem_union.mp (names ▸ active) with l | r
      · have L := absorbL v l start
        exact ⟨L,absorbR _ qLive (extend_inside closed link hp hq (L pLive) (by simp))⟩
      · have R := absorbR v r start
        exact ⟨absorbL _ pLive (extend_inside closed link hq hp (R qLive) (by simp)),R⟩
    apply Finset.Subset.antisymm (Components.component_within active)
    rw [names]
    exact Finset.union_subset filled.1 filled.2
  ext S
  constructor
  · intro listed
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp listed
    exact Finset.mem_singleton.mpr (whole v hv)
  · intro listed
    obtain rfl := Finset.mem_singleton.mp listed
    have active := Separator.vars_mono left pLive
    exact Finset.mem_image.mpr ⟨p.1,active,whole _ active⟩

theorem joined_component (g : Key) (zero : 0 ∈ vars g) (one : 1 ∈ vars g)
    (many : 2 < (vars g).card) {a b : Nat} {s : Bool} (wire : SignedBroadcast g a b s) :
    Components.blocks (joined g) = {vars (joined g)} := by
  have left : rename even g ⊆ joined g := Finset.subset_union_left
  have right : rename odd g ⊆ joined g := fun _ present =>
    Finset.mem_union_right _ (Finset.mem_union_left _ present)
  have zeroLive : 0 ∈ vars (rename even g) := by rw [vars_rename]; exact Finset.mem_map.mpr ⟨0,zero,rfl⟩
  have oneLive : 1 ∈ vars (rename odd g) := by rw [vars_rename]; exact Finset.mem_map.mpr ⟨0,zero,rfl⟩
  have bridgeOn : bridge ∈ joined g := Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have names : vars (joined g) = vars (rename even g) ∪ vars (rename odd g) := by
    rw [vars_joined g zero one,vars_rename,vars_rename]
  exact one_component_of_link left right names (rename_broadcast even wire) (rename_broadcast odd wire)
    (by simpa [vars_rename] using many) (by simpa [vars_rename] using many) bridgeOn
    (p := (0,true)) (q := (1,true)) (by decide) (by decide) zeroLive oneLive

theorem joined_sat_to (g : Key) : Sat (joined g) → Sat g := by
  rintro ⟨a,model⟩
  exact ⟨a ∘ even,(holds_rename even g a).mp (fun r hr => model r (Finset.mem_union_left _ hr))⟩

theorem joined_holds {g : Key} {a : Nat → Bool} (source : Holds a g) (atZero : a 0 = true) :
    Holds (fun v => a (v/2)) (joined g) := by
  let b (v : Nat) := a (v/2)
  have left : b ∘ even = a := by funext v; change a ((2*v)/2) = a v; congr 1; omega
  have right : b ∘ odd = a := by funext v; change a ((2*v+1)/2) = a v; congr 1; omega
  intro row seen
  change row ∈ rename even g ∪ (rename odd g ∪ {bridge}) at seen
  rcases Finset.mem_union.mp seen with l | rest
  · exact (holds_rename even g b).mpr (left.symm ▸ source) row l
  rcases Finset.mem_union.mp rest with r | bridgeRow
  · exact (holds_rename odd g b).mpr (right.symm ▸ source) row r
  obtain rfl := Finset.mem_singleton.mp bridgeRow
  exact ⟨(0,true),by decide,atZero⟩

theorem split_at_phase (f : Key) (sat : Sat f) :
    ∃ a, Holds a (SplitSigns.split f) ∧ ∀ l ∈ SplitSigns.phase, a l.1 = l.2 := by
  have nonempty : SplitSigns.phase.Nonempty := by decide
  have ok : check 8 (SplitSigns.split f) SplitSigns.phase =
      some (candidate 8 (SplitSigns.split f) SplitSigns.phase) := by
    simpa [SignedPlan.offer,SplitSigns.plan_split,nonempty] using SplitSigns.offer_split f
  have compactSat := (Phase.check_sound ok).1.mpr ((SplitSigns.split_sat f).mpr sat)
  obtain ⟨a,model⟩ := (Separator.compact_sat _ _).mp compactSat
  have consistent : ¬ Tautological SplitSigns.phase := by decide
  exact ⟨Obligation.overwrite SplitSigns.phase a,
    (holds_restrictPlan _ _ _ consistent).mp model,
    fun _ marked => Obligation.overwrite_lit consistent marked a⟩

theorem joined_split_sat (f : Key) : Sat (joined (SplitSigns.split f)) ↔ Sat f := by
  constructor
  · exact fun h => (SplitSigns.split_sat f).mp (joined_sat_to _ h)
  · intro sat
    obtain ⟨a,model,phase⟩ := split_at_phase f sat
    exact ⟨_,joined_holds model (phase (0,true) (by decide))⟩

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.joined_component
#print axioms CanonicalResidual.CoverageJoin.joined_split_sat
