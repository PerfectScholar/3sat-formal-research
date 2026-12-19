import ResidualScopeGuardStarPooledUnitsNative

/-! A small-component binary frame that cannot seed a pooled unary round. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.QuietFrame

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem)

def Touch (r s : Clause Nat) : Prop := ∃ v ∈ support r, v ∈ support s

theorem Touch.symm {r s : Clause Nat} : Touch r s → Touch s r :=
  fun ⟨v,hr,hs⟩ => ⟨v,hs,hr⟩

def IsUnit (g : CNF Nat) (v : Nat) : Prop := ∃ b, [(v,b)] ∈ base g

structure Layout (g : CNF Nat) : Prop where
  arity : ∀ r ∈ g, r.length = (support r).card
  nonempty : ∀ r ∈ base g, (support r).Nonempty
  linear : ∀ r ∈ base g, ∀ s ∈ base g, r ≠ s → (support r ∩ support s).card ≤ 1
  partner : ∀ r ∈ base g, ∀ s ∈ base g, ∀ t ∈ base g,
    r ≠ s → r ≠ t → Touch r s → Touch r t → s = t
  unitIsolated : ∀ r ∈ base g, ∀ s ∈ base g, r ≠ s → r.length = 1 → ¬ Touch r s
  uniqueUnit : ∀ l k : Literal Nat, [l] ∈ base g → [k] ∈ base g → l = k
  separated : ∀ q ∈ g, 2 < q.length → ∀ r ∈ base g, ∀ s ∈ base g, r = s ∨ Touch r s →
    ∀ x ∈ support r ∩ support q, ∀ y ∈ support s ∩ support q, x = y

def Separated (g : CNF Nat) (pins : Finset Nat) : Prop :=
  ∀ r ∈ base g, ∀ s ∈ base g, r = s ∨ Touch r s →
    ∀ x ∈ support r ∩ pins, ∀ y ∈ support s ∩ pins, x = y

private def Private (g : CNF Nat) (r : Clause Nat) (v : Nat) : Prop :=
  ∀ s ∈ base g, r ≠ s → v ∉ support s

private theorem share_only {g : CNF Nat} (h : Layout g) {r s : Clause Nat}
    (hr : r ∈ base g) (hs : s ∈ base g) (apart : r ≠ s)
    {x y : Nat} (xr : x ∈ support r) (xs : x ∈ support s)
    (yr : y ∈ support r) (ys : y ∈ support s) : x = y := by
  by_contra different
  have both := Finset.one_lt_card.mpr ⟨x,Finset.mem_inter.mpr ⟨xr,xs⟩,
    y,Finset.mem_inter.mpr ⟨yr,ys⟩,different⟩
  exact (not_lt_of_ge (h.linear r hr s hs apart)) both

theorem extend_base_uniform {g : CNF Nat} (h : Layout g) (pins : Finset Nat)
    (spaced : Separated g pins) (unforced : ∀ v ∈ pins, ¬ IsUnit g v) :
    ∃ outside : Nat → Bool, ∀ seed : Nat → Bool,
      (base g).eval (fun v => if v ∈ pins then seed v else outside v) = true := by
  classical
  let Row := {r : Clause Nat // r ∈ base g}
  have available (r : Row) : ∃ l ∈ r.1, l.1 ∉ pins := by
    by_contra no
    have forced : support r.1 ⊆ pins := by
      intro v hv
      obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
      by_contra outside
      exact no ⟨l,hl,outside⟩
    obtain ⟨v,hv⟩ := h.nonempty r.1 r.2
    have sub : support r.1 ⊆ {v} := by
      intro x hx
      exact Finset.mem_singleton.mpr
        (spaced r.1 r.2 r.1 r.2 (.inl rfl) x (Finset.mem_inter.mpr ⟨hx,forced hx⟩)
          v (Finset.mem_inter.mpr ⟨hv,forced hv⟩))
    have size : r.1.length = 1 := by
      rw [h.arity r.1 (base_subset g r.2)]
      exact Nat.le_antisymm
        (by simpa using Finset.card_le_card sub) (Finset.card_pos.mpr ⟨v,hv⟩)
    obtain ⟨l,e⟩ := List.length_eq_one_iff.mp size
    have value : v = l.1 := by simpa [e,support] using hv
    have unit : IsUnit g v := ⟨l.2,by simpa [value] using e ▸ r.2⟩
    exact unforced v (forced hv) unit
  have chooseLit (r : Row) :
      ∃ l ∈ r.1, l.1 ∉ pins ∧
        ((∃ k ∈ r.1, k.1 ∉ pins ∧ Private g r.1 k.1) → Private g r.1 l.1) := by
    by_cases yes : ∃ k ∈ r.1, k.1 ∉ pins ∧ Private g r.1 k.1
    · obtain ⟨k,hk,free,own⟩ := yes
      exact ⟨k,hk,free,fun _ => own⟩
    · obtain ⟨l,hl,free⟩ := available r
      exact ⟨l,hl,free,fun found => (yes found).elim⟩
  choose pick picked using chooseLit
  have occurs (r : Row) : (pick r).1 ∈ support r.1 := support_mem.mpr ⟨_,(picked r).1,rfl⟩
  have otherPinned {r s : Row} (different : r.1 ≠ s.1) (same : (pick r).1 = (pick s).1) :
      ∃ w ∈ support r.1, w ≠ (pick r).1 ∧ w ∈ pins := by
    have rs : Touch r.1 s.1 := ⟨_,occurs r,same.symm ▸ occurs s⟩
    have more : 1 < (support r.1).card := by
      have positive := Finset.card_pos.mpr (h.nonempty _ r.2)
      have notOne : (support r.1).card ≠ 1 :=
        fun size => h.unitIsolated _ r.2 _ s.2 different
          ((h.arity _ (base_subset g r.2)).trans size) rs
      omega
    have other : ∃ w ∈ support r.1, w ≠ (pick r).1 := by
      by_contra! absent
      have small : support r.1 ⊆ {(pick r).1} := fun w hw => Finset.mem_singleton.mpr (absent w hw)
      have := Finset.card_le_card small
      simp at this
      omega
    obtain ⟨w,hw,apart⟩ := other
    refine ⟨w,hw,apart,?_⟩
    have leaf : Private g r.1 w := by
      intro t ht ne present
      have eq := h.partner _ r.2 _ s.2 _ ht different ne rs ⟨w,hw,present⟩
      subst t
      exact apart (share_only h r.2 s.2 different hw present (occurs r) (same.symm ▸ occurs s))
    by_contra availablePin
    obtain ⟨k,hk,value⟩ := support_mem.mp hw
    have impossible := (picked r).2.2 ⟨k,hk,value.symm ▸ availablePin,value.symm ▸ leaf⟩
    exact impossible s.1 s.2 different (same.symm ▸ occurs s)
  have injective : Function.Injective (fun r : Row => (pick r).1) := by
    intro r s same
    change (pick r).1 = (pick s).1 at same
    apply Subtype.ext
    by_contra different
    change r.1 ≠ s.1 at different
    obtain ⟨v,vr,vAway,vPin⟩ := otherPinned different same
    obtain ⟨w,ws,_,wPin⟩ := otherPinned different.symm same.symm
    have touching : Touch r.1 s.1 := ⟨_,occurs r,same.symm ▸ occurs s⟩
    have eq := spaced _ r.2 _ s.2 (.inr touching)
      v (Finset.mem_inter.mpr ⟨vr,vPin⟩) w (Finset.mem_inter.mpr ⟨ws,wPin⟩)
    exact vAway (share_only h r.2 s.2 different vr (eq.symm ▸ ws) (occurs r) (same.symm ▸ occurs s))
  let outside (v : Nat) : Bool :=
    if some : ∃ r : Row, (pick r).1 = v then (pick some.choose).2 else false
  refine ⟨outside,fun seed => (CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  let q : Row := ⟨r,hr⟩
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨pick q,(picked q).1,?_⟩
  have seen : ∃ t : Row, (pick t).1 = (pick q).1 := ⟨q,rfl⟩
  have same : seen.choose = q := injective seen.choose_spec
  simp [outside,(picked q).2.1,seen,same]

theorem extend_base {g : CNF Nat} (h : Layout g) (pins : Finset Nat)
    (spaced : Separated g pins) (unforced : ∀ v ∈ pins, ¬ IsUnit g v) (seed : Nat → Bool) :
    ∃ a : Nat → Bool, (base g).eval a = true ∧ ∀ v ∈ pins, a v = seed v := by
  obtain ⟨outside,fill⟩ := extend_base_uniform h pins spaced unforced
  exact ⟨fun v => if v ∈ pins then seed v else outside v,fill seed,fun _ hv => ite_eq_left hv⟩

private theorem separated_subset {g : CNF Nat} (h : Layout g) {q : Clause Nat} (hq : q ∈ g) (wide : 2 < q.length)
    {pins : Finset Nat} (inside : pins ⊆ support q) : Separated g pins := by
  intro r hr s hs near x hx y hy
  obtain ⟨xr,xp⟩ := Finset.mem_inter.mp hx
  obtain ⟨ys,yp⟩ := Finset.mem_inter.mp hy
  exact h.separated q hq wide r hr s hs near
    x (Finset.mem_inter.mpr ⟨xr,inside xp⟩) y (Finset.mem_inter.mpr ⟨ys,inside yp⟩)

theorem targets_only_old_units {g : CNF Nat} (h : Layout g) {q : Clause Nat} (hq : q ∈ g)
    (wide : 2 < q.length) {l : Literal Nat} (present : l ∈ targets (GuardImplicationTable.build (base g)) q) :
    [l] ∈ base g := by
  classical
  obtain ⟨inside,entails⟩ := targets_iff.mp present
  by_contra new
  have reserve : ∃ k ∈ q, k.1 ≠ l.1 ∧ ¬ IsUnit g k.1 := by
    by_contra! absent
    let v := if h : ∃ w, IsUnit g w then h.choose else l.1
    have onlyUnit (w : Nat) (fixed : IsUnit g w) : w = v := by
      have existsUnit : ∃ w, IsUnit g w := ⟨w,fixed⟩
      obtain ⟨bit,hit⟩ := fixed
      obtain ⟨other,listed⟩ := existsUnit.choose_spec
      simpa only [v,dite_eq_left existsUnit] using congrArg Prod.fst (h.uniqueUnit _ _ hit listed)
    have sub : support q ⊆ {l.1,v} := by
      intro w hw
      obtain ⟨k,hk,rfl⟩ := support_mem.mp hw
      rcases eq_or_ne k.1 l.1 with same | different
      · simp [same]
      · simp [onlyUnit _ (absent k hk different)]
    have small := (Finset.card_le_card sub).trans (DistinctSupports.card_pair l.1 v)
    rw [← h.arity q hq] at small
    omega
  obtain ⟨k,hk,apart,free⟩ := reserve
  let seed (w : Nat) := if w = k.1 then k.2 else !l.2
  have kOccurs : k.1 ∈ support q := support_mem.mpr ⟨k,hk,rfl⟩
  have lOccurs : l.1 ∈ support q := support_mem.mpr ⟨l,inside,rfl⟩
  have counter : ∃ a : Nat → Bool, (base g).eval a = true ∧ a k.1 = k.2 ∧ a l.1 ≠ l.2 := by
    by_cases fixed : IsUnit g l.1
    · let pins : Finset Nat := {k.1}
      have hpin : pins ⊆ support q := by simpa [pins] using kOccurs
      obtain ⟨a,model,agrees⟩ := extend_base h pins (separated_subset h hq wide hpin)
        (by simpa [pins] using free) seed
      obtain ⟨bit,hit⟩ := fixed
      have av : a l.1 = bit := by
        simpa [Clause.eval_cons,Literal.eval] using (CNF.eval_eq_true_iff ..).mp model _ hit
      refine ⟨a,model,by simpa [seed] using agrees k.1 (by simp [pins]),?_⟩
      intro bad
      have same : (l.1,bit) = l := Prod.ext rfl (av.symm.trans bad)
      exact new (same ▸ hit)
    · let pins : Finset Nat := {k.1,l.1}
      have hpin : pins ⊆ support q := by
        intro w hw
        simpa [pins] using (show w = k.1 ∨ w = l.1 by simpa [pins] using hw).elim
          (fun eq => eq.symm ▸ kOccurs) (fun eq => eq.symm ▸ lOccurs)
      obtain ⟨a,model,agrees⟩ := extend_base h pins (separated_subset h hq wide hpin)
        (by simpa [pins] using And.intro free fixed) seed
      refine ⟨a,model,by simpa [seed] using agrees k.1 (by simp [pins]),?_⟩
      have bit : a l.1 = !l.2 := by simpa [seed,Ne.symm apart] using agrees l.1 (by simp [pins])
      cases v : l.2 <;> simp [bit,v]
  obtain ⟨a,model,yes,no⟩ := counter
  exact no (beq_iff_eq.mp (entails k hk a model (beq_iff_eq.mpr yes)))

theorem compress_subframe {g : CNF Nat} (h : Layout g) : compress g ⊆ base g := by
  intro r hr
  obtain ⟨q,hq,used⟩ := List.mem_flatMap.mp hr
  by_cases small : q.length ≤ 2
  · have same : r = q := by simpa [compressRow,LocalBinary.isBinary,small] using used
    subst r
    exact List.mem_filter.mpr ⟨hq,decide_eq_true small⟩
  · have split : r ∈ (targets (GuardImplicationTable.build (base g)) q).map (fun l => [l]) := by
      simpa [compressRow,LocalBinary.isBinary,small] using used
    obtain ⟨l,hit,rfl⟩ := List.mem_map.mp split
    exact targets_only_old_units h hq (Nat.lt_of_not_ge small) hit

theorem repeated_rows {g : CNF Nat} (h : Layout g) (n : Nat) (r : Clause Nat) :
    r ∈ ((fun (f : CNF Nat) => f ++ compress f)^[n] g) ↔ r ∈ g := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [List.mem_append]
    refine ⟨fun used => used.elim (fun old => (ih r).mp old) ?_,fun known => .inl ((ih r).mpr known)⟩
    intro learned
    exact base_subset g (compress_subframe h (compress_mono (fun _ seen => (ih _).mp seen) learned))

theorem repeated_pass_live {g : CNF Nat} (h : Layout g) (n : Nat) :
    TwoSAT.solve (compress ((fun (f : CNF Nat) => f ++ compress f)^[n] g)) = true := by
  obtain ⟨a,model,_⟩ := extend_base h ∅ (by simp [Separated]) (by simp) (fun _ => false)
  refine (TwoSAT.solve_eq_true_iff _).mpr ⟨compress_binary _,a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp model r
    (compress_subframe h (compress_mono (fun _ seen => (repeated_rows h n _).mp seen) hr))

theorem refute_false {g : CNF Nat} (h : Layout g) : refute g = false := by
  have live : TwoSAT.solve (pooled g) = true := repeated_pass_live h 1
  simp [refute,live]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.QuietFrame
