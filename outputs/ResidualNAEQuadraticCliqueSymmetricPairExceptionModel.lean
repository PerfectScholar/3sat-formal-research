import ResidualNAEQuadraticCliqueSymmetricPairObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet

open RootDebit (symmetricBias)

set_option maxHeartbeats 1650000

def split (es : List Coupling) (ps : List Key) : Classes :=
  (ps.filter (similar es ps (first ps)),otherClass es ps)

def model (es : List Coupling) (ps : List Key) : Model :=
  let cs := split es ps
  let x := first cs.1
  let y := first cs.2
  (cs,((penalty es x,penalty es y),
    bias es x (second cs.1),bias es y (second cs.2),bias es x y))

theorem split_perm (es : List Coupling) (ps : List Key) : ps.Perm ((split es ps).1++(split es ps).2) :=
  (List.filter_append_perm _ _).symm

theorem split_disjoint (es : List Coupling) (ps : List Key) : (split es ps).1.Disjoint (split es ps).2 := by
  apply List.disjoint_left.mpr
  intro p hp hq
  have yes := (List.mem_filter.mp hp).2
  have no := (List.mem_filter.mp hq).2
  simp [yes] at no

private theorem split_left {es : List Coupling} {ps : List Key} {x : Key} (h : x ∈ (split es ps).1) :
    x ∈ ps ∧ similar es ps (first ps) x = true :=
  List.mem_filter.mp h

private theorem split_right {es : List Coupling} {ps : List Key} {x : Key} (h : x ∈ (split es ps).2) :
    x ∈ ps ∧ similar es ps (first ps) x = false := by
  obtain ⟨present,no⟩ := List.mem_filter.mp h
  exact ⟨present,by simpa using no⟩

private theorem inside_uniform {es : List Coupling} {ps xs : List Key}
    (sym : symmetricBias es ps = true) (sub : xs ⊆ ps)
    (sim : ∀ p ∈ xs, ∀ q ∈ xs, similar es ps p q = true)
    {p q r s : Key} (hp : p ∈ xs) (hq : q ∈ xs) (hr : r ∈ xs) (hs : s ∈ xs)
    (pq : p ≠ q) (rs : r ≠ s) : bias es p q = bias es r s := by
  have center {x a b : Key} (hx : x ∈ xs) (ha : a ∈ xs) (hb : b ∈ xs)
      (xa : x ≠ a) (xb : x ≠ b) : bias es x a = bias es x b := by
    rw [bias_symm sym (sub hx) (sub ha),bias_symm sym (sub hx) (sub hb)]
    exact (similar_iff.mp (sim a ha b hb)).2 x (sub hx) xa xb
  by_cases h : p = r
  · subst r
    exact center hp hq hs pq rs
  · exact (center hp hq hr pq h).trans
      ((bias_symm sym (sub hp) (sub hr)).trans (center hr hp hs (Ne.symm h) rs))

private theorem between_uniform {es : List Coupling} {ps xs ys : List Key}
    (sym : symmetricBias es ps = true) (subx : xs ⊆ ps) (suby : ys ⊆ ps)
    (off : xs.Disjoint ys)
    (sx : ∀ p ∈ xs, ∀ q ∈ xs, similar es ps p q = true)
    (sy : ∀ p ∈ ys, ∀ q ∈ ys, similar es ps p q = true)
    {p q r s : Key} (hp : p ∈ xs) (hq : q ∈ ys) (hr : r ∈ xs) (hs : s ∈ ys) :
    bias es p q = bias es r s := by
  have apart {x y : Key} (hx : x ∈ xs) (hy : y ∈ ys) : x ≠ y := by
    intro eq
    subst y
    exact List.disjoint_left.mp off hx hy
  have step := (similar_iff.mp (sx p hp r hr)).2 q (suby hq) (apart hp hq).symm (apart hr hq).symm
  have step' := (similar_iff.mp (sy q hq s hs)).2 r (subx hr) (apart hr hq) (apart hr hs)
  exact step.trans ((bias_symm sym (subx hr) (suby hq)).trans
      (step'.trans (bias_symm sym (suby hs) (subx hr))))

private theorem samples {xs : List Key} (nd : xs.Nodup)
    {p q : Key} (hp : p ∈ xs) (hq : q ∈ xs) (neq : p ≠ q) :
    first xs ∈ xs ∧ second xs ∈ xs ∧ first xs ≠ second xs := by
  rcases xs with _ | ⟨x,_ | ⟨y,xs⟩⟩
  · cases hp
  · exact (neq ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm)).elim
  · refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    intro e
    change x = y at e
    exact (List.nodup_cons.mp nd).1 (e ▸ List.mem_cons_self)

theorem model_fits {es : List Coupling} {ps : List Key} (sym : symmetricBias es ps = true)
    (nd : ps.Nodup) (stable : Stable es ps) : fits es ps (model es ps) = true := by
  let m := model es ps
  let xs := m.1.1
  let ys := m.1.2
  let subx : xs ⊆ ps := fun _ h => (split_left h).1
  let suby : ys ⊆ ps := fun _ h => (split_right h).1
  have apart : xs.Disjoint ys := split_disjoint es ps
  have side (p : Key) (hp : p ∈ ps) : p ∈ xs ∨ p ∈ ys :=
    List.mem_append.mp ((split_perm es ps).mem_iff.mp hp)
  have sx (p : Key) (hp : p ∈ xs) (q : Key) (hq : q ∈ xs) : similar es ps p q = true :=
    similar_trans sym (subx hp) (first_mem (subx hp)) (subx hq)
      (similar_symm (split_left hp).2) (split_left hq).2
  have sy (p : Key) (hp : p ∈ ys) (q : Key) (hq : q ∈ ys) : similar es ps p q = true := by
    have tri := stable (first ps) (first_mem (suby hp)) p (suby hp) q (suby hq)
    simpa only [(split_right hp).2,(split_right hq).2,Bool.false_eq_true,false_or] using tri
  have off (p : Key) (h : p ∈ ys) : p ∉ xs := fun on => List.disjoint_left.mp apart on h
  have nx : xs.Nodup := nd.filter _
  have ny : ys.Nodup := nd.filter _
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro p hp
    apply beq_iff_eq.mpr
    rcases side p hp with l | r
    · have eq := (similar_iff.mp (sx p l (first xs) (first_mem l))).1
      simpa [diagonal,m,model,xs,show p ∈ (split es ps).1 from l] using eq
    · have eq := (similar_iff.mp (sy p r (first ys) (first_mem r))).1
      simpa [diagonal,m,model,ys,show p ∉ (split es ps).1 from off p r] using eq
  · intro pq hp
    obtain ⟨p,q⟩ := pq
    have distinct : p ≠ q := pair_distinct nd hp
    obtain ⟨pLive,qLive⟩ := pair_members hp
    apply beq_iff_eq.mpr
    rcases side p pLive with lp | rp <;> rcases side q qLive with lq | rq
    · obtain ⟨ha,hb,ab⟩ := samples nx lp lq distinct
      have eq := inside_uniform sym subx sx lp lq ha hb distinct ab
      simpa [interaction,m,model,xs,show p ∈ (split es ps).1 from lp,show q ∈ (split es ps).1 from lq] using eq
    · have eq := between_uniform sym subx suby apart sx sy lp rq (first_mem lp) (first_mem rq)
      simpa [interaction,m,model,xs,ys,show p ∈ (split es ps).1 from lp,show q ∉ (split es ps).1 from off q rq] using eq
    · have eq := (bias_symm sym pLive qLive).trans
        (between_uniform sym subx suby apart sx sy lq rp (first_mem lq) (first_mem rp))
      simpa [interaction,m,model,xs,ys,show q ∈ (split es ps).1 from lq,show p ∉ (split es ps).1 from off p rp] using eq
    · obtain ⟨ha,hb,ab⟩ := samples ny rp rq distinct
      have eq := inside_uniform sym suby sy rp rq ha hb distinct ab
      simpa [interaction,m,model,ys,show p ∉ (split es ps).1 from off p rp,show q ∉ (split es ps).1 from off q rq] using eq

private theorem pair_list_cover {α : Type} {xs : List α} {p q : α} (hp : p ∈ xs) (hq : q ∈ xs)
    (neq : p ≠ q) : (p,q) ∈ pairs xs ∨ (q,p) ∈ pairs xs := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    rw [pairs_cons]
    rcases List.mem_cons.mp hp with rfl | pTail
    · exact .inl (List.mem_append_left _ (List.mem_map_of_mem ((List.mem_cons.mp hq).resolve_left neq.symm)))
    · rcases List.mem_cons.mp hq with rfl | qTail
      · exact .inr (List.mem_append_left _ (List.mem_map_of_mem pTail))
      · exact (ih pTail qTail).imp (List.mem_append_right _) (List.mem_append_right _)

theorem fits_stable {es : List Coupling} {ps : List Key} {m : Model} (sym : symmetricBias es ps = true)
    (fit : fits es ps m = true) : Stable es ps := by
  obtain ⟨diag,other⟩ := Bool.and_eq_true_iff.mp fit
  have sameDiag (p : Key) (h : p ∈ ps) := beq_iff_eq.mp (List.all_eq_true.mp diag p h)
  have sameEdge (p q : Key) (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) :
      bias es p q = interaction m p q := by
    rcases pair_list_cover hp hq ne with a | b
    · exact beq_iff_eq.mp (List.all_eq_true.mp other (p,q) a)
    · have eq : bias es q p = interaction m q p := beq_iff_eq.mp (List.all_eq_true.mp other (q,p) b)
      rw [bias_symm sym hp hq,eq]
      unfold interaction
      cases m.1.1.contains p <;> cases m.1.1.contains q <;> rfl
  have relate (p q : Key) (hp : p ∈ ps) (hq : q ∈ ps)
      (matchClass : m.1.1.contains p = m.1.1.contains q) : similar es ps p q = true := by
    apply similar_iff.mpr
    refine ⟨?_,?_⟩
    · rw [sameDiag p hp,sameDiag q hq,diagonal,diagonal,matchClass]
    · intro x hx xp xq
      rw [sameEdge p x hp hx xp.symm,sameEdge q x hq hx xq.symm,interaction,interaction,matchClass]
  intro p hp q hq r hr
  by_cases a : m.1.1.contains p = m.1.1.contains q
  · exact .inl (relate p q hp hq a)
  by_cases b : m.1.1.contains p = m.1.1.contains r
  · exact .inr (.inl (relate p r hp hr b))
  have c : m.1.1.contains q = m.1.1.contains r := by
    cases hp' : m.1.1.contains p <;> cases hq' : m.1.1.contains q <;>
      cases hr' : m.1.1.contains r <;> simp_all
  exact .inr (.inr (relate q r hq hr c))

theorem model_fits_iff {es : List Coupling} {ps : List Key} (sym : symmetricBias es ps = true) (nd : ps.Nodup) :
    fits es ps (model es ps) = true ↔ Stable es ps :=
  ⟨fits_stable sym, model_fits sym nd⟩

#print axioms split_perm
#print axioms split_disjoint
#print axioms model_fits
#print axioms fits_stable
#print axioms model_fits_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet
