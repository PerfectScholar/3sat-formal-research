import ResidualMonochromaticExactOneRecovery

/-! Equal occurrence columns are interchangeable ways of paying for the same exact-one rows. -/
namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient

open Cslib.Logic.PL

def Positive (f : CNF Nat) : Prop := ∀ r ∈ f, ∀ l ∈ r, l.2 = true

def Distinct (f : CNF Nat) : Prop := ∀ r ∈ f, (r.map Prod.fst).Nodup

def hits (r : Clause Nat) (v : Nat) : Bool := (r.map Prod.fst).contains v

def same (f : CNF Nat) (v w : Nat) : Bool := f.all fun r => hits r v == hits r w

def keep (f : CNF Nat) (v : Nat) : Bool :=
  !(f.distinctVars.any fun w => decide (w < v) && same f v w)

def trim (f : CNF Nat) (r : Clause Nat) : Clause Nat := r.filter fun l => keep f l.1

def quotient (f : CNF Nat) : CNF Nat := f.map (trim f)

def lift (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool := keep f v && a v

def aggregate (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  f.distinctVars.any fun w => same f v w && a w

set_option maxHeartbeats 1150000

theorem same_iff {f : CNF Nat} {v w : Nat} :
    same f v w = true ↔ ∀ r ∈ f, (v ∈ r.map Prod.fst ↔ w ∈ r.map Prod.fst) := by
  simp only [same,hits,List.all_eq_true,beq_iff_eq]
  exact forall₂_congr fun r _ => by rw [Bool.eq_iff_iff]; simp

theorem keep_iff {f : CNF Nat} {v : Nat} :
    keep f v = true ↔ ¬ ∃ w ∈ f.distinctVars, w < v ∧ same f v w = true := by
  simp [keep,Bool.and_eq_true]

private theorem core_live {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {v : Nat}
    (hv : v ∈ r.map Prod.fst) : v ∈ f.distinctVars := by
  obtain ⟨⟨w,b⟩,used,eq⟩ := List.mem_map.mp hv
  change w = v at eq
  subst w
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,used⟩)

private theorem same_symm {f : CNF Nat} {v w : Nat} (eq : same f v w = true) :
    same f w v = true := same_iff.mpr fun r hr => (same_iff.mp eq r hr).symm

private theorem same_trans {f : CNF Nat} {v w u : Nat} (vw : same f v w = true)
    (wu : same f w u = true) : same f v u = true :=
  same_iff.mpr fun r hr => (same_iff.mp vw r hr).trans (same_iff.mp wu r hr)

theorem has_representative {f : CNF Nat} {v : Nat} (live : v ∈ f.distinctVars) :
    ∃ w ∈ f.distinctVars, same f v w = true ∧ keep f w = true := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases yes : keep f v = true
    · exact ⟨v,live,same_iff.mpr fun _ _ => Iff.rfl,yes⟩
    · have smaller : ∃ w ∈ f.distinctVars, w < v ∧ same f v w = true := by
        by_contra none
        exact yes (keep_iff.mpr none)
      obtain ⟨w,hw,less,eq⟩ := smaller
      obtain ⟨u,hu,eq',chosen⟩ := ih w less hw
      exact ⟨u,hu,same_trans eq eq',chosen⟩

theorem unique_representative {f : CNF Nat} {v w : Nat} (hv : v ∈ f.distinctVars)
    (hw : w ∈ f.distinctVars) (kv : keep f v = true) (kw : keep f w = true)
    (eq : same f v w = true) : v = w := by
  rcases lt_trichotomy v w with lt | equal | gt
  · exact (keep_iff.mp kw ⟨v,hv,lt,same_symm eq⟩).elim
  · exact equal
  · exact (keep_iff.mp kv ⟨w,hw,gt,eq⟩).elim

theorem trim_names (f : CNF Nat) (r : Clause Nat) :
    (trim f r).map Prod.fst = (r.map Prod.fst).filter (keep f) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    unfold trim at *
    cases h : keep f l.1 <;> simp [ih,h]

theorem retained {f : CNF Nat} {v : Nat} :
    v ∈ (quotient f).distinctVars ↔ v ∈ f.distinctVars ∧ keep f v = true := by
  simp only [CNF.mem_distinctVars,CNF.mem_vars,quotient,List.mem_map]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,b,seen⟩
    obtain ⟨used,kept⟩ := List.mem_filter.mp seen
    exact ⟨⟨r,hr,b,used⟩,kept⟩
  · rintro ⟨⟨r,hr,b,seen⟩,kept⟩
    exact ⟨trim f r,⟨r,hr,rfl⟩,b,List.mem_filter.mpr ⟨seen,kept⟩⟩

theorem quotient_positive {f : CNF Nat} (pos : Positive f) : Positive (quotient f) := by
  intro r hr l hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact pos q hq l (List.mem_filter.mp hl).1

theorem quotient_distinct {f : CNF Nat} (nd : Distinct f) : Distinct (quotient f) := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [trim_names]
  exact (nd q hq).filter _

theorem quotient_width {f : CNF Nat} {k : Nat} (width : ∀ r ∈ f, r.length ≤ k) :
    ∀ r ∈ quotient f, r.length ≤ k := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact (List.length_filter_le ..).trans (width q hq)

private theorem unique_true {A : Type} {s : List A} (nd : s.Nodup) (p : A → Bool) :
    s.countP p = 1 ↔ ∃ x ∈ s, p x = true ∧ ∀ y ∈ s, p y = true → y = x := by
  rw [List.countP_eq_length_filter]
  constructor
  · intro one
    obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp one
    have hit : x ∈ s.filter p := by simp [eq]
    refine ⟨x,(List.mem_filter.mp hit).1,(List.mem_filter.mp hit).2,?_⟩
    intro y hy gets
    have pass := List.mem_filter.mpr ⟨hy,gets⟩
    simpa [eq] using pass
  · rintro ⟨x,hx,gets,only⟩
    have hit : x ∈ s.filter p := List.mem_filter.mpr ⟨hx,gets⟩
    cases eq : s.filter p with
    | nil => simp [eq] at hit
    | cons y ys =>
      have one : y = x := by
        have item : y ∈ s.filter p := by simp [eq]
        exact only y (List.mem_filter.mp item).1 (List.mem_filter.mp item).2
      subst y
      suffices empty : ys = [] by simp [empty]
      by_contra notEmpty
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil ys notEmpty
      have item : z ∈ s.filter p := by simp [eq,hz]
      have dup := nd.filter p
      rw [eq,List.nodup_cons] at dup
      exact dup.1 ((only z (List.mem_filter.mp item).1 (List.mem_filter.mp item).2) ▸ hz)

private theorem eval_unique {r : Clause Nat} (pos : ∀ l ∈ r,l.2 = true)
    (nd : (r.map Prod.fst).Nodup) (a : Nat → Bool) :
    r.evalOne a = true ↔
      ∃ x ∈ r.map Prod.fst, a x = true ∧ ∀ y ∈ r.map Prod.fst, a y = true → y = x := by
  rw [Clause.evalOne_eq_true_iff]
  have eq : r.countP (Literal.eval a) = (r.map Prod.fst).countP a := by
    rw [List.countP_map]
    exact List.countP_congr fun l hl => by simp [Literal.eval,pos l hl]
  rw [eq]
  exact unique_true nd a

/-- Every assignment of retained names extends by zero on omitted names, row by row. -/
theorem lift_eval {f : CNF Nat} (pos : Positive f) (a : Nat → Bool) :
    f.evalOne (lift f a) = (quotient f).evalOne a := by
  rw [Bool.eq_iff_iff,CNF.evalOne_eq_true_iff,CNF.evalOne_eq_true_iff]
  simp only [quotient,List.forall_mem_map]
  apply forall₂_congr
  intro r hr
  rw [Clause.evalOne_eq_true_iff,Clause.evalOne_eq_true_iff,trim,List.countP_filter]
  have eq : r.countP (Literal.eval (lift f a)) =
      r.countP (fun l => Literal.eval a l && keep f l.1) := by
    exact List.countP_congr fun l hl => by simp [Literal.eval,pos r hr l hl,lift,Bool.and_comm]
  rw [eq]

/-- Send a satisfying original assignment to the OR of each class at the retained name. -/
theorem aggregate_model {f : CNF Nat} (pos : Positive f) (nd : Distinct f) {a : Nat → Bool}
    (model : f.evalOne a = true) : (quotient f).evalOne (aggregate f a) = true := by
  apply (CNF.evalOne_eq_true_iff ..).mpr
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  have member {v : Nat} : v ∈ (trim f r).map Prod.fst ↔ v ∈ r.map Prod.fst ∧ keep f v = true := by
    rw [trim_names,List.mem_filter]
  obtain ⟨x,hx,ax,unique⟩ := (eval_unique (pos r hr) (nd r hr) a).mp
    ((CNF.evalOne_eq_true_iff ..).mp model r hr)
  have xLive := core_live hr hx
  obtain ⟨u,hu,eq,ku⟩ := has_representative xLive
  have uIn := (same_iff.mp eq r hr).mp hx
  have output := eval_unique ((quotient_positive pos) _ ht) ((quotient_distinct nd) _ ht) (aggregate f a)
  apply output.mpr
  refine ⟨u,member.mpr ⟨uIn,ku⟩,List.any_eq_true.mpr
    ⟨x,xLive,by simp [same_symm eq,ax]⟩,?_⟩
  intro v hv av
  obtain ⟨vIn,kv⟩ := member.mp hv
  obtain ⟨y,_,data⟩ := List.any_eq_true.mp av
  simp only [Bool.and_eq_true] at data
  have yIn := (same_iff.mp data.1 r hr).mp vIn
  have yx := unique y yIn data.2
  exact unique_representative (core_live hr vIn) hu kv ku (same_trans (yx ▸ data.1) eq)

theorem quotient_sat {f : CNF Nat} (pos : Positive f) (nd : Distinct f) :
    (quotient f).OneSatisfiable ↔ f.OneSatisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨lift f a,(lift_eval pos a).trans yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨aggregate f a,aggregate_model pos nd yes⟩

/-- The quotient retains row positions, so it creates no new equal columns among survivors. -/
theorem separated (f : CNF Nat) {v w : Nat} (hv : v ∈ (quotient f).distinctVars)
    (hw : w ∈ (quotient f).distinctVars) (equal : same (quotient f) v w = true) : v = w := by
  obtain ⟨vLive,kv⟩ := retained.mp hv
  obtain ⟨wLive,kw⟩ := retained.mp hw
  apply unique_representative vLive wLive kv kw
  apply same_iff.mpr
  intro r hr
  have old := same_iff.mp equal (trim f r) (List.mem_map_of_mem hr)
  simpa only [trim_names,List.mem_filter,kv,kw,and_true] using old

def NoTwins (f : CNF Nat) : Prop :=
  ∀ v ∈ f.distinctVars, ∀ w ∈ f.distinctVars, same f v w = true → v = w

theorem fixed_of_noTwins {f : CNF Nat} (h : NoTwins f) : quotient f = f := by
  change f.map (trim f) = f
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  apply keep_iff.mpr
  rintro ⟨w,live,lt,eq⟩
  have lLive := core_live hr (List.mem_map_of_mem hl)
  exact (Nat.ne_of_lt lt) (h l.1 lLive w live eq).symm

theorem fixed_iff_noTwins (f : CNF Nat) : quotient f = f ↔ NoTwins f := by
  constructor
  · intro fixed v hv w hw eq
    have vLive : v ∈ (quotient f).distinctVars := by rwa [fixed]
    have wLive : w ∈ (quotient f).distinctVars := by rwa [fixed]
    have sameLive : same (quotient f) v w = true := by rwa [fixed]
    exact separated f vLive wLive sameLive
  · exact fixed_of_noTwins

theorem stable (f : CNF Nat) : quotient (quotient f) = quotient f :=
  fixed_of_noTwins fun _ hv _ hw eq => separated f hv hw eq

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient
