import ResidualAffineDisjointCover

/-! Normalize affine denial unions using checked binary fusions, without introducing new labels. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (deny deny_exact opposite)
open AffineClauseLearning (pin compatible compatible_exact)

abbrev Query := Equations × CNF Nat
abbrev Clauses := Clause Nat × Clause Nat
abbrev Test := (Equations × Clauses) × Clause Nat
abbrev Cut := Clause Nat × CNF Nat
abbrev Choice := Clauses × CNF Nat
abbrev Context := Equations × CNF Nat

def containsDenial (p : Equations × Clauses) : Bool :=
  p.2.2.all fun l => AffineWidthTwo.implies (deny p.2.1 ++ p.1,pin (opposite l))

theorem containsDenial_exact (F : Equations) (c d : Clause Nat) : containsDenial (F,(c,d)) = true ↔
    ∀ a : Assignment, F.Holds a → c.eval a = false → d.eval a = false := by
  simp only [containsDenial,List.all_eq_true,AffineWidthTwo.implies_exact,← deny_exact]
  constructor
  · intro check a f c'
    have both : AffineSystem.Holds (deny c ++ F) a := by
      simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro c' f
    intro e he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact check l hl a both
  · intro check l hl a model
    have both : (deny c).Holds a ∧ F.Holds a := by
      simpa only [AffineSystem.Holds,List.forall_mem_append] using model
    exact check a both.2 both.1 _ (List.mem_map_of_mem hl)

def fuses (p : Test) : Bool :=
  (containsDenial (p.1.1,(p.1.2.1,p.2)) && containsDenial (p.1.1,(p.1.2.2,p.2))) &&
    !compatible (deny p.2 ++ p.1.1,p.1.2)

theorem fuses_exact (F : Equations) (c d t : Clause Nat) : fuses ((F,(c,d)),t) = true ↔
    ∀ a : Assignment, F.Holds a → t.eval a = (c.eval a && d.eval a) := by
  have cover : (!compatible (deny t ++ F,(c,d))) = true ↔
      ∀ a : Assignment, F.Holds a → c.eval a = true → d.eval a = true → t.eval a = true := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    constructor
    · intro no a h hc hd
      by_contra miss
      have ht := (deny_exact t a).mpr (Bool.eq_false_iff.mpr miss)
      exact no ((compatible_exact (deny t ++ F) c d).mpr
        ⟨a,by simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro ht h,hc,hd⟩)
    · intro yes hit
      obtain ⟨a,ha,hc,hd⟩ := (compatible_exact (deny t ++ F) c d).mp hit
      have sides : (deny t).Holds a ∧ F.Holds a := by
        simpa only [AffineSystem.Holds,List.forall_mem_append] using ha
      have hf := (deny_exact t a).mp sides.1
      exact Bool.noConfusion (hf.symm.trans (yes a sides.2 hc hd))
  simp only [fuses,Bool.and_eq_true,containsDenial_exact,cover]
  constructor
  · rintro ⟨⟨lc,ld⟩,lr⟩ a h
    cases hc : c.eval a <;> cases hd : d.eval a
    · exact lc a h hc
    · exact lc a h hc
    · exact ld a h hd
    · exact lr a h hc hd
  · intro same
    refine ⟨⟨fun a h hc => by rw [same a h,hc]; rfl,fun a h hd => by rw [same a h,hd]; simp⟩,
      fun a h hc hd => by simp [same a h,hc,hd]⟩

def removeAt (f : CNF Nat) (i : Nat) : CNF Nat := f.take i ++ f.drop (i+1)

def cuts (f : CNF Nat) : List Cut := f.zipIdx.map fun p => (p.1,removeAt f p.2)

private theorem cut_spec {f : CNF Nat} {p : Cut} (h : p ∈ cuts f) :
    p.1 ∈ f ∧ p.2 ⊆ f ∧ p.2.length + 1 = f.length ∧
      ∀ a : Assignment, f.eval a = (p.1.eval a && p.2.eval a) := by
  obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
  obtain ⟨within,eq⟩ := List.mem_zipIdx' hi
  have cut : f = f.take i ++ r :: f.drop (i+1) := by
    have split := List.take_append_drop i f
    rw [List.drop_eq_getElem_cons within,← eq] at split
    exact split.symm
  have full := congrArg List.length cut
  refine ⟨?_,?_,?_,?_⟩
  · change r ∈ f
    rw [eq]
    exact List.getElem_mem within
  · intro x hx
    change x ∈ f.take i ++ f.drop (i+1) at hx
    exact (List.mem_append.mp hx).elim (fun left => (List.take_sublist i f).subset left)
      (fun right => (List.drop_sublist (i+1) f).subset right)
  · simp only [removeAt,List.length_append,List.length_cons] at full ⊢
    omega
  · intro a
    conv_lhs => rw [cut]
    simp only [removeAt,CNF.eval_append,CNF.eval_cons]
    ac_rfl

def pairs (f : CNF Nat) : List Choice := (cuts f).flatMap fun first =>
  (cuts first.2).map fun second => ((first.1,second.1),second.2)

theorem pair_spec {f : CNF Nat} {p : Choice} (h : p ∈ pairs f) :
    p.1.1 ∈ f ∧ p.1.2 ∈ f ∧ p.2 ⊆ f ∧ p.2.length + 2 = f.length ∧
      ∀ a : Assignment, f.eval a = ((p.1.1.eval a && p.1.2.eval a) && p.2.eval a) := by
  obtain ⟨one,ho,inside⟩ := List.mem_flatMap.mp h
  obtain ⟨two,ht,rfl⟩ := List.mem_map.mp inside
  obtain ⟨hc,since,len,original⟩ := cut_spec ho
  obtain ⟨hd,last,len',other⟩ := cut_spec ht
  refine ⟨hc,since hd,fun _ h => since (last h),?_,fun a => ?_⟩
  · change two.2.length + 2 = f.length
    omega
  · exact (original a).trans (by rw [other a,Bool.and_assoc])

def shorts (alphabet : List (Literal Nat)) : Nat → CNF Nat
  | 0 => [[]]
  | k+1 => [] :: alphabet.flatMap fun l => (shorts alphabet k).map (l :: ·)

theorem shorts_mem {alphabet : List (Literal Nat)} {k : Nat} {c : Clause Nat} :
    c ∈ shorts alphabet k ↔ c.length ≤ k ∧ ∀ l ∈ c, l ∈ alphabet := by
  induction k generalizing c with
  | zero => cases c <;> simp [shorts]
  | succ k ih =>
    cases c with
    | nil => simp [shorts]
    | cons l rest =>
      simp only [shorts,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,List.cons.injEq,
        List.length_cons]
      constructor
      · rintro ⟨head,hh,tail,ht,rfl,rfl⟩
        obtain ⟨size,same⟩ := ih.mp ht
        exact ⟨by omega,fun v hit => hit.elim (fun eq => eq ▸ hh) (same v)⟩
      · rintro ⟨size,same⟩
        exact ⟨l,same l (Or.inl rfl),rest,ih.mpr ⟨by omega,fun v hit => same v (Or.inr hit)⟩,rfl,rfl⟩

def labels (q : Query) : List Nat := AffineClauseLearning.names q

def alphabet (q : Query) : List (Literal Nat) := (labels q).flatMap fun v => [(v,false),(v,true)]

def pool (q : Query) : CNF Nat := shorts (alphabet q) 3

def tryPair (p : Context × Clauses) : Option (Clause Nat) :=
  (p.2.1 :: p.2.2 :: p.1.2).find? fun t => fuses ((p.1.1,p.2),t)

def pick (p : Context × CNF Nat) : Option Choice :=
  (pairs p.2).find? fun c => (tryPair (p.1,c.1)).isSome

def step (ctx : Context) (f : CNF Nat) : CNF Nat :=
  (pick (ctx,f)).elim f fun cut => (tryPair (ctx,cut.1)).elim f fun t => t :: cut.2

private theorem step_spec (ctx : Context) (f : CNF Nat) : step ctx f = f ∨
    ∃ cut ∈ pairs f, ∃ t ∈ cut.1.1::cut.1.2::ctx.2,
      fuses ((ctx.1,cut.1),t) = true ∧ step ctx f = t :: cut.2 := by
  cases chosen : pick (ctx,f) with
  | none => exact Or.inl (by simp [step,chosen])
  | some cut =>
    have seen : cut ∈ pairs f := List.mem_of_find?_eq_some chosen
    cases ready : tryPair (ctx,cut.1) with
    | none => exact Or.inl (by simp [step,chosen,ready])
    | some t =>
      have valid := List.find?_some (p := fun t => fuses ((ctx.1,cut.1),t)) ready
      exact Or.inr ⟨cut,seen,t,List.mem_of_find?_eq_some ready,valid,by simp [step,chosen,ready]⟩

theorem step_exact (ctx : Context) (f : CNF Nat) {a : Assignment} (ha : ctx.1.Holds a) :
    (step ctx f).eval a = f.eval a := by
  rcases step_spec ctx f with fixed | ⟨cut,hc,t,_,valid,shape⟩
  · rw [fixed]
  · rw [shape,CNF.eval_cons,(fuses_exact _ _ _ _).mp valid a ha,(pair_spec hc).2.2.2.2 a]

theorem step_decreases {ctx : Context} {f : CNF Nat} (changed : step ctx f ≠ f) : (step ctx f).length < f.length := by
  obtain ⟨cut,hc,t,_,_,shape⟩ := (step_spec ctx f).resolve_left changed
  rw [shape,List.length_cons]
  have size := (pair_spec hc).2.2.2.1
  omega

theorem step_members {ctx : Context} {f : CNF Nat} {r : Clause Nat} (used : r ∈ step ctx f) : r ∈ f ∨ r ∈ ctx.2 := by
  rcases step_spec ctx f with same | ⟨cut,hc,t,st,_,shape⟩
  · exact Or.inl (same ▸ used)
  · rw [shape] at used
    rcases List.mem_cons.mp used with rfl | later
    · have pair := pair_spec hc
      rcases List.mem_cons.mp st with eq | rest
      · exact Or.inl (eq ▸ pair.1)
      · rcases List.mem_cons.mp rest with eq | listed
        · exact Or.inl (eq ▸ pair.2.1)
        · exact Or.inr listed
    · exact Or.inl ((pair_spec hc).2.2.1 later)

def setup (q : Query) : Context := (q.1,pool q)

def normalize (q : Query) : CNF Nat := (step (setup q))^[q.2.length] q.2

theorem normalize_exact (q : Query) {a : Assignment} (ha : q.1.Holds a) : (normalize q).eval a = q.2.eval a := by
  unfold normalize
  generalize q.2.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',step_exact (setup q) _ ha,ih]

private theorem fixed_after (ctx : Context) (n : Nat) (f : CNF Nat) (cap : f.length ≤ n) :
    step ctx ((step ctx)^[n] f) = (step ctx)^[n] f := by
  induction n generalizing f with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    subst f
    rfl
  | succ n ih =>
    by_cases fixed : step ctx f = f
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      apply ih
      have drop := step_decreases fixed
      omega

theorem normalize_fixed (q : Query) : step (setup q) (normalize q) = normalize q := fixed_after _ _ _ le_rfl

theorem no_fusable_pair {ctx : Context} {f : CNF Nat} (hx : step ctx f = f)
    {p : Choice} (pair : p ∈ pairs f) {t : Clause Nat} (candidate : t ∈ p.1.1::p.1.2::ctx.2) :
    fuses ((ctx.1,p.1),t) = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have existsTarget : (tryPair (ctx,p.1)).isSome = true := by
    cases h : tryPair (ctx,p.1) with
    | some _ => rfl
    | none =>
      have denied := List.find?_eq_none.mp h t candidate
      simp [valid] at denied
  have chosen : (pick (ctx,f)).isSome = true := by
    cases h : pick (ctx,f) with
    | some _ => rfl
    | none =>
      have denied := List.find?_eq_none.mp h p pair
      simp [existsTarget] at denied
  cases h : pick (ctx,f) with
  | none => simp [h] at chosen
  | some out =>
    have has := List.find?_some (p := fun c : Choice => (tryPair (ctx,c.1)).isSome) h
    have member : out ∈ pairs f := List.mem_of_find?_eq_some h
    have size := (pair_spec member).2.2.2.1
    cases ht : tryPair (ctx,out.1) with
    | none => simp [ht] at has
    | some r =>
      have bad : (r::out.2).length = f.length := congrArg List.length (by simpa [step,h,ht] using hx)
      simp only [List.length_cons] at bad
      omega

end CanonicalResidual.PhaseJoin.AffineDenialFusion

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.fuses_exact
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.normalize_exact
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.no_fusable_pair
