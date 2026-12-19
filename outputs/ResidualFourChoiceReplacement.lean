import ResidualFourChoiceThinTorsoClosure

/-! Test complementary substitutions by compatible blockers and their
    extension to each retained block. The original pair table stays shared. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

abbrev Tag (n : Nat) := Fin n × Choice

def agrees {n : Nat} (edges : Edges n) (a b : Tag n) : Bool :=
  if a.1 = b.1 then a.2 == b.2 else edges a.1 b.1 a.2 b.2 && edges b.1 a.1 b.2 a.2

theorem agrees_self {n : Nat} (edges : Edges n) (a : Tag n) : agrees edges a a = true := by
  simp [agrees]

theorem agrees_symm {n : Nat} (edges : Edges n) (a b : Tag n) : agrees edges a b = agrees edges b a := by
  by_cases same : a.1 = b.1
  · simp [agrees,same,eq_comm]
  · simp [agrees,same,Ne.symm same,Bool.and_comm]

def coherent {n : Nat} (edges : Edges n) (xs : List (Tag n)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, agrees edges a b = true

theorem coherent_cons {n : Nat} {edges : Edges n} {xs : List (Tag n)} {a : Tag n}
    (prior : coherent edges xs) (near : ∀ b ∈ xs, agrees edges a b = true) :
    coherent edges (a::xs) := by
  intro x hx y hy
  rcases List.mem_cons.mp hx with sameX | hx
  · subst x
    rcases List.mem_cons.mp hy with sameY | hy
    · subst y
      exact agrees_self ..
    · exact near _ hy
  · rcases List.mem_cons.mp hy with sameY | hy
    · subst y
      rw [agrees_symm]
      exact near _ hx
    · exact prior _ hx _ hy

def neighbors {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n) : List (Tag n) :=
  live.filter (agrees edges old)

def blockers {n : Nat} (edges : Edges n) (near : List (Tag n)) (alt : Tag n) : List (Tag n) :=
  near.filter fun t => (t.1 != alt.1) && !(agrees edges alt t)

theorem blockers_exact {n : Nat} (edges : Edges n) (near : List (Tag n)) (alt t : Tag n) :
    t ∈ blockers edges near alt ↔ t ∈ near ∧ t.1 ≠ alt.1 ∧ agrees edges alt t = false := by
  simp [blockers,Bool.and_eq_true]

def support {n : Nat} (edges : Edges n) (near picked : List (Tag n)) : Bool :=
  (List.finRange n).all fun i => near.any fun t => (t.1 == i) && picked.all (agrees edges t)

theorem support_exact {n : Nat} (edges : Edges n) (near picked : List (Tag n)) :
    support edges near picked = true ↔
      ∀ i, ∃ t ∈ near, t.1 = i ∧ ∀ u ∈ picked, agrees edges t u = true := by
  simp [support,List.all_eq_true,List.any_eq_true,Bool.and_eq_true]

theorem support_subset {n : Nat} {edges : Edges n} {near xs ys : List (Tag n)}
    (supported : support edges near ys = true) (sub : xs ⊆ ys) : support edges near xs = true := by
  apply (support_exact ..).mpr
  intro i
  obtain ⟨t,ht,index,ok⟩ := (support_exact ..).mp supported i
  exact ⟨t,ht,index,fun u hu => ok u (sub hu)⟩

def obstruction {n : Nat} (edges : Edges n) (near : List (Tag n)) (requireSupport : Bool) :
    List (List (Tag n)) → List (Tag n) → Bool
  | [], picked => !requireSupport || support edges near picked
  | row::rows, picked => row.any fun t =>
      picked.all (agrees edges t) && obstruction edges near requireSupport rows (t::picked)

private theorem obstruction_finds {n : Nat} {edges : Edges n} {near whole : List (Tag n)}
    {requireSupport : Bool} (together : coherent edges whole) (room : support edges near whole = true)
    (rows : List (List (Tag n))) (picked : List (Tag n)) (inside : picked ⊆ whole)
    (hit : ∀ rs ∈ rows, ∃ t ∈ rs, t ∈ whole) :
    obstruction edges near requireSupport rows picked = true := by
  induction rows generalizing picked with
  | nil => simp [obstruction,support_subset room inside]
  | cons row rows ih =>
      obtain ⟨t,used,inWhole⟩ := hit row (by simp)
      refine List.any_eq_true.mpr ⟨t,used,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · exact List.all_eq_true.mpr (fun u hu => together t inWhole u (inside hu))
      · refine ih (t::picked) ?_ (fun rs hr => hit rs (by simp [hr]))
        intro u hu
        exact (List.mem_cons.mp hu).elim (fun eq => eq.symm ▸ inWhole) (fun old => inside old)

private theorem obstruction_extracts {n : Nat} {edges : Edges n} {near : List (Tag n)}
    (rows : List (List (Tag n))) (picked : List (Tag n)) (together : coherent edges picked)
    (hit : obstruction edges near true rows picked = true) :
    ∃ full : List (Tag n), picked ⊆ full ∧
      (∀ t ∈ full, t ∈ picked ∨ ∃ rs ∈ rows, t ∈ rs) ∧
      (∀ rs ∈ rows, ∃ t ∈ rs, t ∈ full) ∧ coherent edges full ∧ support edges near full = true := by
  induction rows generalizing picked with
  | nil =>
      refine ⟨picked,fun _ h => h,fun _ h => Or.inl h,by simp,together,?_⟩
      simpa [obstruction] using hit
  | cons row rows ih =>
      change row.any (fun t => picked.all (agrees edges t) && obstruction edges near true rows (t::picked)) = true at hit
      obtain ⟨t,used,ok⟩ := List.any_eq_true.mp hit
      obtain ⟨fits,rest⟩ := Bool.and_eq_true_iff.mp ok
      have extended := coherent_cons together (List.all_eq_true.mp fits)
      obtain ⟨full,sub,all,cover,agree,ready⟩ := ih (t::picked) extended rest
      refine ⟨full,fun u hu => sub (List.mem_cons_of_mem _ hu),?_,?_,agree,ready⟩
      · intro u hu
        rcases all u hu with earlier | ⟨rs,hr,member⟩
        · rcases List.mem_cons.mp earlier with rfl | old
          · exact Or.inr ⟨row,by simp,used⟩
          · exact Or.inl old
        · exact Or.inr ⟨rs,List.mem_cons_of_mem _ hr,member⟩
      · intro rs hr
        rcases List.mem_cons.mp hr with rfl | tail
        · exact ⟨t,used,sub (by simp)⟩
        · exact cover rs tail

def ReplacesLocally {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n)
    (alternatives : List Choice) : Prop :=
  ∀ picked : List (Tag n), picked ⊆ neighbors edges live old →
    (∀ t ∈ picked, t.1 ≠ old.1) → coherent edges picked →
    support edges (neighbors edges live old) picked = true →
    ∃ a ∈ alternatives, ∀ t ∈ picked, agrees edges (old.1,a) t = true

def obstructs {n : Nat} (edges : Edges n) (live : List (Tag n)) (old : Tag n)
    (alts : List Choice) (requireSupport : Bool) : Bool :=
  let near := neighbors edges live old
  let lists := alts.map (fun a => blockers edges near (old.1,a))
  obstruction edges near requireSupport lists []

theorem no_obstruction_exact {n : Nat} (edges : Edges n) (live : List (Tag n))
    (old : Tag n) (alts : List Choice) :
    obstructs edges live old alts true = false ↔ ReplacesLocally edges live old alts := by
  classical
  let near := neighbors edges live old
  let lists := alts.map (fun a => blockers edges near (old.1,a))
  constructor
  · intro no picked inside exterior coherent supports
    by_contra failed
    have hit (rs : List (Tag n)) (belongs : rs ∈ lists) : ∃ t ∈ rs, t ∈ picked := by
      obtain ⟨a,used,rfl⟩ := List.mem_map.mp belongs
      have cannot : ¬ ∀ t ∈ picked, agrees edges (old.1,a) t = true :=
        fun fits => failed ⟨a,used,fits⟩
      push Not at cannot
      obtain ⟨t,ht,bad⟩ := cannot
      exact ⟨t,(blockers_exact ..).mpr ⟨inside ht,exterior t ht,Bool.eq_false_iff.mpr bad⟩,ht⟩
    have yes : obstructs edges live old alts true = true :=
      obstruction_finds coherent supports lists [] (by simp) hit
    exact Bool.false_ne_true (no.symm.trans yes)
  · intro covers
    apply Bool.eq_false_of_not_eq_true
    intro found
    obtain ⟨full,_,fromList,hit,agree,ready⟩ := obstruction_extracts lists [] (by simp [coherent]) found
    have source (t : Tag n) (used : t ∈ full) : t ∈ near ∧ t.1 ≠ old.1 := by
      rcases fromList t used with no | ⟨rs,hrs,mem⟩
      · simp at no
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hrs
        exact ⟨((blockers_exact ..).mp mem).1,((blockers_exact ..).mp mem).2.1⟩
    obtain ⟨a,ha,works⟩ := covers full (fun _ h => (source _ h).1)
      (fun t h => (source t h).2) agree ready
    obtain ⟨t,blocked,kept⟩ := hit _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact Bool.false_ne_true (((blockers_exact ..).mp blocked).2.2.symm.trans (works t kept))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement

