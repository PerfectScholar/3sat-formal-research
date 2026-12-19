import ResidualChoiceFrontierMajorityValueSplitMergeNative

/-! Compress terminal separators by retaining only a small subset of the deleted edges. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut

open Merge (Edges Arc Walk)

def remove (g marks : Edges) : Edges := g.filter fun e => !marks.contains e

theorem mem_remove {g marks : Edges} {e : Nat × Nat} : e ∈ remove g marks ↔ e ∈ g ∧ e ∉ marks := by
  simp [remove,List.mem_filter]

theorem walk_mono {g h : Edges} (sub : g ⊆ h) {x y : Nat} (path : Walk g x y) : Walk h x y := by
  induction path with
  | refl => exact .refl
  | tail _ arc ih => exact ih.tail (arc.imp (fun off => sub off) (fun off => sub off))

theorem walk_reverse {g : Edges} {x y : Nat} (path : Walk g x y) : Walk g y x := by
  induction path with
  | refl => exact .refl
  | @tail y z _ arc ih =>
    have one : Walk g z y := Relation.ReflTransGen.single (show Arc g z y from arc.symm)
    exact one.trans ih

theorem remove_more {g a b : Edges} (sub : a ⊆ b) : remove g b ⊆ remove g a := by
  intro _ used
  obtain ⟨live,never⟩ := mem_remove.mp used
  exact mem_remove.mpr ⟨live,fun h => never (sub h)⟩

theorem remove_cons (g marks : Edges) (e : Nat × Nat) :
    remove (e::g) marks = if e ∈ marks then remove g marks else e :: remove g marks := by
  by_cases on : e ∈ marks <;> simp [remove,on]

theorem walk_cons (g : Edges) (u v s t : Nat) :
    Walk ((u,v)::g) s t ↔ Walk g s t ∨ (Walk g s u ∧ Walk g v t) ∨ (Walk g s v ∧ Walk g u t) := by
  constructor
  · intro path
    induction path with
    | refl => exact .inl .refl
    | @tail y z prior arc ih =>
      have oldOrNew : Arc g y z ∨ (y = u ∧ z = v) ∨ (y = v ∧ z = u) := by
        rcases arc with step | step
        · rcases List.mem_cons.mp step with fresh | old
          · exact .inr (.inl (Prod.mk.inj fresh))
          · exact .inl (.inl old)
        · rcases List.mem_cons.mp step with fresh | old
          · exact .inr (.inr ⟨(Prod.mk.inj fresh).2,(Prod.mk.inj fresh).1⟩)
          · exact .inl (.inr old)
      rcases oldOrNew with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases ih with straight | ⟨start,last⟩ | ⟨start,last⟩
        · exact .inl (straight.tail old)
        · exact .inr (.inl ⟨start,last.tail old⟩)
        · exact .inr (.inr ⟨start,last.tail old⟩)
      · rcases ih with straight | ⟨start,_⟩ | ⟨start,_⟩
        · exact .inr (.inl ⟨straight,.refl⟩)
        · exact .inr (.inl ⟨start,.refl⟩)
        · exact .inl start
      · rcases ih with straight | ⟨start,_⟩ | ⟨start,_⟩
        · exact .inr (.inr ⟨straight,.refl⟩)
        · exact .inl start
        · exact .inr (.inr ⟨start,.refl⟩)
  · intro someRoute
    have add {x y : Nat} : Walk g x y → Walk ((u,v)::g) x y := walk_mono (fun _ h => List.mem_cons_of_mem _ h)
    rcases someRoute with straight | ⟨start,last⟩ | ⟨start,last⟩
    · exact add straight
    · exact ((add start).tail (.inl List.mem_cons_self)).trans (add last)
    · exact ((add start).tail (.inr List.mem_cons_self)).trans (add last)

def Forest (g : Edges) : Prop := ∀ e ∈ g,¬ Walk (remove g [e]) e.1 e.2

def Compresses (g : Edges) (cap : Nat) : Prop :=
  ∀ marks s t,¬ Walk (remove g marks) s t →
    ∃ retained,retained ⊆ marks ∧ retained.length ≤ cap ∧ ¬ Walk (remove g retained) s t

theorem forest_compresses {g : Edges} (forest : Forest g) : Compresses g 1 := by
  intro marks s t noWalk
  classical
  induction marks with
  | nil => exact ⟨[],List.Subset.refl _,by decide,noWalk⟩
  | cons e rest ih =>
    by_cases prior : Walk (remove g rest) s t
    · have came : e ∈ remove g rest := by
        by_contra absent
        apply noWalk
        apply walk_mono _ prior
        intro z used
        have ⟨on,notRest⟩ := mem_remove.mp used
        refine mem_remove.mpr ⟨on,?_⟩
        simp only [List.mem_cons,not_or]
        exact ⟨fun same => absent (same ▸ used),notRest⟩
      have insertBack : remove g rest ⊆ e :: remove g (e::rest) := by
        intro z used
        by_cases hit : z = e
        · exact List.mem_cons.mpr (.inl hit)
        · have ⟨on,missing⟩ := mem_remove.mp used
          exact List.mem_cons.mpr (.inr (mem_remove.mpr ⟨on,by simp [hit,missing]⟩))
      have rejoin := walk_mono insertBack prior
      have old : remove g (e::rest) ⊆ remove g [e] := remove_more (by simp)
      have forbidden := forest e (mem_remove.mp came).1
      refine ⟨[e],by simp,le_rfl,fun path => forbidden ?_⟩
      have three := (walk_cons (remove g (e::rest)) e.1 e.2 s t).mp rejoin
      rcases three with straight | ⟨start,last⟩ | ⟨start,last⟩
      · exact (noWalk straight).elim
      · exact ((walk_reverse (walk_mono old start)).trans path).trans (walk_reverse (walk_mono old last))
      · exact ((walk_mono old last).trans (walk_reverse path)).trans (walk_mono old start)
    · obtain ⟨retained,sub,limited,still⟩ := ih prior
      exact ⟨retained,fun _ h => List.mem_cons_of_mem _ (sub h),limited,still⟩

private theorem remove_to_insert (g marks : Edges) (e : Nat × Nat) :
    remove (e::g) marks ⊆ e::remove g marks := by
  intro z used
  obtain ⟨came,absent⟩ := mem_remove.mp used
  exact (List.mem_cons.mp came).elim (fun eq => List.mem_cons.mpr (.inl eq))
    (fun old => List.mem_cons.mpr (.inr (mem_remove.mpr ⟨old,absent⟩)))

private theorem one_leg {g marks : Edges} {cap s u v t : Nat} (compress : Compresses g cap)
    (absent : ¬ (Walk (remove g marks) s u ∧ Walk (remove g marks) v t)) :
    ∃ retained,retained ⊆ marks ∧ retained.length ≤ cap ∧
      ¬ (Walk (remove g retained) s u ∧ Walk (remove g retained) v t) := by
  classical
  by_cases first : Walk (remove g marks) s u
  · obtain ⟨some,subset,size,no⟩ := compress marks v t (fun last => absent ⟨first,last⟩)
    exact ⟨some,subset,size,fun h => no h.2⟩
  · obtain ⟨some,subset,size,no⟩ := compress marks s u first
    exact ⟨some,subset,size,fun h => no h.1⟩

theorem compresses_add_edge {g : Edges} {cap : Nat} (positive : 0 < cap) (compress : Compresses g cap)
    (e : Nat × Nat) : Compresses (e::g) (cap+cap) := by
  classical
  intro d s t missing
  by_cases spent : e ∈ d
  · rw [remove_cons,ite_eq_left spent] at missing
    obtain ⟨a,picked,count,off⟩ := compress d s t missing
    refine ⟨e::a,fun _ h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ spent) (fun used => picked used),
      by simp; omega,?_⟩
    rw [remove_cons,ite_eq_left List.mem_cons_self]
    exact fun walk => off (walk_mono (remove_more (fun _ h => List.mem_cons_of_mem _ h)) walk)
  · rw [remove_cons,ite_eq_right spent] at missing
    have blocked := walk_cons (remove g d) e.1 e.2 s t
    obtain ⟨a,inD,aSize,avoid⟩ := compress d s t (fun h => missing (blocked.mpr (.inl h)))
    have unavailable (u v : Nat) (direction : (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)) :
        ¬ (Walk (remove g d) s u ∧ Walk (remove g d) v t) := by
      rcases direction with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fun h => missing (blocked.mpr (.inr (.inl h)))
      · exact fun h => missing (blocked.mpr (.inr (.inr h)))
    have join (b : Edges) (bD : b ⊆ d) (bSize : b.length ≤ cap)
        (long : ¬ (Walk (remove g (a++b)) s e.1 ∧ Walk (remove g (a++b)) e.2 t))
        (short : ¬ (Walk (remove g (a++b)) s e.2 ∧ Walk (remove g (a++b)) e.1 t)) :
        ∃ retained,retained ⊆ d ∧ retained.length ≤ cap+cap ∧ ¬Walk (remove (e::g) retained) s t := by
      refine ⟨a++b,fun _ h => (List.mem_append.mp h).elim (fun used => inD used) (fun used => bD used),
        by simp; omega,?_⟩
      intro seen
      have old : remove g (a++b) ⊆ remove g a := remove_more (fun _ h => List.mem_append_left _ h)
      have possibilities := (walk_cons (remove g (a++b)) e.1 e.2 s t).mp (walk_mono (remove_to_insert ..) seen)
      exact possibilities.elim (fun h => avoid (walk_mono old h)) (fun h => h.elim long short)
    by_cases left : Walk (remove g a) s e.1 ∧ Walk (remove g a) e.2 t
    · have missRight : ¬ (Walk (remove g a) s e.2 ∧ Walk (remove g a) e.1 t) :=
        fun h => avoid (left.1.trans h.2)
      obtain ⟨b,inD',count,kill⟩ := one_leg compress (unavailable e.1 e.2 (.inl ⟨rfl,rfl⟩))
      have fromA : remove g (a++b) ⊆ remove g a := remove_more (fun _ h => List.mem_append_left _ h)
      have fromB : remove g (a++b) ⊆ remove g b := remove_more (fun _ h => List.mem_append_right _ h)
      exact join b inD' count (fun h => kill ⟨walk_mono fromB h.1,walk_mono fromB h.2⟩)
        (fun h => missRight ⟨walk_mono fromA h.1,walk_mono fromA h.2⟩)
    · by_cases right : Walk (remove g a) s e.2 ∧ Walk (remove g a) e.1 t
      · obtain ⟨b,inD',count,kill⟩ := one_leg compress (unavailable e.2 e.1 (.inr ⟨rfl,rfl⟩))
        have fromA : remove g (a++b) ⊆ remove g a := remove_more (fun _ h => List.mem_append_left _ h)
        have fromB : remove g (a++b) ⊆ remove g b := remove_more (fun _ h => List.mem_append_right _ h)
        exact join b inD' count (fun h => left ⟨walk_mono fromA h.1,walk_mono fromA h.2⟩)
          (fun h => kill ⟨walk_mono fromB h.1,walk_mono fromB h.2⟩)
      · exact join [] (by simp) (Nat.zero_le _) (by simpa using left) (by simpa using right)

private theorem cut_congr {g h : Edges} (sub : g ⊆ h) (marks : Edges) :
    remove g marks ⊆ remove h marks := fun _ hit =>
  mem_remove.mpr ⟨sub ((mem_remove.mp hit).1),(mem_remove.mp hit).2⟩

theorem compresses_congr {g h : Edges} (there : g ⊆ h) (back : h ⊆ g) {cap : Nat}
    (works : Compresses h cap) : Compresses g cap := by
  intro d s t no
  obtain ⟨kept,sub,count,missing⟩ := works d s t (fun walk => no (walk_mono (cut_congr back _) walk))
  exact ⟨kept,sub,count,fun walk => missing (walk_mono (cut_congr there _) walk)⟩

theorem forest_with_exception {g : Edges} {e : Nat × Nat} (live : e ∈ g)
    (forest : Forest (remove g [e])) : Compresses g 2 := by
  have there : g ⊆ e :: remove g [e] := by
    intro p present
    by_cases eq : p = e
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr (mem_remove.mpr ⟨present,by simp [eq]⟩))
  have back : e :: remove g [e] ⊆ g := fun _ h =>
    (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ live) (fun tail => (mem_remove.mp tail).1)
  exact compresses_congr there back (compresses_add_edge (show 0 < 1 by decide) (forest_compresses forest) e)

theorem forest_with_exceptions {g : Edges} (forest : Forest g) (extra : Edges) :
    Compresses (extra ++ g) (2^extra.length) := by
  induction extra with
  | nil => exact forest_compresses forest
  | cons e rest ih =>
    have doubled := compresses_add_edge (pow_pos (by decide) _) ih e
    simpa [pow_succ,Nat.mul_two] using doubled

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut
