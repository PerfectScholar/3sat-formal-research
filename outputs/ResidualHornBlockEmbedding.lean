import ResidualHornBlock

/-! A Horn block can contain every original clause while leaving the full source search on its visible interface. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding

open Cslib.Logic.PL Cslib.Complexity

def visibleName (v : Nat) : Nat := 3 * v

def marker (l : Literal Nat) : Nat := 3 * l.1 + (if l.2 then 1 else 2)

def hiddenNames (v : Nat) : List Nat := [marker (v,false),marker (v,true)]

def hidden (f : CNF Nat) : List Nat := f.distinctVars.flatMap hiddenNames

def denial (c : Clause Nat) : Clause Nat := c.map fun l => (marker l,false)

def link (l : Literal Nat) : Clause Nat := [(visibleName l.1,l.2),(marker l,true)]

def links (v : Nat) : CNF Nat := [link (v,false),link (v,true)]

def embed (f : CNF Nat) : Query := (f.map denial ++ f.distinctVars.flatMap links,hidden f)

theorem marker_hidden {f : CNF Nat} (l : Literal Nat) (used : l.1 ∈ f.vars) : marker l ∈ hidden f := by
  apply List.mem_flatMap.mpr
  refine ⟨l.1,CNF.mem_distinctVars.mpr used,?_⟩
  obtain ⟨v,b⟩ := l
  cases b <;> simp [hiddenNames]

theorem visible_outside (f : CNF Nat) (v : Nat) : visibleName v ∉ hidden f := by
  intro seen
  obtain ⟨w,_,equal⟩ := List.mem_flatMap.mp seen
  change 3 * v ∈ [3 * w + 2,3 * w + 1] at equal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at equal
  omega

theorem link_mem {f : CNF Nat} (l : Literal Nat) (used : l.1 ∈ f.vars) : link l ∈ (embed f).1 := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨l.1,CNF.mem_distinctVars.mpr used,?_⟩
  obtain ⟨v,b⟩ := l
  cases b <;> simp [links]

theorem embed_ready (f : CNF Nat) : ready (embed f) = true := by
  apply ready_iff.mpr
  intro c hc
  rcases List.mem_append.mp hc with left | right
  · obtain ⟨before,_,rfl⟩ := List.mem_map.mp left
    simp [localClause,denial,Clause.IsHorn,List.filter_filter,List.filter_map,Function.comp_def]
  · obtain ⟨v,inSource,which⟩ := List.mem_flatMap.mp right
    have filtered (b : Bool) : localClause (hidden f) (link (v,b)) = [(marker (v,b),true)] := by
      have hiddenMark := marker_hidden (v,b) (CNF.mem_distinctVars.mp inSource)
      simp [localClause,link,visible_outside,hiddenMark]
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at which
    change (localClause (hidden f) c).IsHorn
    rcases which with rfl | rfl <;>
      simp [filtered,Clause.IsHorn]

theorem embed_width {f : CNF Nat} (ternary : ∀ c ∈ f, c.length ≤ 3) :
    ∀ c ∈ (embed f).1, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with left | right
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp left
    simpa only [denial,List.length_map] using ternary row hr
  · obtain ⟨v,_,hc⟩ := List.mem_flatMap.mp right
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> exact (by decide : 2 ≤ 3)

private theorem flatMap_length {α β : Type} (g : α → List β) (xs : List α) (k : Nat)
    (len : ∀ x, (g x).length = k) : (xs.flatMap g).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons,len,ih,Nat.mul_succ,Nat.add_comm]

theorem embed_counts (f : CNF Nat) :
    (embed f).2.length = 2 * f.distinctVars.length ∧
    (embed f).1.length = f.length + 2 * f.distinctVars.length := by
  simp [embed,hidden,flatMap_length hiddenNames f.distinctVars 2 (fun _ => rfl),
    flatMap_length links f.distinctVars 2 (fun _ => rfl)]

theorem visible_support (f : CNF Nat) (w : Nat) :
    w ∈ (embed f).1.vars ∧ w ∉ (embed f).2 ↔ ∃ v ∈ f.vars, visibleName v = w := by
  constructor
  · rintro ⟨seen,out⟩
    obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp seen
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨row,inSource,rfl⟩ := List.mem_map.mp left
      obtain ⟨l,used,equal⟩ := List.mem_map.mp hl
      have wEq : marker l = w := congrArg Prod.fst equal
      exact (out (wEq ▸ marker_hidden l (CNF.mem_vars.mpr ⟨row,inSource,l.2,by simpa using used⟩))).elim
    · obtain ⟨v,hv,which⟩ := List.mem_flatMap.mp right
      have source := CNF.mem_distinctVars.mp hv
      have one (p : Bool) (used : (w,b) ∈ link (v,p)) : visibleName v = w := by
        simp only [link,List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with h | h
        · exact (congrArg Prod.fst h).symm
        · have eq : marker (v,p) = w := (congrArg Prod.fst h).symm
          exact (out (eq ▸ marker_hidden (v,p) source)).elim
      simp only [links,List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with rfl | rfl
      · exact ⟨v,source,one false hl⟩
      · exact ⟨v,source,one true hl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨CNF.mem_vars.mpr ⟨link (v,true),link_mem (v,true) hv,true,by simp [link]⟩,visible_outside f v⟩

def markerValue (a : Assignment) (w : Nat) : Bool := !(a (visibleName (w / 3)) == (w % 3 == 1))

private theorem marker_value (a : Assignment) (l : Literal Nat) :
    markerValue a (marker l) = !l.eval (a ∘ visibleName) := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [markerValue,marker,Literal.eval] <;> congr 2 <;> omega

theorem embed_pointwise (f : CNF Nat) (a : Assignment) :
    project (embed f).1.eval (embed f).2 a = f.eval (a ∘ visibleName) := by
  apply Bool.eq_iff_iff.mpr
  rw [project_exact]
  constructor
  · rintro ⟨b,same,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have seen : denial c ∈ (embed f).1 := List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨m,hm,mval⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ seen)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    have source : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨c,hc,l.2,by simpa using hl⟩
    have enforces := (CNF.eval_eq_true_iff ..).mp model _ (link_mem l source)
    have val : l.eval (a ∘ visibleName) = true := by
      have z : b (marker l) = false := mval
      simpa [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,Function.comp_def,z,
        same _ (visible_outside f l.1)] using enforces
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Literal.eval] using val⟩
  · intro model
    let b := assemble (hidden f) a (markerValue a)
    have visible (v : Nat) : b (visibleName v) = a (visibleName v) :=
      agreement (hidden f) a (markerValue a) (visibleName v) (visible_outside f v)
    have mark (l : Literal Nat) (hv : l.1 ∈ f.vars) : b (marker l) = !l.eval (a ∘ visibleName) := by
      simpa only [b,assemble,ite_eq_left (marker_hidden l hv)] using marker_value a l
    refine ⟨b,agreement (hidden f) a (markerValue a),(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨row,inSource,rfl⟩ := List.mem_map.mp left
      obtain ⟨l,hl,val⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ inSource)
      have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,inSource,l.2,by simpa using hl⟩
      have truth : l.eval (a ∘ visibleName) = true := by simpa [Literal.eval] using val
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(marker l,false),List.mem_map.mpr ⟨l,hl,rfl⟩,by simp [mark l used,truth]⟩
    · obtain ⟨v,hv,which⟩ := List.mem_flatMap.mp right
      have one (p : Bool) : (link (v,p)).eval b = true := by
        have m := mark (v,p) (CNF.mem_distinctVars.mp hv)
        cases p <;> cases h : a (visibleName v) <;>
          simp [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,m,visible,h]
      simp only [links,List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with rfl | rfl
      · exact one false
      · exact one true

theorem embed_satisfiable (f : CNF Nat) : (embed f).1.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    have holds := (project_exact (embed f).1.eval (embed f).2 b).mpr ⟨b,fun _ _ => rfl,model⟩
    exact ⟨b ∘ visibleName,embed_pointwise f b ▸ holds⟩
  · rintro ⟨b,model⟩
    let a (v : Nat) := b (v / 3)
    have equal : a ∘ visibleName = b := by
      funext v
      simp [a,visibleName]
    have holds : project (embed f).1.eval (embed f).2 a = true := by rw [embed_pointwise,equal]; exact model
    obtain ⟨w,_,valid⟩ := (project_exact _ _ _).mp holds
    exact ⟨w,valid⟩

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.embed_ready
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.visible_support
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.embed_pointwise
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Embedding.embed_satisfiable
