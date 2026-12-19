import ResidualAffineCoverLeafNative

/-! Peel a denial when at most two retained denials jointly cover all
of its overlaps. Containment in their union is an affine test on every
pair of equations that could witness a miss. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverTwoParents

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials bottom strip strip_sublist strip_short)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 15000
set_option maxHeartbeats 3900000

abbrev Parents := Equations × Equations
abbrev Transfer := Equations × Parents
abbrev Trail := List Transfer
abbrev State := Query × Trail
abbrev Context := (Equations × Equations) × Denials
abbrev Test := (Equations × Equations) × Parents

def misses (p : Equations × Parents) : Bool :=
  p.2.1.any fun e => p.2.2.any fun f =>
    XORSAT.solve (AffineWidthTwo.negate e :: AffineWidthTwo.negate f :: p.1)

theorem misses_exact (g : Equations) (l r : Equations) :
    misses (g,(l,r)) = true ↔ ∃ a : Assignment, g.Holds a ∧ ¬ l.Holds a ∧ ¬ r.Holds a := by
  classical
  simp only [misses,List.any_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,
    AffineSystem.Holds,List.forall_mem_cons,AffineWidthTwo.negate_exact]
  constructor
  · rintro ⟨e,he,f,hf,a,noe,nof,base⟩
    exact ⟨a,base,fun good => noe (good _ he),fun good => nof (good _ hf)⟩
  · rintro ⟨a,base,left,right⟩
    push Not at left right
    obtain ⟨e,he,noe⟩ := left
    obtain ⟨f,hf,nof⟩ := right
    exact ⟨e,he,f,hf,a,noe,nof,base⟩

def covers (p : Context × Parents) : Bool :=
  p.1.2.all fun d => !misses ((p.1.1.2 ++ d) ++ p.1.1.1,p.2)

def Dominates (base child : Equations) (rest : Denials) (p : Parents) : Prop :=
  ∀ d ∈ rest, ∀ a : Assignment, base.Holds a → child.Holds a → d.Holds a →
    p.1.Holds a ∨ p.2.Holds a

theorem covers_exact (q : Context) (p : Parents) :
    covers (q,p) = true ↔ Dominates q.1.1 q.1.2 q.2 p := by
  classical
  simp only [covers,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Dominates]
  constructor
  · intro good d hd a base child on
    by_contra! missed
    exact good d hd ((misses_exact _ _ _).mpr
      ⟨a,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨child,on⟩,base⟩,missed⟩)
  · intro good d hd bad
    obtain ⟨a,model,n₁,n₂⟩ := (misses_exact _ _ _).mp bad
    obtain ⟨local_,base⟩ := (holds_append ..).mp model
    obtain ⟨child,on⟩ := (holds_append ..).mp local_
    exact (good d hd a base child on).elim n₁ n₂

def withLeft (q : Context) (l : Equations) : Option Parents :=
  ((bottom :: q.2).find? (fun r => covers (q,(l,r)))).map (l, ·)

def pickParents (q : Context) : Option Parents :=
  (bottom :: q.2).findSome? (withLeft q)

def tryChild (q : Query) (d : Equations) : Option Transfer :=
  let context := ((q.1,d),strip q.2 d)
  ((AffineCoverLeaf.parent context).map (fun p => (p,bottom))).orElse
    (fun _ => pickParents context) |>.map (d, ·)

def pick (q : Query) : Option Transfer := q.2.findSome? (tryChild q)

def Supported (root : Denials) (t : Transfer) : Prop :=
  t.1 ∈ root ∧ (t.2.1 = bottom ∨ t.2.1 ∈ root) ∧ (t.2.2 = bottom ∨ t.2.2 ∈ root)

private theorem withLeft_spec {q : Context} {l : Equations} {p : Parents}
    (hit : withLeft q l = some p) :
    p.1 = l ∧ p.2 ∈ bottom :: q.2 ∧ covers (q,p) = true := by
  obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨rfl,List.mem_of_find?_eq_some found,List.find?_some (p := fun x => covers (q,(l,x))) found⟩

theorem pickParents_exact (q : Context) :
    (pickParents q).isSome = true ↔ ∃ l ∈ bottom :: q.2, ∃ r ∈ bottom :: q.2,
      Dominates q.1.1 q.1.2 q.2 (l,r) := by
  constructor
  · intro found
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨l,used,chosen⟩ := List.exists_of_findSome?_eq_some hp
    obtain ⟨rfl,other,cover⟩ := withLeft_spec chosen
    exact ⟨p.1,used,p.2,other,(covers_exact q p).mp cover⟩
  · rintro ⟨l,hl,r,hr,good⟩
    apply Bool.eq_true_of_not_eq_false
    intro dead
    have nil : pickParents q = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp dead)
    have no := List.findSome?_eq_none_iff.mp nil l hl
    unfold withLeft at no
    have nothing := Option.map_eq_none_iff.mp no
    exact (List.find?_eq_none.mp nothing r hr) ((covers_exact q (l,r)).mpr good)

private theorem tryChild_spec {q : Query} {d : Equations} {t : Transfer}
    (hit : tryChild q d = some t) :
    t.1 = d ∧
    (t.2.1 = bottom ∨ t.2.1 ∈ strip q.2 d) ∧ (t.2.2 = bottom ∨ t.2.2 ∈ strip q.2 d) ∧
      Dominates q.1 d (strip q.2 d) t.2 := by
  let ctx : Context := ((q.1,d),strip q.2 d)
  unfold tryChild at hit
  dsimp only at hit
  cases first : AffineCoverLeaf.parent ctx with
  | some single =>
    change (((AffineCoverLeaf.parent ctx).map (fun p => (p,bottom))).orElse
      (fun _ => pickParents ctx)).map (d, ·) = some t at hit
    rw [first] at hit
    have eq : (d,(single,bottom)) = t := Option.some.inj hit
    subst t
    exact ⟨rfl,List.mem_cons.mp (List.mem_of_find?_eq_some first),.inl rfl,
      fun e he a base hd bad => .inl ((AffineCoverLeaf.covers_exact ctx single).mp
        (List.find?_some first) e he a base hd bad)⟩
  | none =>
    change (((AffineCoverLeaf.parent ctx).map (fun p => (p,bottom))).orElse
      (fun _ => pickParents ctx)).map (d, ·) = some t at hit
    rw [first] at hit
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨l,usedLeft,left⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨eq,usedRight,valid⟩ := withLeft_spec left
    exact ⟨rfl,List.mem_cons.mp (eq.symm ▸ usedLeft),List.mem_cons.mp usedRight,
      (covers_exact ctx p).mp valid⟩

theorem pick_spec {q : Query} {t : Transfer} (hit : pick q = some t) :
    t.1 ∈ q.2 ∧ (t.2.1 = bottom ∨ t.2.1 ∈ strip q.2 t.1) ∧
    (t.2.2 = bottom ∨ t.2.2 ∈ strip q.2 t.1) ∧
    Dominates q.1 t.1 (strip q.2 t.1) t.2 := by
  obtain ⟨d,used,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨eq,left,right,valid⟩ := tryChild_spec found
  exact ⟨eq.symm ▸ used,eq.symm ▸ left,eq.symm ▸ right,eq.symm ▸ valid⟩

def advance (st : State) : State :=
  (pick st.1).elim st fun t => ((st.1.1,strip st.1.2 t.1),t :: st.2)

def initial (q : Query) : State := (q,[])

def sweep (q : Query) : State := advance^[q.2.length] (initial q)

theorem advance_shrinks {st : State} {t : Transfer} (hit : pick st.1 = some t) :
    (advance st).1.2.length < st.1.2.length := by
  simpa only [advance,hit,Option.elim_some] using strip_short (pick_spec hit).1

theorem rounds_invariants (q : Query) (n : Nat) :
    let st := (advance^[n]) (initial q)
    st.1.1 = q.1 ∧ st.1.2.Sublist q.2 ∧ st.2.length ≤ n ∧ ∀ t ∈ st.2, Supported q.2 t := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let st := (advance^[n]) (initial q)
    change (advance st).1.1 = q.1 ∧ (advance st).1.2.Sublist q.2 ∧
      (advance st).2.length ≤ n + 1 ∧ ∀ t ∈ (advance st).2,Supported q.2 t
    obtain ⟨base,rest,count,members⟩ := ih
    cases hit : pick st.1 with
    | none =>
      simp only [advance,hit,Option.elim_none]
      exact ⟨base,rest,count.trans (Nat.le_succ n),members⟩
    | some t =>
      obtain ⟨used,left,right,_⟩ := pick_spec hit
      have src (e : Equations) (he : e ∈ strip st.1.2 t.1) : e ∈ q.2 :=
        rest.subset ((strip_sublist _ _).subset he)
      simp only [advance,hit,Option.elim_some,List.length_cons,List.forall_mem_cons]
      exact ⟨base,(strip_sublist _ _).trans rest,Nat.succ_le_succ count,
        ⟨⟨rest.subset used,left.imp id (src _),right.imp id (src _)⟩,members⟩⟩

theorem sweep_stops (q : Query) : pick (sweep q).1 = none := by
  have go (n : Nat) (st : State) (bound : st.1.2.length ≤ n) : pick (advance^[n] st).1 = none := by
    induction n generalizing st with
    | zero =>
      change pick st.1 = none
      cases hit : pick st.1 with
      | none => rfl
      | some t => have less := advance_shrinks hit; omega
    | succ n ih =>
      cases hit : pick st.1 with
      | none =>
        have unchanged : advance st = st := by simp [advance,hit]
        rwa [Function.iterate_fixed unchanged]
      | some t =>
        rw [Function.iterate_succ_apply]
        exact ih (advance st) (by have less := advance_shrinks hit; omega)
  exact go _ _ le_rfl

#print axioms misses_exact
#print axioms covers_exact
#print axioms pickParents_exact
#print axioms pick_spec
#print axioms advance_shrinks
#print axioms rounds_invariants
#print axioms sweep_stops

end CanonicalResidual.PhaseJoin.AffineCoverTwoParents
