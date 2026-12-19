import ResidualScopeGuardComparableCore

/-! A pair of active guards represents the whole active theory under the triangle check. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComparable

open Cslib.Logic.PL
open GuardComponents (Block Query splitRows accepts)
open GuardUnits (group group_spec background)
open GuardPrivate (allKeys)

theorem two_cover {A : Type} [DecidableEq A] (rel : A → A → Prop)
    (identity : ∀ a, rel a a) (chain : ∀ {a b c}, rel a b → rel b c → rel a c)
    (s : Finset A) (live : s.Nonempty)
    (triple : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      rel a b ∨ rel b a ∨ rel a c ∨ rel c a ∨ rel b c ∨ rel c b) :
    ∃ p ∈ s, ∃ q ∈ s, ∀ t ∈ s, rel p t ∨ rel q t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : s.card ≤ 2
    · obtain ⟨p,hp⟩ := live
      by_cases equal : ∀ t ∈ s, t = p
      · exact ⟨p,hp,p,hp,fun t used => Or.inl (equal t used ▸ identity p)⟩
      · push Not at equal
        obtain ⟨q,hq,diff⟩ := equal
        refine ⟨p,hp,q,hq,fun t used => ?_⟩
        by_cases first : t = p
        · exact Or.inl (first ▸ identity p)
        · by_cases second : t = q
          · exact Or.inr (second ▸ identity q)
          · exact (Nat.not_lt_of_ge small (Finset.two_lt_card.mpr
              ⟨p,hp,q,hq,t,used,Ne.symm diff,Ne.symm first,Ne.symm second⟩)).elim
    · obtain ⟨a,ha,b,hb,c,hc,dab,dac,dbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
      have remove (u v : A) (hu : u ∈ s) (hv : v ∈ s) (diff : u ≠ v) (strong : rel u v) :
          ∃ p ∈ s, ∃ q ∈ s, ∀ t ∈ s, rel p t ∨ rel q t := by
        let smaller := s.erase v
        have inside : smaller ⊆ s := Finset.erase_subset _ _
        have keep : u ∈ smaller := Finset.mem_erase.mpr ⟨diff,hu⟩
        obtain ⟨p,hp,q,hq,rep⟩ := ih smaller (Finset.erase_ssubset hv) ⟨u,keep⟩
          (fun x hx y hy z hz => triple x (inside hx) y (inside hy) z (inside hz))
        refine ⟨p,inside hp,q,inside hq,fun t ht => ?_⟩
        by_cases same : t = v
        · subst t
          exact (rep u keep).imp (fun h => chain h strong) (fun h => chain h strong)
        · exact rep t (Finset.mem_erase.mpr ⟨same,ht⟩)
      rcases triple a ha b hb c hc with h | h | h | h | h | h
      · exact remove a b ha hb dab h
      · exact remove b a hb ha dab.symm h
      · exact remove a c ha hc dac h
      · exact remove c a hc ha dac.symm h
      · exact remove b c hb hc dbc h
      · exact remove c b hc hb dbc.symm h

private theorem active_models (b : Block) (x a : Nat → Bool) :
    accepts b x a ↔ ∀ k ∈ allKeys b, k.eval x = false → (context b k).eval a = true := by
  constructor
  · intro good k _ active
    have groupSat (j : Clause Nat) (off : j.eval x = false) : (group b j).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c found
      obtain ⟨r,used,key,rfl⟩ := group_spec.mp found
      have yes := good r used
      rw [key] at yes
      exact yes.resolve_left (by simp [off])
    simp only [context,CNF.eval_append,Bool.and_eq_true]
    exact ⟨groupSat [] rfl,groupSat k active⟩
  · intro contexts r used
    by_cases hit : r.1.eval x = true
    · exact Or.inl hit
    · apply Or.inr
      have h := contexts r.1 (mem_allKeys.mpr (Or.inr ⟨r,used,rfl⟩)) (Bool.eq_false_of_not_eq_true hit)
      simp only [context,CNF.eval_append,Bool.and_eq_true] at h
      exact (CNF.eval_eq_true_iff ..).mp h.2 _ (group_spec.mpr ⟨r,used,rfl,rfl⟩)

theorem projection_exact {b : Block} (short : narrow b = true)
    (checked : noTriangle (allKeys b) (loose (table (cells b))) = true) (x : Nat → Bool) :
    (clauseRows (table (cells b))).eval x = true ↔ ∃ a, accepts b x a := by
  rw [clauses_exact short x]
  constructor
  · intro compatible
    let active := ((allKeys b).filter fun k => !k.eval x).toFinset
    have mem (k : Clause Nat) : k ∈ active ↔ k ∈ allKeys b ∧ k.eval x = false := by
      simp only [active,List.mem_toFinset,List.mem_filter,Bool.not_eq_true']
    have live : active.Nonempty := ⟨[],(mem []).mpr ⟨mem_allKeys.mpr (Or.inl rfl),rfl⟩⟩
    have pair (p : Clause Nat) (hp : p ∈ active) (q : Clause Nat) (hq : q ∈ active) :=
      compatible p ((mem p).mp hp).1 q ((mem q).mp hq).1 ((mem p).mp hp).2 ((mem q).mp hq).2
    obtain ⟨p,hp,q,hq,covers⟩ := two_cover (Implies b)
      (fun _ _ h => h) (fun pq qr a h => qr a (pq a h)) active live
      (fun r hr s hs t ht => noTriangle_sound short checked
        ((mem r).mp hr).1 ((mem s).mp hs).1 ((mem t).mp ht).1
        (pair r hr s hs) (pair r hr t ht) (pair s hs t ht))
    obtain ⟨a,yes⟩ := pair p hp q hq
    simp only [CNF.eval_append,Bool.and_eq_true] at yes
    refine ⟨a,(active_models b x a).mpr (fun k used off => ?_)⟩
    exact (covers k ((mem k).mpr ⟨used,off⟩)).elim (fun go => go a yes.1) (fun go => go a yes.2)
  · rintro ⟨a,model⟩ p hp q hq offP offQ
    have h := (active_models b x a).mp model
    exact ⟨a,by simp [CNF.eval_append,h p hp offP,h q hq offQ]⟩

def finish (ks : CNF Nat) (rs : List Record) : Option (CNF Nat) :=
  if noTriangle ks (loose rs) then some (clauseRows rs) else none

def compileBlock (b : Block) : Option (CNF Nat) :=
  if narrow b then finish (allKeys b) (table (cells b)) else none

def compile (q : Query) : Option (CNF Nat) := compileBlock (splitRows q)

theorem compile_exact {q : Query} {g : CNF Nat} (found : compile q = some g) (x : Nat → Bool) :
    g.eval x = true ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  let b := splitRows q
  change compileBlock b = some g at found
  by_cases short : narrow b = true
  · by_cases checked : noTriangle (allKeys b) (loose (table (cells b))) = true
    · have eq : clauseRows (table (cells b)) = g := by simpa [compileBlock,finish,short,checked] using found
      rw [← eq,projection_exact short checked]
      apply exists_congr
      intro a
      constructor
      · intro model
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r used
        rw [eval_blend,Bool.or_eq_true]
        exact model _ (List.mem_map_of_mem used)
      · intro model r used
        obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
        have row := (CNF.eval_eq_true_iff ..).mp model c seen
        rwa [eval_blend,Bool.or_eq_true] at row
    · simp [compileBlock,finish,short,checked] at found
  · simp [compileBlock,short] at found

theorem compile_sat {q : Query} {g : CNF Nat} (found : compile q = some g) :
    g.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨x,sat⟩
    obtain ⟨a,live⟩ := (compile_exact found x).mp sat
    exact ⟨_,live⟩
  · rintro ⟨x,sat⟩
    refine ⟨x,(compile_exact found x).mpr ⟨x,?_⟩⟩
    have same : blend q.2 x x = x := by
      funext v
      simp [blend]
    rwa [same]

def attempt (q : Query) : Option Bool := (compile q).bind GuardGroups.finishBinary

def run (q : Query) : Option Bool := (attempt q).orElse (fun _ => GuardPrivate.run q)

theorem attempt_exact {q : Query} {b : Bool} (got : attempt q = some b) :
    b = true ↔ q.1.Satisfiable := by
  obtain ⟨g,compiled,solved⟩ := Option.bind_eq_some_iff.mp got
  exact (GuardGroups.finishBinary_exact solved).trans (compile_sat compiled)

theorem run_exact {q : Query} {b : Bool} (got : run q = some b) :
    b = true ↔ q.1.Satisfiable := by
  cases c : attempt q with
  | none => exact GuardPrivate.run_exact (by simpa [run,c] using got)
  | some answer =>
    have eq : answer = b := by simpa [run,c] using got
    exact attempt_exact (eq ▸ c)

end CanonicalResidual.PinSummary.ExteriorScope.GuardComparable
