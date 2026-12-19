import ResidualPhaseMixedWidth

namespace CanonicalResidual.ProjectionWidth.Component

open Cslib.Logic.PL
open Unate (Phases names model clause_failed false_sign)
open Implicate (Binary pair pair_eval pair_width mem_alphabet)

abbrev Board := List Phases

def side (p : Phases) (b : Bool) : CNF Nat := if b then p.2 else p.1

def collect (ps : Board) (b : Bool) : CNF Nat := ps.flatMap (side · b)

def join (ps : Board) : Phases := (collect ps false, collect ps true)

def Apart (p q : Phases) : Prop := ∀ v ∈ names p, v ∉ names q

def DisjointBoard (ps : Board) : Prop := ps.Pairwise Apart

def BothSat (p : Phases) : Prop := p.1.Satisfiable ∧ p.2.Satisfiable

def AcceptsUnits (p : Phases) (a : Nat → Bool) : Prop :=
  ∀ b : Bool, ∀ l : Literal Nat, [l] ∈ side (pair p) b → l.eval a = true

def Safe (p : Phases) (a : Nat → Bool) : Prop :=
  Covered 3 (names p) (model p) a ∧ AcceptsUnits p a

theorem side_join (ps : Board) (b : Bool) : side (join ps) b = collect ps b := by cases b <;> rfl

theorem collect_eval (ps : Board) (b : Bool) (a : Nat → Bool) :
    (collect ps b).eval a = true ↔ ∀ p ∈ ps, (side p b).eval a = true := by
  simp only [collect, CNF.eval_eq_true_iff, List.mem_flatMap]
  constructor
  · intro all p hp r hr
    exact all r ⟨p, hp, hr⟩
  · rintro all r ⟨p,hp,hr⟩
    exact all p hp r hr

theorem name_side {p : Phases} {b : Bool} {v : Nat} (used : v ∈ (side p b).vars) : v ∈ names p := by
  cases b
  · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr used)
  · exact List.mem_append_right _ (CNF.mem_distinctVars.mpr used)

theorem in_names {p : Phases} {v : Nat} : v ∈ names p ↔ ∃ b : Bool, v ∈ (side p b).vars := by
  simp only [names, List.mem_append, CNF.mem_distinctVars, Bool.exists_bool]
  rfl

theorem names_join {ps : Board} {v : Nat} : v ∈ names (join ps) ↔ ∃ p ∈ ps, v ∈ names p := by
  constructor
  · rintro h
    obtain ⟨b,taken⟩ := in_names.mp h
    rw [side_join] at taken
    obtain ⟨r,hr,sign,seen⟩ := CNF.mem_vars.mp taken
    obtain ⟨p,hp,fromP⟩ := List.mem_flatMap.mp hr
    exact ⟨p,hp,name_side (CNF.mem_vars.mpr ⟨r,fromP,sign,seen⟩)⟩
  · rintro ⟨p,hp,used⟩
    obtain ⟨b,sideUsed⟩ := in_names.mp used
    obtain ⟨r,hr,sign,seen⟩ := CNF.mem_vars.mp sideUsed
    apply in_names.mpr
    refine ⟨b,?_⟩
    rw [side_join]
    exact CNF.mem_vars.mpr ⟨r,List.mem_flatMap.mpr ⟨p,hp,hr⟩,sign,seen⟩

theorem glue {ps : Board} (isolated : DisjointBoard ps) (P : Phases → (Nat → Bool) → Prop)
    (locality : ∀ p ∈ ps, ∀ x y, (∀ v ∈ names p, x v = y v) → P p y → P p x)
    (each : ∀ p ∈ ps, ∃ a, P p a) : ∃ a, ∀ p ∈ ps, P p a := by
  induction ps with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons head tail ih =>
    obtain ⟨avoids, rest⟩ := List.pairwise_cons.mp isolated
    obtain ⟨a, ha⟩ := each head List.mem_cons_self
    obtain ⟨b, hb⟩ := ih rest (fun p hp => locality p (List.mem_cons_of_mem _ hp))
      (fun p hp => each p (List.mem_cons_of_mem _ hp))
    let z (v : Nat) := if v ∈ names head then a v else b v
    refine ⟨z, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | inside
    · exact locality _ hp z a (fun v hv => by simp [z,hv]) ha
    · apply locality _ hp z b _ (hb p inside)
      intro v hv
      have other : v ∉ names head := fun h => avoids p inside v h hv
      simp [z,other]

theorem pairwise_names {ps : Board} (h : DisjointBoard ps) {p q : Phases} (hp : p ∈ ps) (hq : q ∈ ps)
    (different : p ≠ q) : Apart p q := by
  induction ps with
  | nil => simp at hp
  | cons hd tl ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with rfl | inp
    · exact first q ((List.mem_cons.mp hq).resolve_left (Ne.symm different))
    rcases List.mem_cons.mp hq with rfl | inq
    · exact fun v hit on => first p inp v on hit
    · exact ih tail inp inq

theorem side_binary {p : Phases} (h : Binary p) (b : Bool) : ∀ r ∈ side p b, r.length ≤ 2 := by
  cases b
  · exact h.1
  · exact h.2

theorem basis_side {p : Phases} (h : Binary p) (b : Bool) (a : Nat → Bool) :
    (side (pair p) b).eval a = (side p b).eval a := by
  cases b
  · exact (pair_eval h a).1
  · exact (pair_eval h a).2

theorem basis_lit_name {p : Phases} (h : Binary p) {b : Bool} {r : Clause Nat}
    (hr : r ∈ side (pair p) b) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ names p :=
  mem_alphabet.mp ((pair_width h b r hr).2.2 hl)

private theorem fails_agree {a b : Nat → Bool} {r : Clause Nat}
    (same : ∀ l ∈ r, b l.1 = a l.1) (no : r.eval a = false) : r.eval b = false := by
  apply clause_failed.mpr
  intro l hl
  simpa only [Literal.eval, same l hl] using clause_failed.mp no l hl

theorem bad_row {f : CNF Nat} {a : Nat → Bool} (h : f.eval a ≠ true) : ∃ r ∈ f, r.eval a = false := by
  by_contra! all
  exact h ((CNF.eval_eq_true_iff ..).mpr fun r hr => Bool.eq_true_of_not_eq_false (all r hr))

theorem local_cover {ps : Board} {a : Nat → Bool} (h : Covered 3 (names (join ps)) (model (join ps)) a)
    {p : Phases} (hp : p ∈ ps) : Covered 3 (names p) (model p) a := by
  intro xs cap scope
  obtain ⟨b, yes, same⟩ := h xs cap (fun v hv => names_join.mpr ⟨p,hp,scope hv⟩)
  refine ⟨b, ?_, same⟩
  rcases yes with good | good
  · exact Or.inl ((collect_eval ps false b).mp good p hp)
  · exact Or.inr ((collect_eval ps true b).mp good p hp)

private theorem no_short_across {ps : Board} (binary : ∀ p ∈ ps, Binary p) {a : Nat → Bool}
    (h : Covered 3 (names (join ps)) (model (join ps)) a)
    {p q : Phases} (hp : p ∈ ps) (hq : q ∈ ps) (b : Bool)
    {r s : Clause Nat} (hr : r ∈ side (pair p) b) (hs : s ∈ side (pair q) (!b))
    (badR : r.eval a = false) (badS : s.eval a = false) : 3 < (r ++ s).length := by
  by_contra! cap
  let namesHere := (r ++ s).map Prod.fst
  have valid : namesHere ⊆ names (join ps) := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact (List.mem_append.mp hl).elim
      (fun used => names_join.mpr ⟨p,hp,basis_lit_name (binary p hp) hr used⟩)
      (fun used => names_join.mpr ⟨q,hq,basis_lit_name (binary q hq) hs used⟩)
  obtain ⟨x,yes,agrees⟩ := h namesHere (by simpa [namesHere] using cap) valid
  have noP : (side (pair p) b).eval x ≠ true := fun good => by
    have hit := (CNF.eval_eq_true_iff ..).mp good r hr
    have refuse := fails_agree (fun l hl => agrees l.1 (List.mem_map_of_mem (List.mem_append_left _ hl))) badR
    simp [refuse] at hit
  have noQ : (side (pair q) (!b)).eval x ≠ true := fun good => by
    have hit := (CNF.eval_eq_true_iff ..).mp good s hs
    have refuse := fails_agree (fun l hl => agrees l.1 (List.mem_map_of_mem (List.mem_append_right _ hl))) badS
    simp [refuse] at hit
  cases b
  · exact yes.elim (fun good => noP ((basis_side (binary p hp) false x).trans ((collect_eval ps false x).mp good p hp)))
      (fun good => noQ ((basis_side (binary q hq) true x).trans ((collect_eval ps true x).mp good q hq)))
  · exact yes.elim (fun good => noQ ((basis_side (binary q hq) false x).trans ((collect_eval ps false x).mp good q hq)))
      (fun good => noP ((basis_side (binary p hp) true x).trans ((collect_eval ps true x).mp good p hp)))

theorem safe_of_hole {ps : Board} (binary : ∀ p ∈ ps, Binary p) {a : Nat → Bool}
    (h : Covered 3 (names (join ps)) (model (join ps)) a) (failed : ¬ model (join ps) a) :
    ∀ p ∈ ps, Safe p a := by
  intro p hp
  refine ⟨local_cover h hp, fun b l hl => ?_⟩
  have globalBad (sign : Bool) : (collect ps sign).eval a ≠ true := by
    cases sign
    · exact fun yes => failed (Or.inl yes)
    · exact fun yes => failed (Or.inr yes)
  have other : ∃ q ∈ ps, ∃ r ∈ side (pair q) (!b), r.eval a = false := by
    by_contra! all
    apply globalBad (!b)
    apply (collect_eval ..).mpr
    intro q hq
    rw [← basis_side (binary q hq)]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => Bool.eq_true_of_not_eq_false (all q hq r hr)
  obtain ⟨q,hq,r,hr,badR⟩ := other
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have badUnit : Clause.eval a [l] = false := by simp [Clause.eval_cons,bad]
  have large := no_short_across binary h hp hq b hl hr badUnit badR
  have small := (pair_width (binary q hq) (!b) r hr).1
  simp only [List.length_append, List.length_singleton] at large
  omega

private theorem model_collected_with_pins {ps : Board} (disjoint : DisjointBoard ps)
    (sign : Bool) (a : Nat → Bool) (xs : List Nat) (scope : xs ⊆ names (join ps))
    (each : ∀ p ∈ ps, ∃ v, (side p sign).eval v = true ∧ ∀ x ∈ xs, x ∈ names p → v x = a x) :
    ∃ v, (collect ps sign).eval v = true ∧ ∀ x ∈ xs, v x = a x := by
  let P (p : Phases) (v : Nat → Bool) :=
    (side p sign).eval v = true ∧ ∀ x ∈ xs, x ∈ names p → v x = a x
  have preserves (p : Phases) (_ : p ∈ ps) (x y : Nat → Bool) (agr : ∀ v ∈ names p, x v = y v) (ok : P p y) :
      P p x := by
    refine ⟨(CNF.eval_congr (fun _ hv => agr _ (name_side hv))).trans ok.1, ?_⟩
    exact fun v hv used => (agr v used).trans (ok.2 v hv used)
  obtain ⟨v, hv⟩ := glue disjoint P preserves each
  exact ⟨v,(collect_eval ..).mpr (fun p hp => (hv p hp).1), fun x hx => by
    obtain ⟨p,hp,hit⟩ := names_join.mp (scope hx)
    exact (hv p hp).2 x hx hit⟩

theorem cover_of_safe {ps : Board} (disjoint : DisjointBoard ps) (binary : ∀ p ∈ ps, Binary p)
    (sat : ∀ p ∈ ps, BothSat p) {a : Nat → Bool} (insideSafe : ∀ p ∈ ps, Safe p a) :
    Covered 3 (names (join ps)) (model (join ps)) a := by
  classical
  intro xs small scope
  by_contra missing
  have blocked (b : Bool) : ∃ p ∈ ps, ¬ ∃ v, (side p b).eval v = true ∧ ∀ x ∈ xs, x ∈ names p → v x = a x := by
    by_contra! every
    obtain ⟨v,yes,same⟩ := model_collected_with_pins disjoint b a xs scope every
    apply missing
    exact ⟨v, by cases b; exacts [Or.inl yes, Or.inr yes], same⟩
  obtain ⟨p,hp,badP⟩ := blocked false
  obtain ⟨q,hq,badQ⟩ := blocked true
  have different : p ≠ q := by
    intro eq
    subst q
    let inside := xs.filter ((names p).contains)
    obtain ⟨v,hit,same⟩ := (insideSafe p hp).1 inside ((List.length_filter_le ..).trans small)
      (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
    have good (x : Nat) (hx : x ∈ xs) (named : x ∈ names p) : v x = a x :=
      same x (List.mem_filter.mpr ⟨hx,List.contains_iff_mem.mpr named⟩)
    exact hit.elim (fun yes => badP ⟨v,yes,good⟩) (fun yes => badQ ⟨v,yes,good⟩)
  have denial (p : Phases) (hp : p ∈ ps) (b : Bool)
      (bad : ¬ ∃ v, (side p b).eval v = true ∧ ∀ x ∈ xs, x ∈ names p → v x = a x) :
      ∃ r ∈ side (pair p) b, r.length = 2 ∧ r.Nodup ∧ r ⊆ xs.map (fun v => (v, !a v)) := by
    let fixed := (xs.filter (names p).contains).map fun v => (v,!a v)
    have den : Clause.eval a fixed = false := by
      apply clause_failed.mpr
      intro l hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      cases bit : a v <;> simp [Literal.eval,bit]
    have vocab : fixed ⊆ Implicate.alphabet p := by
      intro l hl
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact mem_alphabet.mpr (List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
    have ent : BinarySubclause.Entails (side p b) fixed := by
      intro v yes
      apply Bool.eq_true_of_not_eq_false
      intro no
      apply bad
      refine ⟨v,yes,fun x hx used => ?_⟩
      have listing : (x,!a x) ∈ fixed := List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,List.contains_iff_mem.mpr used⟩)
      exact Bool.not_inj (false_sign (clause_failed.mp no _ listing)).symm
    have found : ∃ r ∈ side (pair p) b, r ⊆ fixed := by
      cases b
      · exact Implicate.small_witness (binary p hp).1 vocab ent den
      · exact Implicate.small_witness (binary p hp).2 vocab ent den
    obtain ⟨r,hr,sub⟩ := found
    have noRow : r.eval a = false := clause_failed.mpr fun l hl => clause_failed.mp den l (sub hl)
    have facts := pair_width (binary p hp) b r hr
    have length : r.length = 2 := by
      rcases r with _ | ⟨l, _ | ⟨m, tail⟩⟩
      · have model : (side p b).Satisfiable := by cases b; exacts [(sat p hp).1, (sat p hp).2]
        obtain ⟨v,yes⟩ := model
        have impossible := (CNF.eval_eq_true_iff ..).mp ((basis_side (binary p hp) b v).trans yes) [] hr
        simp at impossible
      · have yes := (insideSafe p hp).2 b l hr
        simp [Clause.eval_cons, yes] at noRow
      · simp only [List.length_cons] at *
        omega
    exact ⟨r,hr,length,facts.2.1,fun l hl => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (sub hl)
      exact List.mem_map_of_mem (List.mem_filter.mp hx).1⟩
  obtain ⟨r,hr,rn,ru,rs⟩ := denial p hp false badP
  obtain ⟨s,hs,sn,su,ss⟩ := denial q hq true badQ
  have apart := pairwise_names disjoint hp hq different
  have appended : (r ++ s).Nodup := List.pairwise_append.mpr ⟨ru,su,fun l hl m hm same =>
    apart l.1 (basis_lit_name (binary p hp) hr hl) (same ▸ basis_lit_name (binary q hq) hs hm)⟩
  have bound := appended.length_le_of_subset (show r ++ s ⊆ xs.map (fun v => (v,!a v)) from
    fun _ hx => (List.mem_append.mp hx).elim (rs ·) (ss ·))
  simp only [List.length_append, List.length_map, rn,sn] at bound
  omega

theorem hole_iff {ps : Board} (disjoint : DisjointBoard ps) (binary : ∀ p ∈ ps, Binary p)
    (sat : ∀ p ∈ ps, BothSat p) :
    ¬ Unate.WidthThree (join ps) ↔ ∃ a, (∀ p ∈ ps, Safe p a) ∧ ¬ model (join ps) a := by
  classical
  rw [Unate.WidthThree, representable_iff]
  push Not
  exact ⟨fun ⟨a,hole,fail⟩ => ⟨a,safe_of_hole binary hole fail,fail⟩,
    fun ⟨a,ok,fail⟩ => ⟨a,cover_of_safe disjoint binary sat ok,fail⟩⟩

end CanonicalResidual.ProjectionWidth.Component

#print axioms CanonicalResidual.ProjectionWidth.Component.hole_iff
