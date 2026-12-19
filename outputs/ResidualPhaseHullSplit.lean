import ResidualPhaseHornHullPivot
import ResidualPhaseComponentWidthNative

/-! Discover independent pieces after fixing a possible missed phase.
One name may be tested independently in each piece. -/
namespace CanonicalResidual.ProjectionWidth.HullSplit

open Cslib.Logic.PL Cslib.Complexity

abbrev Piece := List Nat × CNF Nat

def pieces (f : CNF Nat) : List Piece :=
  (Component.zones f).map fun s => (s,TwoTerminal.localRows f s)

private theorem offer {f : CNF Nat} {s : List Nat} (hs : s ∈ Component.zones f) :
    ∃ u ∈ f.distinctVars, Component.zone f (Component.links f) u = s :=
  List.mem_map.mp (List.mem_dedup.mp hs)

private theorem mem_pieces {f : CNF Nat} {p : Piece} :
    p ∈ pieces f ↔ ∃ s ∈ Component.zones f, (s,TwoTerminal.localRows f s) = p :=
  List.mem_map

theorem piece_scope {f : CNF Nat} {s : List Nat} (hs : s ∈ Component.zones f)
    {r : Clause Nat} (hr : r ∈ TwoTerminal.localRows f s) : ∀ l ∈ r, l.1 ∈ s := by
  obtain ⟨rF,near,hn,inside⟩ := TwoTerminal.mem_local.mp hr
  obtain ⟨u,_,rfl⟩ := offer hs
  exact fun l hl => Component.zone_holds_row rF hn hl inside

private theorem overlap {f : CNF Nat} {s t : List Nat} (hs : s ∈ Component.zones f)
    (ht : t ∈ Component.zones f) {v : Nat} (hv : v ∈ s) (hw : v ∈ t) : s = t := by
  obtain ⟨u,_,rfl⟩ := offer hs
  obtain ⟨w,_,rfl⟩ := offer ht
  exact Component.zone_eq_on_overlap hv hw

theorem pieces_exact {f : CNF Nat} (nonempty : [] ∉ f) :
    f.Satisfiable ↔ ∀ p ∈ pieces f, p.2.Satisfiable := by
  classical
  constructor
  · rintro ⟨a,yes⟩ p hp
    obtain ⟨s,_,rfl⟩ := mem_pieces.mp hp
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp yes r (TwoTerminal.mem_local.mp hr).1⟩
  · intro all
    have model (s : List Nat) (hs : s ∈ Component.zones f) : (TwoTerminal.localRows f s).Satisfiable :=
      all _ (mem_pieces.mpr ⟨s,hs,rfl⟩)
    let witnesses (s : List Nat) : Nat → Bool :=
      if hs : s ∈ Component.zones f then (model s hs).choose else fun _ => false
    let a (v : Nat) : Bool :=
      ((Component.zones f).find? (fun s => s.contains v)).elim false fun s => witnesses s v
    have agrees (s : List Nat) (hs : s ∈ Component.zones f) (v : Nat) (hv : v ∈ s) :
        a v = witnesses s v := by
      cases h : (Component.zones f).find? (fun s => s.contains v) with
      | none => exact (List.find?_eq_none.mp h s hs (List.contains_iff_mem.mpr hv)).elim
      | some t =>
        have ht := List.mem_of_find?_eq_some h
        have picked : (fun s : List Nat => s.contains v) t = true :=
          List.find?_some (p := fun s : List Nat => s.contains v) (a := t) h
        have other := List.contains_iff_mem.mp picked
        have same := overlap hs ht hv other
        subst t
        simp only [a,h,Option.elim_some]
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun eq => nonempty (eq ▸ hr))
    have found := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    let s := Component.zone f (Component.links f) l.1
    have hs : s ∈ Component.zones f := Component.zone_in_zones found
    have seen : r ∈ TwoTerminal.localRows f s :=
      TwoTerminal.mem_local.mpr ⟨hr,l,hl,Component.zone_seed found⟩
    have yes : (TwoTerminal.localRows f s).eval (witnesses s) = true := by
      simpa only [witnesses,dite_eq_left hs] using (model s hs).choose_spec
    obtain ⟨m,hm,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r seen)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,(agrees s hs m.1 (piece_scope hs seen m hm)).trans value⟩

theorem distinct_zone_names (f : CNF Nat) : (Component.zones f).flatten.Perm f.distinctVars := by
  have each (s : List Nat) (hs : s ∈ Component.zones f) : s.Nodup := by
    obtain ⟨u,_,rfl⟩ := offer hs
    exact (f.nodup_distinctVars).filter _
  have disjoint (ls : List (List Nat)) (sub : ls ⊆ Component.zones f) (unique : ls.Nodup) :
      ls.Pairwise List.Disjoint := by
    induction ls with
    | nil => simp
    | cons s ls ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (fun _ ht => sub (List.mem_cons_of_mem _ ht)) rest⟩
      intro t ht v hv hw
      have eq := overlap (sub List.mem_cons_self) (sub (List.mem_cons_of_mem _ ht)) hv hw
      exact fresh (eq.symm ▸ ht)
  have nodup : (Component.zones f).flatten.Nodup :=
    List.nodup_flatten.mpr ⟨each,disjoint _ (fun _ h => h) (List.nodup_dedup _)⟩
  apply (List.perm_ext_iff_of_nodup nodup f.nodup_distinctVars).mpr
  intro v
  rw [List.mem_flatten]
  constructor
  · rintro ⟨s,hs,hv⟩
    obtain ⟨u,_,rfl⟩ := offer hs
    exact (Component.zone_mem.mp hv).1
  · intro found
    exact ⟨_,Component.zone_in_zones found,Component.zone_seed found⟩

def binary (f : CNF Nat) : Bool := f.all HornHull.isBinary

theorem binary_iff (f : CNF Nat) : binary f = true ↔ ∀ r ∈ f, r.length ≤ 2 := by
  simp [binary,HornHull.isBinary,List.all_eq_true]

def branch (f : CNF Nat) (l : Literal Nat) : Option Bool :=
  let child := HornHull.restrict f [l]
  if binary child then some (TwoSAT.solve child) else HornHull.query f [l]

private theorem single_consistent (l : Literal Nat) : Unate.consistent [l] = true := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [Unate.consistent,Unate.flip]

theorem branch_exact {f : CNF Nat} {l : Literal Nat} {b : Bool} (done : branch f l = some b) :
    b = true ↔ ∃ a : Nat → Bool, f.eval a = true ∧ Clause.eval a [l] = false := by
  change (if binary (HornHull.restrict f [l]) then some (TwoSAT.solve (HornHull.restrict f [l]))
    else HornHull.query f [l]) = some b at done
  split at done
  · rename_i hit
    rw [← Option.some.inj done,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,
      and_iff_right ((binary_iff _).mp hit)]
    exact HornHull.restrict_sat f (single_consistent l)
  · exact HornHull.query_sound (single_consistent l) done

def joinBits (a b : Option Bool) : Option Bool :=
  if a == some true || b == some true then some true
  else if a == some false && b == some false then some false else none

private theorem joinBits_exact {a b : Option Bool} {u v : Prop}
    (left : ∀ x, a = some x → (x = true ↔ u)) (right : ∀ x, b = some x → (x = true ↔ v))
    {c : Bool} (hit : joinBits a b = some c) : c = true ↔ u ∨ v := by
  cases a with
  | none =>
    cases b with
    | none => simp [joinBits] at hit
    | some b =>
      cases b
      · simp [joinBits] at hit
      · have hc : c = true := by simpa [joinBits] using hit.symm
        exact ⟨fun _ => Or.inr ((right true rfl).mp rfl),fun _ => hc⟩
  | some a =>
    cases b with
    | none =>
      cases a
      · simp [joinBits] at hit
      · have hc : c = true := by simpa [joinBits] using hit.symm
        exact ⟨fun _ => Or.inl ((left true rfl).mp rfl),fun _ => hc⟩
    | some b =>
      by_cases h : a = true
      · subst a
        have hc : c = true := by simpa [joinBits] using hit.symm
        exact ⟨fun _ => Or.inl ((left true rfl).mp rfl),fun _ => hc⟩
      · have eq : a = false := Bool.eq_false_of_not_eq_true h
        subst a
        cases b
        · have hc : c = false := by simpa [joinBits] using hit.symm
          exact ⟨fun on => by simp [hc] at on,
            fun h => False.elim (h.elim (fun x => Bool.false_ne_true ((left false rfl).mpr x))
                (fun x => Bool.false_ne_true ((right false rfl).mpr x)))⟩
        · have hc : c = true := by simpa [joinBits] using hit.symm
          exact ⟨fun _ => Or.inr ((right true rfl).mp rfl),fun _ => hc⟩

def trial (f : CNF Nat) (v : Nat) : Option Bool :=
  joinBits (branch f (v,false)) (branch f (v,true))

theorem trial_exact {f : CNF Nat} {v : Nat} {b : Bool} (hit : trial f v = some b) :
    b = true ↔ f.Satisfiable := by
  have both := joinBits_exact (fun _ q => branch_exact q) (fun _ q => branch_exact q) hit
  refine both.trans ⟨?_,?_⟩
  · rintro (⟨a,good,_⟩ | ⟨a,good,_⟩) <;> exact ⟨a,good⟩
  · rintro ⟨a,good⟩
    cases h : a v
    · exact Or.inr ⟨a,good,by simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h]⟩
    · exact Or.inl ⟨a,good,by simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h]⟩

def firstDecision (results : List (Option Bool)) : Option Bool :=
  if results.contains (some true) then some true
  else if results.contains (some false) then some false else none

private theorem decision_mem {rs : List (Option Bool)} {b : Bool}
    (hit : firstDecision rs = some b) : some b ∈ rs := by
  unfold firstDecision at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact List.contains_iff_mem.mp (by assumption)
  · split at hit
    · obtain rfl := Option.some.inj hit
      exact List.contains_iff_mem.mp (by assumption)
    · contradiction

def classify (p : Piece) : Option Bool :=
  (HornHull.query p.2 []).orElse fun _ => firstDecision (p.1.map (trial p.2))

theorem classify_exact {p : Piece} {b : Bool} (done : classify p = some b) :
    b = true ↔ p.2.Satisfiable := by
  cases prior : HornHull.query p.2 [] with
  | none =>
    have hit : firstDecision (p.1.map (trial p.2)) = some b := by simpa [classify,prior] using done
    obtain ⟨v,_,hv⟩ := List.mem_map.mp (decision_mem hit)
    exact trial_exact hv
  | some value =>
    have hit : HornHull.query p.2 [] = some b := by simpa [classify,prior] using done
    have spec := HornHull.query_sound (show Unate.consistent [] = true by decide) hit
    simpa [CNF.Satisfiable,Clause.eval_nil] using spec

theorem classify_total {p : Piece} {v : Nat} (hv : v ∈ p.1) (done : (trial p.2 v).isSome = true) :
    (classify p).isSome = true := by
  cases prior : HornHull.query p.2 [] with
  | some ans => simp [classify,prior]
  | none =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp done
    have used : some b ∈ p.1.map (trial p.2) := hb ▸ List.mem_map_of_mem hv
    change ((HornHull.query p.2 []).orElse _).isSome = true
    rw [prior,Option.orElse_none]
    unfold firstDecision
    split
    · rfl
    · have ready : (p.1.map (trial p.2)).contains (some false) = true := by
        cases b
        · exact List.contains_iff_mem.mpr used
        · exact (‹¬ (p.1.map (trial p.2)).contains (some true) = true›
            (List.contains_iff_mem.mpr used)).elim
      rw [ite_eq_left ready]
      rfl

def HitsWide (f : CNF Nat) (v : Nat) : Prop :=
  ∀ r ∈ f, 2 < r.length → ∃ l ∈ r, l.1 = v

theorem branch_binary_of_hit {f : CNF Nat} {v : Nat} (wide : ∀ r ∈ f, r.length ≤ 3)
    (hits : HitsWide f v) (b : Bool) :
    binary (HornHull.restrict f [(v,b)]) = true := by
  apply (binary_iff _).mpr
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  have src := (List.mem_filter.mp hc).1
  have keeps : (HornHull.erasePins [(v,b)] c).Sublist c := List.filter_sublist
  by_cases small : c.length ≤ 2
  · exact keeps.length_le.trans small
  · obtain ⟨⟨u,s⟩,used,name⟩ := hits c src (by omega)
    change u = v at name
    subst u
    have org : s = b := by
      cases s <;> cases b
      · rfl
      · have off := (List.mem_filter.mp hc).2
        have on : c.any (fun l => ([(v,true)] : Clause Nat).contains (Unate.flip l)) = true :=
          List.any_eq_true.mpr ⟨(v,false),used,by simp [Unate.flip]⟩
        change (!(c.any fun l => ([(v,true)] : Clause Nat).contains (Unate.flip l))) = true at off
        rw [on] at off
        contradiction
      · have off := (List.mem_filter.mp hc).2
        have on : c.any (fun l => ([(v,false)] : Clause Nat).contains (Unate.flip l)) = true :=
          List.any_eq_true.mpr ⟨(v,true),used,by simp [Unate.flip]⟩
        change (!(c.any fun l => ([(v,false)] : Clause Nat).contains (Unate.flip l))) = true at off
        rw [on] at off
        contradiction
      · rfl
    subst s
    have strict := keeps.length_le.lt_of_ne (fun same => by
      have still : (v,b) ∈ HornHull.erasePins [(v,b)] c := (keeps.eq_of_length same).symm ▸ used
      have test := (List.mem_filter.mp still).2
      simp at test)
    have lim := wide c src
    omega

theorem trial_total_of_hit {f : CNF Nat} {v : Nat} (wide : ∀ r ∈ f, r.length ≤ 3)
    (hits : HitsWide f v) : (trial f v).isSome = true := by
  have h0 := branch_binary_of_hit wide hits false
  have h1 := branch_binary_of_hit wide hits true
  simp only [trial,branch,h0,h1,ite_true]
  generalize TwoSAT.solve (HornHull.restrict f [(v,false)]) = a
  generalize TwoSAT.solve (HornHull.restrict f [(v,true)]) = b
  cases a <;> cases b <;> decide

def meet (rs : List (Option Bool)) : Option Bool :=
  if rs.contains (some false) then some false else if rs.all (· == some true) then some true else none

def solve (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else meet ((pieces f).map classify)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solve at hit
  split at hit
  · rename_i empty
    have eq := Option.some.inj hit
    subst b
    refine ⟨fun q => (Bool.false_ne_true q).elim,?_⟩
    rintro ⟨a,yes⟩
    exact (Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp yes [] (List.contains_iff_mem.mp empty))).elim
  · rename_i empty
    have available : [] ∉ f := fun h => empty (List.contains_iff_mem.mpr h)
    unfold meet at hit
    split at hit
    · rename_i here
      obtain rfl := Option.some.inj hit
      obtain ⟨p,hp,ans⟩ := List.mem_map.mp (List.contains_iff_mem.mp here)
      exact ⟨fun q => (Bool.false_ne_true q).elim,fun sat =>
        (Bool.false_ne_true ((classify_exact ans).mpr ((pieces_exact available).mp sat p hp))).elim⟩
    · split at hit
      · rename_i all
        obtain rfl := Option.some.inj hit
        refine ⟨fun _ => (pieces_exact available).mpr ?_,fun _ => rfl⟩
        intro p hp
        have ans := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hp))
        exact (classify_exact ans).mp rfl
      · contradiction

theorem solve_total {f : CNF Nat} (ready : ∀ p ∈ pieces f, (classify p).isSome = true) :
    (solve f).isSome = true := by
  unfold solve meet
  split
  · rfl
  · split
    · rfl
    · rename_i noneFalse
      have all : ((pieces f).map classify).all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro result hr
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
        obtain ⟨b,ans⟩ := Option.isSome_iff_exists.mp (ready p hp)
        cases b
        · exact (noneFalse (List.contains_iff_mem.mpr (ans ▸ hr))).elim
        · simp [ans]
      simp [all]

theorem solve_total_of_hits {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3)
    (ready : ∀ p ∈ pieces f, ∃ v ∈ p.1, HitsWide p.2 v) : (solve f).isSome = true := by
  apply solve_total
  intro p hp
  obtain ⟨v,hv,hits⟩ := ready p hp
  obtain ⟨_,_,rfl⟩ := mem_pieces.mp hp
  exact classify_total hv (trial_total_of_hit (fun r hr => wide r (TwoTerminal.mem_local.mp hr).1) hits)

theorem branch_count (f : CNF Nat) :
    2 * ((pieces f).map (fun p => p.1.length)).sum = 2 * f.distinctVars.length := by
  have same := (distinct_zone_names f).length_eq
  rw [List.length_flatten] at same
  simp only [pieces,List.map_map]
  change 2 * ((Component.zones f).map List.length).sum = 2 * f.distinctVars.length
  exact congrArg (2 * ·) same

end CanonicalResidual.ProjectionWidth.HullSplit
