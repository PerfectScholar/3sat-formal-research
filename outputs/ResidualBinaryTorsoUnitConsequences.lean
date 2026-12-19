import ResidualBinaryTorsoSeedOverlay

/-! Extension of a list of units over a binary CNF has obstructions of size
at most two. A further forced literal in a feasible context needs at most one unit. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open PropagationRepair (opposite)
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact clauseCheck_poly)
open GuardedCoreProjection (Projects Agree)

set_option maxHeartbeats 1600000

def Feasible (f : CNF Nat) (k : Clause Nat) : Prop :=
  ∃ a : Nat → Bool,f.eval a = true ∧ Holds k a

def Forces (f : CNF Nat) (k : Clause Nat) (l : Literal Nat) : Prop :=
  ∀ a : Nat → Bool,f.eval a = true → Holds k a → a l.1 = l.2

private theorem holds_mono {k j : Clause Nat} (sub : k ⊆ j) {a : Nat → Bool}
    (good : Holds j a) : Holds k a :=
  fun l used => good l (sub used)

private theorem in_units {k : Clause Nat} {v : Nat} :
    v ∈ (units k).vars ↔ ∃ b : Bool,(v,b) ∈ k := by
  constructor
  · intro used
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
    exact ⟨b,(List.mem_singleton.mp hb).symm ▸ hl⟩
  · rintro ⟨b,hb⟩
    exact CNF.mem_vars.mpr ⟨[(v,b)],List.mem_map_of_mem hb,b,List.mem_cons_self⟩

theorem local_extension_iff {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2) (k : Clause Nat) :
    Feasible f k ↔ ∀ c : Clause Nat,c.length ≤ 2 → c ⊆ k → Feasible f c := by
  constructor
  · rintro ⟨a,model,known⟩ c _ inside
    exact ⟨a,model,holds_mono inside known⟩
  · intro covered
    let a (v : Nat) := k.contains (v,true)
    have target : Holds k a := by
      rintro ⟨v,b⟩ member
      cases b
      · apply Bool.eq_false_iff.mpr
        intro oppositeValue
        have yes : (v,true) ∈ k := List.contains_iff_mem.mp oppositeValue
        have both : [(v,false),(v,true)] ⊆ k := by
          simp [List.cons_subset,member,yes]
        have short : ([(v,false),(v,true)] : Clause Nat).length ≤ 2 := le_rfl
        obtain ⟨w,_,fixed⟩ := covered _ short both
        have done : w v = false := fixed _ List.mem_cons_self
        have impossible : w v = true := fixed _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [done] at impossible
        contradiction
      · exact List.contains_iff_mem.mpr member
    have fit : (Overlay.summary (Overlay.cache f,units k)).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      have support := Overlay.summary_row used
      let wanted := r.map fun l => (l.1,a l.1)
      have wantedIn : wanted ⊆ k := by
        intro l appears
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp appears
        obtain ⟨b,hb⟩ := in_units.mp ((Overlay.boundary_mem ..).mp (support.2 x hx)).1
        have sign : a x.1 = b := target (x.1,b) hb
        simpa only [sign] using hb
      obtain ⟨w,model,values⟩ := covered wanted (by simpa [wanted] using support.1) wantedIn
      have clause : r.eval w = true :=
        (clauseCheck_exact narrow r support.1).mp (List.mem_filter.mp used).2 w model
      have same : r.eval w = r.eval a :=
        Clause.eval_congr (fun l hl => values (l.1,a l.1) (List.mem_map_of_mem hl))
      rwa [← same]
    obtain ⟨w,model,same⟩ := (Overlay.summary_exact narrow (units k) a).mp fit
    refine ⟨w,model,fun l hl => (same l.1 (in_units.mpr ?_)).trans (target l hl)⟩
    exact ⟨l.2,by simpa using hl⟩

private theorem negate_value (l : Literal Nat) (a : Nat → Bool) :
    a (opposite l).1 = (opposite l).2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,b⟩
  change a v = !b ↔ a v ≠ b
  cases b <;> cases a v <;> decide

private theorem witness_of_not_force {f : CNF Nat} {k : Clause Nat} {l : Literal Nat}
    (no : ¬ Forces f k l) : Feasible f (opposite l :: k) := by
  classical
  unfold Forces at no
  push Not at no
  obtain ⟨a,yes,prior,opp⟩ := no
  refine ⟨a,yes,?_⟩
  intro v used
  rcases List.mem_cons.mp used with rfl | tail
  · exact (negate_value l a).mpr opp
  · exact prior v tail

theorem single_unit_iff {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2) {k : Clause Nat}
    (feasible : Feasible f k) (l : Literal Nat) :
    Forces f k l ↔ Forces f [] l ∨ ∃ p ∈ k,Forces f [p] l := by
  classical
  constructor
  · intro forced
    by_contra no
    have none := not_or.mp no
    have unforced (p : Literal Nat) (used : p ∈ k) : Feasible f [opposite l,p] :=
      witness_of_not_force (fun here => none.2 ⟨p,used,here⟩)
    have locality : ∀ c : Clause Nat,c.length ≤ 2 → c ⊆ opposite l :: k → Feasible f c := by
      intro c short belongs
      have trim {p : Literal Nat} (used : p ∈ c) (notOpp : p ≠ opposite l) : p ∈ k :=
        (List.mem_cons.mp (belongs used)).resolve_left notOpp
      by_cases off : opposite l ∉ c
      · obtain ⟨a,model,values⟩ := feasible
        exact ⟨a,model,holds_mono (fun x hx => trim hx (fun eq => off (eq ▸ hx))) values⟩
      · have opp : opposite l ∈ c := Classical.not_not.mp off
        rcases c with _ | ⟨p,_ | ⟨q,tail⟩⟩
        · exact (List.not_mem_nil opp).elim
        · have equal : opposite l = p := List.mem_singleton.mp opp
          rw [← equal]
          exact witness_of_not_force none.1
        · have rest : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
          subst tail
          rcases List.mem_cons.mp opp with first | second
          · subst p
            by_cases same : q = opposite l
            · subst q
              obtain ⟨a,model,values⟩ := witness_of_not_force none.1
              exact ⟨a,model,holds_mono (by simp) values⟩
            · exact unforced q (trim (List.mem_cons_of_mem _ List.mem_cons_self) same)
          · have second : opposite l = q := List.mem_singleton.mp second
            subst q
            by_cases same : p = opposite l
            · subst p
              obtain ⟨a,model,values⟩ := witness_of_not_force none.1
              exact ⟨a,model,holds_mono (by simp) values⟩
            · obtain ⟨a,model,values⟩ := unforced p (trim List.mem_cons_self same)
              exact ⟨a,model,holds_mono (by simp [List.cons_subset]) values⟩
    obtain ⟨a,model,facts⟩ := (local_extension_iff narrow _).mpr locality
    have oppositeTruth := (negate_value l a).mp (facts _ List.mem_cons_self)
    exact oppositeTruth (forced a model (fun p hp => facts p (List.mem_cons_of_mem _ hp)))
  · rintro (unconditional | ⟨p,member,one⟩) a base facts
    · exact unconditional a base (fun _ h => (List.not_mem_nil h).elim)
    · exact one a base (holds_mono (by simpa using member) facts)

def queryRows (k : Clause Nat) (l : Literal Nat) : CNF Nat := [l] :: k.map (fun p => [opposite p,l])

theorem query_count (k : Clause Nat) (l : Literal Nat) : (queryRows k l).length = k.length + 1 := by
  simp [queryRows]

def query (p : GuardImplicationTable.Oracle × Clause Nat × Literal Nat) : Bool :=
  (queryRows p.2.1 p.2.2).any (clauseCheck p.1)

private theorem row_of_imp (a : Nat → Bool) (p l : Literal Nat) :
    Clause.eval a [opposite p,l] = true ↔ (a p.1 = p.2 → a l.1 = l.2) := by
  have H (r : Literal Nat) : r.eval a = true ↔ a r.1 = r.2 := by
    simp [Literal.eval]
  rw [Clause.eval_cons,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,H,H,negate_value]
  tauto

theorem query_exact {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2) {k : Clause Nat}
    (feasible : Feasible f k) (l : Literal Nat) :
    query (GuardImplicationTable.build f,k,l) = true ↔ Forces f k l := by
  have alone : clauseCheck (GuardImplicationTable.build f) [l] = true ↔ Forces f [] l := by
    rw [clauseCheck_exact narrow _ (by simp)]
    simp [Forces,Holds,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  have link (p : Literal Nat) :
      clauseCheck (GuardImplicationTable.build f) [opposite p,l] = true ↔ Forces f [p] l := by
    rw [clauseCheck_exact narrow _ (by simp)]
    simp only [row_of_imp,Forces,Holds,List.mem_singleton,forall_eq]
  rw [single_unit_iff narrow feasible]
  simp only [query,queryRows,List.any_cons,List.any_map,Function.comp_def,Bool.or_eq_true]
  rw [alone,List.any_eq_true]
  exact or_congr Iff.rfl (exists_congr fun p => and_congr_right fun _ => link p)

def rejectionRows (k : Clause Nat) : CNF Nat :=
  [] :: (k.map fun p => [opposite p]) ++ k.flatMap (fun p => k.map (fun q => [opposite p,opposite q]))

theorem rejection_count (k : Clause Nat) : (rejectionRows k).length = 1 + k.length + k.length ^ 2 := by
  simp [rejectionRows,List.length_flatMap,List.map_const',pow_two,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem rejection_spec (k r : Clause Nat) :
    r ∈ rejectionRows k ↔ ∃ c : Clause Nat,c.length ≤ 2 ∧ c ⊆ k ∧ r = c.map opposite := by
  constructor
  · intro seen
    rcases List.mem_cons.mp seen with empty | nonempty
    · exact ⟨[],by simp,by simp,empty⟩
    rcases List.mem_append.mp nonempty with one | two
    · obtain ⟨p,used,rfl⟩ := List.mem_map.mp one
      exact ⟨[p],by simp [used]⟩
    · obtain ⟨p,inK,other⟩ := List.mem_flatMap.mp two
      obtain ⟨q,qK,rfl⟩ := List.mem_map.mp other
      exact ⟨[p,q],by simp [inK,qK,List.cons_subset]⟩
  · rintro ⟨c,short,contained,rfl⟩
    rcases c with _ | ⟨p,_ | ⟨q,rest⟩⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (contained List.mem_cons_self)))
    · have ends : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst rest
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p,contained List.mem_cons_self,List.mem_map_of_mem (contained (List.mem_cons_of_mem _ List.mem_cons_self))⟩))

private theorem row_denies (c : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (c.map opposite) = true ↔ ¬ Holds c a := by
  classical
  constructor
  · intro yes known
    obtain ⟨l,used,meets⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    exact ((negate_value p a).mp meets) (known p hp)
  · intro missed
    unfold Holds at missed
    push Not at missed
    obtain ⟨p,hp,no⟩ := missed
    exact (Clause.eval_eq_true_iff ..).mpr ⟨opposite p,List.mem_map_of_mem hp,(negate_value p a).mpr no⟩

def rejects (p : GuardImplicationTable.Oracle × Clause Nat) : Bool :=
  (rejectionRows p.2).any (clauseCheck p.1)

theorem rejects_exact {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2) (k : Clause Nat) :
    rejects (GuardImplicationTable.build f,k) = true ↔ ¬ Feasible f k := by
  classical
  constructor
  · intro checked
    obtain ⟨r,seen,hit⟩ := List.any_eq_true.mp checked
    obtain ⟨c,short,inside,rfl⟩ := (rejection_spec k r).mp seen
    rintro ⟨a,model,known⟩
    have width : (c.map opposite).length ≤ 2 := by simpa using short
    exact (row_denies c a).mp ((clauseCheck_exact narrow _ width).mp hit a model) (holds_mono inside known)
  · intro missed
    have fail := mt (local_extension_iff narrow k).mpr missed
    push Not at fail
    obtain ⟨c,short,inside,dead⟩ := fail
    have width : (c.map opposite).length ≤ 2 := by simpa using short
    apply List.any_eq_true.mpr
    refine ⟨c.map opposite,(rejection_spec k _).mpr ⟨c,short,inside,rfl⟩,?_⟩
    apply (clauseCheck_exact narrow _ width).mpr
    exact fun a model => (row_denies c a).mpr (fun proves => dead ⟨a,model,proves⟩)

def entails (p : GuardImplicationTable.Oracle × Clause Nat × Literal Nat) : Bool :=
  rejects (p.1,p.2.1) || query p

theorem entails_exact {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 2) (k : Clause Nat) (l : Literal Nat) :
    entails (GuardImplicationTable.build f,k,l) = true ↔ Forces f k l := by
  by_cases live : Feasible f k
  · have clear : rejects (GuardImplicationTable.build f,k) = false :=
      Bool.eq_false_iff.mpr fun bad => (rejects_exact narrow k).mp bad live
    rw [entails,clear,Bool.false_or,query_exact narrow live]
  · have refused := (rejects_exact narrow k).mpr live
    rw [entails,refused,Bool.true_or]
    exact ⟨fun _ a model known => (live ⟨a,model,known⟩).elim,fun _ => rfl⟩

def entailBatch (p : (GuardImplicationTable.Oracle × Clause Nat) × Clause Nat) : List Bool :=
  if rejects p.1 then p.2.map (fun _ => true)
  else p.2.map (fun l => query (p.1.1,p.1.2,l))

theorem entail_batch_eq (o : GuardImplicationTable.Oracle) (k targets : Clause Nat) :
    entailBatch ((o,k),targets) = targets.map (fun l => entails (o,k,l)) := by
  cases dead : rejects (o,k) <;> simp [entailBatch,entails,dead]

theorem batch_query_count (k targets : Clause Nat) :
    (rejectionRows k).length + (targets.flatMap (queryRows k)).length =
      1 + k.length + k.length ^ 2 + targets.length * (k.length+1) := by
  simp [rejection_count,List.length_flatMap,query_count,List.map_const']

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := GuardImplicationTable.encOracle
private abbrev I := encPair R L

private theorem opposite_poly : ComputableInPolyTime (opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem query_rows_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => queryRows p.1 p.2) I C := by
  let p := fst I L
  let l := snd I L
  have first := cons' (snd R L) (const [])
  have pair := cons' (opposite_poly.comp l) (cons' p.snd' (const []))
  exact cons' first (mapWithInput (f := fun (p : Clause Nat × Literal Nat) x => [opposite x,p.2]) (fst R L) pair)

private theorem rejection_rows_poly : ComputableInPolyTime rejectionRows R C := by
  have singleton : ComputableInPolyTime (fun p : Literal Nat => [opposite p]) L R :=
    cons' opposite_poly (const [])
  let scope := fst I L
  have pair := cons' (opposite_poly.comp scope.snd') (cons' (opposite_poly.comp (snd I L)) (const []))
  have withFirst := mapWithInput (f := fun (p : Clause Nat × Literal Nat) x => [opposite p.2,opposite x])
    (fst R L) pair
  have all := flatMapWithInput (f := fun (k : Clause Nat) p => k.map (fun q => [opposite p,opposite q]))
    id' withFirst
  exact cons' (const []) (listAppend' (map singleton) all)

private theorem any_poly {α : Type} (A : α ↪ List Bool) {rows : α → CNF Nat}
    (generate : ComputableInPolyTime rows A C) :
    ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × α => (rows p.2).any (clauseCheck p.1))
      (encPair Q A) B :=
  anyWithInput (generate.comp (snd Q A))
    (clauseCheck_poly.comp ((fst (encPair Q A) R).fst'.prod (snd (encPair Q A) R)))

theorem query_poly : ComputableInPolyTime query (encPair Q I) B :=
  any_poly I query_rows_poly

theorem rejects_poly : ComputableInPolyTime rejects (encPair Q R) B :=
  any_poly R rejection_rows_poly

theorem entails_poly : ComputableInPolyTime entails (encPair Q I) B :=
  bool_or' (rejects_poly.comp ((fst Q I).prod (snd Q I).fst')) query_poly

theorem entail_batch_poly :
    ComputableInPolyTime entailBatch (encPair (encPair Q R) R) (encList B) := by
  let Z := encPair Q R
  let E := encPair Z R
  let data := fst Z R
  let targets := snd Z R
  let context := fst E L
  let l := snd E L
  have yes := (map (const (encIn := L) (encOut := B) true)).comp targets
  have lookup := query_poly.comp (context.fst'.fst'.prod (context.fst'.snd'.prod l))
  have live := mapWithInput
    (f := fun (p : (GuardImplicationTable.Oracle × Clause Nat) × Clause Nat) l => query (p.1.1,p.1.2,l))
    targets lookup
  exact (rejects_poly.comp data).ite yes live

end Native

private def chain : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)]]
private def exclusive : CNF Nat := [[(0,false),(1,false)]]

theorem single_trigger_and_pair_conflict :
    let goal : Literal Nat := (2,true)
    let a := GuardImplicationTable.build chain
    let b := GuardImplicationTable.build exclusive
    rejects (a,[(0,true),(4,true)]) = false ∧ query (a,[(0,true),(4,true)],goal) = true ∧
    query (a,[(4,true)],goal) = false ∧
    rejects (b,[(0,true)]) = false ∧ rejects (b,[(1,true)]) = false ∧
    rejects (b,[(0,true),(1,true)]) = true ∧ query (b,[(0,true),(1,true)],goal) = false ∧
    entails (b,[(0,true),(1,true)],goal) = true := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences
