import ResidualPhaseChoiceHellyProductGlobalSignedPadding

/-! Trace the signed clauses back to source rows while keeping the variable
renaming consistent across the entire formula. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Barrier
open Barrier.Entry (key key_injective)
open Barrier.DistinctEntry
open Exterior (physical_class variable_of_id)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize_valid)
open SignedPropagationSubstitution (tautology tautology_true)

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

attribute [local irreducible] localQuery initialQuery MaximalSupports.retained

def classes (f : CNF Nat) : List Choice := keys (tagged (reduceDistinct f))

private theorem read_old {f : CNF Nat} {k : Choice} (live : k ∈ classes f) (b : Bool) :
    ∃ a ∈ (localQuery (input f)).2.2, ∃ i < 3,
      classOf (reduceDistinct f) (aliasOffer a i) = k ∧
      blockers (reduceDistinct f) (aliasOffer a i) = read (profiles (reduceDistinct f) k) b := by
  obtain ⟨p,hp,label,pattern⟩ := read_live live b
  obtain ⟨a,ha,i,hi,rfl⟩ := ((query_expansion (input f)).pool p).mp hp
  exact ⟨a,ha,i,hi,label,pattern⟩

noncomputable def origin (f : CNF Nat) (k : Choice) (b : Bool) : Choice :=
  if h : k ∈ classes f then Classical.choose (read_old h b) else (0,(0,false))

theorem origin_spec {f : CNF Nat} {k : Choice} (live : k ∈ classes f) (b : Bool) :
    origin f k b ∈ (localQuery (input f)).2.2 ∧ ∃ i < 3,
      classOf (reduceDistinct f) (aliasOffer (origin f k b) i) = k ∧
      blockers (reduceDistinct f) (aliasOffer (origin f k b) i) = read (profiles (reduceDistinct f) k) b := by
  simpa only [origin,dite_eq_left live] using Classical.choose_spec (read_old live b)

private theorem lifted_live {f : CNF Nat} {a : Choice} (used : a ∈ (localQuery (input f)).2.2)
    {i : Nat} (small : i < 3) : aliasOffer a i ∈ (reduceDistinct f).2.2 :=
  ((query_expansion (input f)).pool _).mpr ⟨a,used,i,small,rfl⟩

theorem label_iff_old_name {f : CNF Nat} {a b : Choice}
    (ha : a ∈ (localQuery (input f)).2.2) (hb : b ∈ (localQuery (input f)).2.2)
    {i j : Nat} (hi : i < 3) (hj : j < 3) :
    classOf (reduceDistinct f) (aliasOffer a i) = classOf (reduceDistinct f) (aliasOffer b j) ↔
      a.2.1 = b.2.1 := by
  have byRow := physical_class (f := input f) (lifted_live ha hi) (lifted_live hb hj)
  exact byRow.trans ⟨variable_of_id ha hb, same_id_of_variable ha hb⟩

theorem origin_name_iff {f : CNF Nat} {k l : Choice}
    (hk : k ∈ classes f) (hl : l ∈ classes f) (b c : Bool) :
    (origin f k b).2.1 = (origin f l c).2.1 ↔ k = l := by
  obtain ⟨ha,i,hi,label,_⟩ := origin_spec hk b
  obtain ⟨hb,j,hj,other,_⟩ := origin_spec hl c
  rw [← label_iff_old_name ha hb hi hj,label,other]

def IsSource (f : CNF Nat) (w : Lit) (r : Clause Nat) : Prop :=
  ∀ a ∈ (localQuery (input f)).2.2, ∀ i < 3,
    w ∈ blockers (reduceDistinct f) (aliasOffer a i) ↔ a.2 ∈ r

theorem row_source {f : CNF Nat} {w : Lit} (seen : w ∈ witnesses (reduceDistinct f)) :
    ∃ r ∈ input f, IsSource f w r := by
  obtain ⟨j,hj,trace⟩ := witness_source f seen
  exact ⟨(input f)[j],List.getElem_mem hj,trace⟩

theorem row_source_spec {f : CNF Nat} {w : Lit} {r : Clause Nat}
    (trace : IsSource f w r) {k : Choice} (hk : k ∈ classes f) (b : Bool) :
    (key k,b) ∈ clause (reduceDistinct f) w ↔ (origin f k b).2 ∈ r := by
  obtain ⟨orig,i,hi,_,profile⟩ := origin_spec hk b
  have enters : (key k,b) ∈ clause (reduceDistinct f) w ↔ w ∈ read (profiles (reduceDistinct f) k) b := by
    constructor
    · intro literal
      obtain ⟨key',_,same,inside⟩ := mem_clause.mp literal
      have eq : key' = k := key_injective same
      exact eq ▸ inside
    · intro inside
      exact mem_clause.mpr ⟨k,hk,rfl,inside⟩
  rw [enters,← profile]
  exact trace _ orig i hi

theorem row_sources {f : CNF Nat} {w : Lit} (seen : w ∈ witnesses (reduceDistinct f)) :
    ∃ r ∈ input f, ∀ k ∈ classes f, ∀ b : Bool,
      (key k,b) ∈ clause (reduceDistinct f) w ↔ (origin f k b).2 ∈ r := by
  obtain ⟨r,used,trace⟩ := row_source seen
  exact ⟨r,used,fun _ hk b => row_source_spec trace hk b⟩

noncomputable def keyClass (f : CNF Nat) (v : Nat) : Choice :=
  if yes : ∃ k ∈ classes f,key k = v then Classical.choose yes else (0,(0,false))

theorem key_class_exact {f : CNF Nat} {k : Choice} (live : k ∈ classes f) :
    keyClass f (key k) = k := by
  have yes : ∃ j ∈ classes f,key j = key k := ⟨k,live,rfl⟩
  simp only [keyClass,dite_eq_left yes]
  exact key_injective (Classical.choose_spec yes).2

noncomputable def decode (f : CNF Nat) (l : Lit) : Lit :=
  (origin f (keyClass f l.1) l.2).2

theorem decode_key {f : CNF Nat} {k : Choice} (live : k ∈ classes f) (b : Bool) :
    decode f (key k,b) = (origin f k b).2 := by
  simp only [decode,key_class_exact live]

theorem row_decodes {f : CNF Nat} {w : Lit} (seen : w ∈ witnesses (reduceDistinct f)) :
    ∃ r ∈ input f, (clause (reduceDistinct f) w).map (decode f) ⊆ r := by
  obtain ⟨r,hr,trace⟩ := row_sources seen
  refine ⟨r,hr,?_⟩
  intro l hl
  obtain ⟨⟨v,b⟩,used,rfl⟩ := List.mem_map.mp hl
  obtain ⟨k,hk,same,_⟩ := mem_clause.mp used
  change key k = v at same
  subst v
  rw [decode_key hk]
  exact (trace k hk b).mp used

private theorem no_opposite {r : Clause Nat} (plain : tautology r = false)
    {l m : Lit} (hl : l ∈ r) (hm : m ∈ r) (same : l.1 = m.1) : l = m := by
  by_cases sign : l.2 = m.2
  · exact Prod.ext same sign
  · have flip : PropagationRepair.opposite l = m := by
      apply Prod.ext (show (PropagationRepair.opposite l).1 = m.1 from same)
      change (!l.2) = m.2
      cases hb : l.2 <;> cases hc : m.2 <;> simp_all
    have yes : tautology r = true := List.any_eq_true.mpr ⟨l,hl,
      List.contains_iff_mem.mpr (flip.symm ▸ hm)⟩
    exact (Bool.false_ne_true (plain.symm.trans yes)).elim

theorem row_decode_injective {f : CNF Nat} {w : Lit} {l m : Lit}
    (plain : tautology (clause (reduceDistinct f) w) = false)
    (hl : l ∈ clause (reduceDistinct f) w) (hm : m ∈ clause (reduceDistinct f) w)
    (decoded : (decode f l).1 = (decode f m).1) : l = m := by
  obtain ⟨k,hk,kl,_⟩ := mem_clause.mp hl
  obtain ⟨j,hj,jm,_⟩ := mem_clause.mp hm
  have lEq : (key k,l.2) = l := Prod.ext kl rfl
  have mEq : (key j,m.2) = m := Prod.ext jm rfl
  rw [← lEq,← mEq,decode_key hk,decode_key hj] at decoded
  have eq := (origin_name_iff hk hj l.2 m.2).mp decoded
  exact no_opposite plain hl hm (kl.symm.trans ((congrArg key eq).trans jm))

noncomputable def restore (f : CNF Nat) (u : Nat → Bool) (v : Nat) : Bool :=
  if yes : ∃ k ∈ classes f, (origin f k false).2.1 = v then
    (origin f (Classical.choose yes) (u (key (Classical.choose yes)))).2.2
  else false

theorem restore_key {f : CNF Nat} {k : Choice} (live : k ∈ classes f) (u : Nat → Bool) (b : Bool) :
    restore f u (origin f k b).2.1 = (origin f k (u (key k))).2.2 := by
  have common := (origin_name_iff live live false b).mpr rfl
  have existsHere : ∃ j ∈ classes f,(origin f j false).2.1 = (origin f k b).2.1 := ⟨k,live,common⟩
  have witness := Classical.choose_spec existsHere
  have eq := (origin_name_iff witness.1 live false b).mp witness.2
  simp only [restore,dite_eq_left existsHere,eq]

private theorem key_rep_of_old {f : CNF Nat} {a : Choice} (live : a ∈ (localQuery (input f)).2.2) :
    ∃ k ∈ classes f, ∀ b,(origin f k b).2.1 = a.2.1 := by
  let k := classOf (reduceDistinct f) (aliasOffer a 0)
  have alive := lifted_live live (by decide : 0 < 3)
  have tag := tagged_spec.mpr ⟨alive,rfl⟩
  have kLive : k ∈ classes f := List.mem_dedup.mpr (List.mem_map_of_mem tag)
  refine ⟨k,kLive,fun b => ?_⟩
  obtain ⟨born,i,hi,right,_⟩ := origin_spec kLive b
  exact (label_iff_old_name born live hi (by decide : 0 < 3)).mp right

theorem row_eval_at {f : CNF Nat} {w : Lit} {r : Clause Nat}
    (hr : r ∈ input f) (trace : IsSource f w r)
    (u : Nat → Bool) : (clause (reduceDistinct f) w).eval u = r.eval (restore f u) := by
  have same (k : Choice) (hk : k ∈ classes f) (b : Bool) :=
    row_source_spec trace hk b
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro model
    obtain ⟨⟨v,b⟩,hit,on⟩ := (Clause.eval_eq_true_iff ..).mp model
    obtain ⟨k,hk,label,_⟩ := mem_clause.mp hit
    change key k = v at label
    subst v
    have active : u (key k) = b := on
    refine (Clause.eval_eq_true_iff ..).mpr ⟨(origin f k b).2,(same k hk b).mp hit,?_⟩
    rw [restore_key hk,active]
  · intro model
    obtain ⟨l,hit,on⟩ := (Clause.eval_eq_true_iff ..).mp model
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hr
    have resides := offer_of_literal hj (eq.symm ▸ hit)
    obtain ⟨a,ha,original⟩ := resides
    obtain ⟨k,hk,atVar⟩ := key_rep_of_old ha
    let b := u (key k)
    have agreeVar : (origin f k b).2.1 = l.1 := (atVar b).trans (congrArg Prod.fst original)
    have agreeSign : (origin f k b).2.2 = l.2 := by
      change restore f u l.1 = l.2 at on
      rw [← agreeVar,restore_key hk] at on
      exact on
    have lit : (origin f k b).2 = l := Prod.ext agreeVar agreeSign
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(key k,b),(same k hk b).mpr (lit.symm ▸ hit),rfl⟩

theorem row_eval {f : CNF Nat} {w : Lit} (seen : w ∈ witnesses (reduceDistinct f)) :
    ∃ r ∈ input f, ∀ u : Nat → Bool,
      (clause (reduceDistinct f) w).eval u = r.eval (restore f u) := by
  obtain ⟨r,hr,trace⟩ := row_source seen
  exact ⟨r,hr,row_eval_at hr trace⟩

theorem retained_subclause {f : CNF Nat} {r : Clause Nat} (used : r ∈ input f) :
    ∃ w ∈ witnesses (reduceDistinct f), ∃ s ∈ input f, s ⊆ r ∧ IsSource f w s := by
  let g := input f
  let src := localQuery g
  let dst := initialQuery g
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp used
  have belongs : (j,true) ∈ src.1.2.1 := by
    rw [query_values]
    exact List.mem_map_of_mem (List.mem_range.mpr hj)
  have exp : Expansion src dst := query_expansion g
  have lifted : aliasValue (j,true) 0 ∈ dst.1.2.1 := (exp.menu _).mpr ⟨_,belongs,0,by decide,rfl⟩
  obtain ⟨w,hw,sub⟩ := MaximalSupports.some_retained_extends lifted
  have live : w ∈ witnesses (reduceDistinct f) := List.mem_dedup.mpr hw
  obtain ⟨k,hk,trace⟩ := witness_source f live
  refine ⟨w,live,g[k],List.getElem_mem hk,?_,trace⟩
  intro l hl
  obtain ⟨a,ha,same⟩ := offer_of_literal hk hl
  have missing := (trace a ha 0 (by decide)).mpr (same.symm ▸ hl)
  have miss := (mem_blockers.mp missing).2
  by_contra no
  have sourceYes : Anchored.supports src.1 (j,true) a = true :=
    (clause_support_iff ha hj).mpr (same.symm ▸ no)
  have aliasYes := (exp.permits _ belongs a ha 0 (by decide) 0 (by decide)).trans sourceYes
  have aliasHere := (exp.pool _).mpr ⟨a,ha,0,by decide,rfl⟩
  have retainedYes := (MaximalSupports.mem_signature.mp
    (sub (MaximalSupports.mem_signature.mpr ⟨aliasHere,aliasYes⟩))).2
  exact Bool.false_ne_true (miss.symm.trans retainedYes)

theorem signed_eval_source (f : CNF Nat) (u : Nat → Bool) :
    (signed (reduceDistinct f)).eval u = (input f).eval (restore f u) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨w,hw,s,hs,incl,trace⟩ := retained_subclause hr
    have yes := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hw)
    have smaller : s.eval (restore f u) = true := (row_eval_at hs trace u).symm.trans yes
    obtain ⟨l,hl,h⟩ := (Clause.eval_eq_true_iff ..).mp smaller
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,incl hl,h⟩
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨s,hs,eval⟩ := row_eval hw
    exact (eval u).trans ((CNF.eval_eq_true_iff ..).mp model s hs)

private theorem input_width (f : CNF Nat) {r : Clause Nat} (hr : r ∈ input f) : r.length ≤ 3 := by
  rcases List.mem_append.mp hr with front | back
  · simp only [padding,List.mem_cons,List.not_mem_nil,or_false] at front
    rcases front with rfl | rfl | rfl | rfl <;> exact Nat.le_succ 2
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp back
    simpa only [Clause.relabel,List.length_map] using (legalize_valid f s hs).2

theorem clean_row_width {f : CNF Nat} {w : Lit} (seen : w ∈ witnesses (reduceDistinct f))
    (plain : tautology (clause (reduceDistinct f) w) = false) :
    (clause (reduceDistinct f) w).dedup.length ≤ 3 := by
  let r := clause (reduceDistinct f) w
  obtain ⟨orig,used,sub⟩ := row_decodes seen
  have one : (r.dedup.map (decode f)).Nodup := (List.nodup_dedup _).map_on fun l hl m hm eq =>
    row_decode_injective plain (List.mem_dedup.mp hl) (List.mem_dedup.mp hm) (congrArg Prod.fst eq)
  have incl : r.dedup.map (decode f) ⊆ orig := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact sub (List.mem_map_of_mem (List.mem_dedup.mp hx))
  have size := one.length_le_of_subset incl
  exact (by simpa only [List.length_map] using size : r.dedup.length ≤ orig.length).trans (input_width f used)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace

