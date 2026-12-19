import ResidualCommonBoundaryWidthCriterion

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitRouting

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)
open WidthCriterion (attach attach_eval attach_width)

set_option maxHeartbeats 1450000

abbrev Job := CNF Nat × Key

def tails (p : Job) : CNF Nat := (group p.1 p.2).map (remove p.2)

def rest (p : Job) : CNF Nat := others p.1 p.2

def surface (p : Job) : List Nat := GuardPrivate.shared (tails p) (rest p)

def admitted (p : Job) : Bool :=
  (p.2.1.1 != p.2.2.1) && !(group p.1 p.2).isEmpty &&
    (tails p).all (fun r => decide (r.length ≤ 2)) &&
    !((tails p).distinctVars.contains p.2.1.1) && !((tails p).distinctVars.contains p.2.2.1)

def result (p : Job) (u : CNF Nat) : CNF Nat := rest p ++ attach p.2 u

def fit (p : Job) (u : CNF Nat) : Option (CNF Nat) :=
  if decide (u.length ≤ (group p.1 p.2).length) then some (result p u) else none

def plan (p : Job) : Option (CNF Nat) :=
  if admitted p then (UnitProjection.run (tails p,surface p)).bind (fit p) else none

def scan (f : CNF Nat) : Option (CNF Nat) := (keys f).findSome? (fun key => plan (f,key))

def offer (f : CNF Nat) : Option (CNF Nat) := scan (snapshot f).2

theorem admitted_spec {p : Job} (ok : admitted p = true) :
    p.2.1.1 ≠ p.2.2.1 ∧ group p.1 p.2 ≠ [] ∧ (∀ r ∈ tails p, r.length ≤ 2) ∧
      p.2.1.1 ∉ (tails p).vars ∧ p.2.2.1 ∉ (tails p).vars := by
  simpa [admitted,Bool.and_eq_true,List.all_eq_true,CNF.mem_distinctVars,and_assoc] using ok

theorem mem_surface {p : Job} {v : Nat} :
    v ∈ surface p ↔ v ∈ (tails p).vars ∧ v ∈ (rest p).vars := by
  simp [surface,GuardPrivate.shared,CNF.mem_distinctVars]

private theorem glued_eval {f : CNF Nat} {key : Key} {r : Clause Nat} (inGroup : r ∈ group f key)
    (a : Nat → Bool) : Clause.eval a (pairRow key ++ remove key r) = r.eval a := by
  obtain ⟨_,ok⟩ := List.mem_filter.mp inGroup
  obtain ⟨_,first,second⟩ : 4 ≤ r.length ∧ key.1 ∈ r ∧ key.2 ∈ r := by
    simpa only [covers,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] using ok
  have same (l : Lit) : l ∈ pairRow key ++ remove key r ↔ l ∈ r := by
    simp only [pairRow,remove,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_filter,
      Bool.and_eq_true,bne_iff_ne]
    constructor
    · rintro ((rfl | rfl) | hr)
      · exact first
      · exact second
      · exact hr.1
    · intro hr
      by_cases left : l = key.1
      · exact Or.inl (.inl left)
      by_cases right : l = key.2
      · exact Or.inl (.inr right)
      exact Or.inr ⟨hr,left,right⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,same]

private theorem divided_eval (p : Job) (a : Nat → Bool) :
    p.1.eval a = true ↔ (rest p).eval a = true ∧
      ((pairRow p.2).eval a = true ∨ (tails p).eval a = true) := by
  have partition : (group p.1 p.2 ++ rest p).Perm p.1 := List.filter_append_perm _ _
  have split : p.1.eval a = true ↔ (group p.1 p.2).eval a = true ∧ (rest p).eval a = true := by
    have both : (group p.1 p.2 ++ rest p).eval a = true ↔
        (group p.1 p.2).eval a = true ∧ (rest p).eval a = true := by
      rw [CNF.eval_append,Bool.and_eq_true]
    have order : p.1.eval a = true ↔ (group p.1 p.2 ++ rest p).eval a = true := by
      simp only [CNF.eval_eq_true_iff,partition.mem_iff]
    exact order.trans both
  have same : (attach p.2 (tails p)).eval a = true ↔ (group p.1 p.2).eval a = true := by
    simp only [CNF.eval_eq_true_iff,attach,tails,List.forall_mem_map]
    apply forall_congr'
    intro r
    apply imp_congr_right
    intro hr
    rw [glued_eval hr]
  rw [split,and_comm,← same,attach_eval]

private def exterior (p : Job) : List Nat := (rest p).vars ++ (pairRow p.2).map Prod.fst

theorem result_extends_relative {p : Job} {u : CNF Nat} (ok : admitted p = true)
    (exact : ∀ a, (rest p).eval a = true → (pairRow p.2).eval a ≠ true →
      (u.eval a = true ↔ GuardedCoreProjection.Projects (tails p) (surface p) a)) (a : Nat → Bool) :
    (result p u).eval a = true ↔
      ∃ b : Nat → Bool, p.1.eval b = true ∧ ∀ v ∈ exterior p,b v = a v := by
  have ⟨_,_,_,noL,noR⟩ := admitted_spec ok
  have restSame {b : Nat → Bool} (kept : ∀ v ∈ exterior p,b v = a v) :
      (rest p).eval b = (rest p).eval a :=
    CNF.eval_congr (fun v h => kept v (List.mem_append_left _ h))
  have headSame {b : Nat → Bool} (kept : ∀ v ∈ exterior p,b v = a v) :
      (pairRow p.2).eval b = (pairRow p.2).eval a :=
    Clause.eval_congr (fun l hl => kept l.1 (List.mem_append_right _ (List.mem_map_of_mem hl)))
  rw [result,CNF.eval_append,Bool.and_eq_true,attach_eval]
  constructor
  · rintro ⟨outside,head | inside⟩
    · exact ⟨a,(divided_eval p a).mpr ⟨outside,.inl head⟩,fun _ _ => rfl⟩
    · by_cases paid : (pairRow p.2).eval a = true
      · exact ⟨a,(divided_eval p a).mpr ⟨outside,.inl paid⟩,fun _ _ => rfl⟩
      obtain ⟨model,inner,agree⟩ := (exact a outside paid).mp inside
      let b (v : Nat) := if v ∈ (tails p).vars then model v else a v
      have kept (v : Nat) (hv : v ∈ exterior p) : b v = a v := by
        by_cases used : v ∈ (tails p).vars
        · have visible : v ∈ (rest p).vars := by
            rcases List.mem_append.mp hv with old | guard
            · exact old
            · have eq : v = p.2.1.1 ∨ v = p.2.2.1 := by
                simpa [pairRow] using guard
              rcases eq with rfl | rfl
              · exact (noL used).elim
              · exact (noR used).elim
          exact (ite_eq_left used).trans (agree v (mem_surface.mpr ⟨used,visible⟩))
        · exact ite_eq_right used
      have localGood : (tails p).eval b = true := by
        have eq : (tails p).eval b = (tails p).eval model := CNF.eval_congr
          (fun v hv => show b v = model v from ite_eq_left hv)
        exact eq.trans inner
      exact ⟨b,(divided_eval p b).mpr ⟨(restSame kept).trans outside,.inr localGood⟩,kept⟩
  · rintro ⟨b,model,kept⟩
    obtain ⟨outside,head | inside⟩ := (divided_eval p b).mp model
    · exact ⟨(restSame kept).symm.trans outside,.inl ((headSame kept).symm.trans head)⟩
    · have frame := (restSame kept).symm.trans outside
      refine ⟨frame,?_⟩
      by_cases paid : (pairRow p.2).eval a = true
      · exact .inl paid
      exact .inr ((exact a frame paid).mpr ⟨b,inside,fun v hv =>
        kept v (List.mem_append_left _ (mem_surface.mp hv).2)⟩)

theorem result_extends {p : Job} {u : CNF Nat} (ok : admitted p = true)
    (exact : ∀ a, u.eval a = true ↔ GuardedCoreProjection.Projects (tails p) (surface p) a) (a : Nat → Bool) :
    (result p u).eval a = true ↔
      ∃ b : Nat → Bool, p.1.eval b = true ∧ ∀ v ∈ exterior p,b v = a v :=
  result_extends_relative ok (fun a _ _ => exact a) a

theorem inactive_head_minimum_auxiliary {p : Job} (ok : admitted p = true) :
    UnitProjection.test (GuardImplicationTable.build (tails p)) (surface p) = true ↔
      ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧
        ∀ a, g.eval a = true ↔ (pairRow p.2).eval a = true ∨ GuardedCoreProjection.Projects (tails p) (surface p) a := by
  obtain ⟨apart,_,thin,noL,noR⟩ := admitted_spec ok
  exact WidthCriterion.auxiliary_free_iff_scan thin apart
    ⟨fun h => noL (mem_surface.mp h).1,fun h => noR (mem_surface.mp h).1⟩

theorem plan_width {p : Job} {g : CNF Nat} (chosen : plan p = some g)
    (outside : ∀ r ∈ rest p,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  unfold plan at chosen
  split at chosen
  · rename_i enabled
    obtain ⟨u,hit,fitOk⟩ := Option.bind_eq_some_iff.mp chosen
    unfold fit at fitOk
    split at fitOk
    · obtain rfl := Option.some.inj fitOk
      have ⟨_,_,thin,_,_⟩ := admitted_spec enabled
      obtain ⟨unitWidth,meaning⟩ := UnitProjection.run_exact thin hit
      intro r hr
      exact (List.mem_append.mp hr).elim (outside r) (attach_width (fun s hu => (unitWidth s hu).1) r)
    · contradiction
  · contradiction

theorem plan_sat {p : Job} {g : CNF Nat} (chosen : plan p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  unfold plan at chosen
  split at chosen
  · rename_i enabled
    obtain ⟨u,hit,fitOk⟩ := Option.bind_eq_some_iff.mp chosen
    unfold fit at fitOk
    split at fitOk
    · obtain rfl := Option.some.inj fitOk
      have ⟨_,_,thin,_,_⟩ := admitted_spec enabled
      have holds := result_extends enabled (UnitProjection.run_exact thin hit).2
      constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,yes,_⟩ := (holds a).mp model
        exact ⟨b,yes⟩
      · rintro ⟨a,model⟩
        exact ⟨a,(holds a).mpr ⟨a,model,fun _ _ => rfl⟩⟩
    · contradiction
  · contradiction

theorem snapshot_sat (f : CNF Nat) : (snapshot f).2.Satisfiable ↔ f.Satisfiable := by
  have normalizeSat : (normalize (Saturation.close f)).Satisfiable ↔ (Saturation.close f).Satisfiable := by
    apply exists_congr
    intro a
    simp only [normalize,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_eq_true_iff,List.mem_dedup]
  exact normalizeSat.trans (Saturation.close_sat f)

theorem offer_sat {f g : CNF Nat} (chosen : offer f = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨_,k,_,_,picked,_⟩ := List.findSome?_eq_some_iff.mp chosen
  exact (plan_sat picked).trans (snapshot_sat f)

#print axioms result_extends
#print axioms result_extends_relative
#print axioms inactive_head_minimum_auxiliary
#print axioms plan_width
#print axioms plan_sat
#print axioms offer_sat

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitRouting
