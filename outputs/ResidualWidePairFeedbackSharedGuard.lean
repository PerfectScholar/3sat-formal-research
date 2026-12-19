import ResidualWidePairFeedbackGuardedRelay

/-! All edges guarded by the denied anchor become visible in the same query.
The path can use previously learned binary edges as well as guarded rows. -/
namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.SharedGuard

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width check_model)
open TwoClauseConsequences (candidates_exact denial)
open CachedDenials (key keys viable)
open TwoWideBinaryClosure.Cached (Lit)

def endpoint (y u : Nat) : Clause Nat := [(y,true),(u,true)]

def Free (v : Nat) (c : Clause Nat) : Prop := ∀ l ∈ c, l.1 ≠ v

def Oriented (c : Clause Nat) (l r : Lit) : Prop := c = edge l r ∨ c = (edge l r).reverse

def BinaryLink (f : CNF Nat) (l r : Lit) : Prop := ∃ c ∈ f, Oriented c l r

def Visible (f : CNF Nat) (y u : Nat) (l r : Lit) : Prop :=
  ∃ c, Oriented c l r ∧ Free y c ∧ Free u c ∧ (c ∈ f ∨ (y,true) :: c ∈ f)

private theorem filter_free {v : Nat} {c : Clause Nat} (free : Free v c) (polarity : Bool) :
    c.filter (fun l => decide (l ≠ (v,polarity))) = c :=
  List.filter_eq_self.mpr fun l used => decide_eq_true fun same => free l used (congrArg Prod.fst same)

private theorem restrict_free {f : CNF Nat} {v : Nat} {c : Clause Nat}
    (free : Free v c) (source : c ∈ f) : c ∈ f.restrict v false :=
  CNF.mem_restrict.mpr ⟨c,source,fun used => (free _ used) rfl,filter_free free true⟩

private theorem restrict_guard {f : CNF Nat} {v : Nat} {c : Clause Nat}
    (free : Free v c) (source : (v,true) :: c ∈ f) : c ∈ f.restrict v false := by
  refine CNF.mem_restrict.mpr ⟨_,source,?_,?_⟩
  · intro used
    rcases List.mem_cons.mp used with same | tail
    · exact Bool.false_ne_true (congrArg Prod.snd same)
    · exact (free _ tail) rfl
  · change ((v,true) :: c).filter (fun l => decide (l ≠ (v,true))) = c
    simpa [List.filter_cons] using filter_free free true

private theorem short_in_base {f : CNF Nat} {c : Clause Nat} (row : c ∈ f) (short : c.length ≤ 2) :
    c ∈ base f := List.mem_filter.mpr ⟨row,decide_eq_true short⟩

theorem visible_in_denial {f : CNF Nat} {y u : Nat} {l r : Lit}
    (visible : Visible f y u l r) : BinaryLink (base (f.restrictList (denial (endpoint y u)))) l r := by
  obtain ⟨c,order,freeY,freeU,origin⟩ := visible
  have width : c.length ≤ 2 := by rcases order with rfl | rfl <;> simp [edge]
  refine ⟨c,short_in_base ?_ width,order⟩
  rcases origin with raw | guarded
  · exact restrict_free freeU (restrict_free freeY raw)
  · exact restrict_free freeU (restrict_guard freeY guarded)

private theorem unit_model {f : CNF Nat} {a : Nat → Bool} {l : Lit}
    (model : f.eval a = true) (unit : [l] ∈ f) : a l.1 = l.2 := by
  obtain ⟨m,used,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ unit)
  obtain rfl := List.mem_singleton.mp used
  exact holds

theorem conditioned_path_refutes {f : CNF Nat} {q : Clause Nat} {l r : Lit}
    (path : Relation.ReflTransGen (BinaryLink (base (f.restrictList (denial q)))) l r)
    (source : [l] ∈ f.restrictList (denial q)) (sink : [r.negate] ∈ f.restrictList (denial q)) :
    refutes (residual f q) = true := by
  apply GuardedRelay.unit_step_keeps_binary_refutation
  rintro ⟨a,model⟩
  let g := base (f.restrictList (denial q))
  let framed := g ++ g.map List.reverse
  have framedModel : framed.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rcases List.mem_append.mp used with direct | reversed
    · exact (CNF.eval_eq_true_iff ..).mp model c direct
    · obtain ⟨old,origin,rfl⟩ := List.mem_map.mp reversed
      obtain ⟨m,hm,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model old origin)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨m,List.mem_reverse.mpr hm,yes⟩
  have ordered : Relation.ReflTransGen (Links framed) l r := by
    refine Relation.ReflTransGen.mono ?_ l r path
    intro x z joined
    obtain ⟨c,used,order | order⟩ := joined
    · exact List.mem_append_left _ (order ▸ used)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨c,used,by simp [order]⟩)
  have yes := path_model ordered framedModel (unit_model model (short_in_base source (by simp)))
  have no := unit_model model (short_in_base sink (by simp))
  obtain ⟨v,s⟩ := r
  cases s <;> simp_all [Std.Sat.Literal.negate]

theorem path_refutes {f : CNF Nat} {y u : Nat} {l r : Lit}
    (apart : y ≠ u) (ly : l.1 ≠ y) (lu : l.1 ≠ u) (ry : r.1 ≠ y) (ru : r.1 ≠ u)
    (source : [(y,true),l] ∈ f) (sink : [(y,true),(u,true),r.negate] ∈ f)
    (path : Relation.ReflTransGen (Visible f y u) l r) :
    refutes (residual f (endpoint y u)) = true := by
  have freeY : Free y [l] := fun m used => List.mem_singleton.mp used ▸ ly
  have freeU : Free u [l] := fun m used => List.mem_singleton.mp used ▸ lu
  have tailY : Free y [(u,true),r.negate] := by
    intro m used
    rcases List.mem_pair.mp used with rfl | rfl
    · exact apart.symm
    · exact ry
  have tailU : Free u [r.negate] := fun m used => List.mem_singleton.mp used ▸ ru
  apply conditioned_path_refutes (Relation.ReflTransGen.mono (fun _ _ => visible_in_denial) _ _ path)
  · exact restrict_free freeU (restrict_guard freeY source)
  · exact restrict_guard tailU (restrict_guard tailY sink)

/-- Once the path is available, the next actual round records the endpoint
whenever the binary precheck still sends it to the residual solver. -/
theorem next_round {p : Problem} {i y u : Nat} {l r : Lit}
    (offered : endpoint y u ∈ p.2)
    (live : viable (GuardImplicationTable.build (base (augmented p (atRound p i)))) (endpoint y u) = true)
    (apart : y ≠ u) (ly : l.1 ≠ y) (lu : l.1 ≠ u) (ry : r.1 ≠ y) (ru : r.1 ≠ u)
    (source : [(y,true),l] ∈ augmented p (atRound p i))
    (sink : [(y,true),(u,true),r.negate] ∈ augmented p (atRound p i))
    (path : Relation.ReflTransGen (Visible (augmented p (atRound p i)) y u) l r) :
    endpoint y u ∈ atRound p (i+1) := by
  rw [atRound_succ]
  exact step_exact.mpr ⟨offered,.inr ⟨live,path_refutes apart ly lu ry ru source sink path⟩⟩

private theorem short_ordered {f : CNF Nat} {c : Clause Nat} (offered : c ∈ keys f) :
    c.length ≤ 2 ∧ ∀ l r : Lit, c = [l,r] → l.1 < r.1 := by
  obtain ⟨raw,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp offered)
  have size := (candidates_exact.mp used).1
  rcases raw with _ | ⟨l,_ | ⟨r,_ | ⟨s,tail⟩⟩⟩
  · simp [key]
  · simp [key]
  · by_cases same : l.1 = r.1
    · simp [key,same]
    · by_cases order : l.1 < r.1
      · simp [key,same,order]
      · have reverse : r.1 < l.1 := by omega
        simpa [key,same,order] using reverse
  · simp at size

/-- Two models differing from a common assignment in distinct single pins
certify binary feasibility against every learned key except the target itself. -/
theorem binary_live_of_flips {f : CNF Nat} {i y u : Nat} {a : Nat → Bool}
    (order : y < u) (ay : a y = false) (au : a u = false)
    (raw : (base f).eval a = true) (flipY : f.eval (Function.update a y true) = true)
    (flipU : f.eval (Function.update a u true) = true)
    (absent : endpoint y u ∉ atRound (prepare f) i) :
    viable (GuardImplicationTable.build (base (augmented (prepare f) (atRound (prepare f) i))))
      (endpoint y u) = true := by
  let p := prepare f
  let g := augmented p (atRound p i)
  apply (check_model (base_width g) (denial (endpoint y u))).mpr
  refine ⟨a, (CNF.eval_eq_true_iff ..).mpr ?_, ?_⟩
  · intro c used
    obtain ⟨origin,short⟩ := List.mem_filter.mp used
    rcases List.mem_append.mp origin with old | learned
    · exact (CNF.eval_eq_true_iff ..).mp raw c (List.mem_filter.mpr ⟨old,short⟩)
    · have ⟨width,sorted⟩ := short_ordered ((atRound_sublist p i).subset learned)
      have submodel (b : Nat → Bool) (good : f.eval b = true) : c.eval b = true :=
        (CNF.eval_eq_true_iff ..).mp ((atRound_eval p i b).trans good) c (List.mem_append_right _ learned)
      apply Bool.eq_true_of_not_eq_false
      intro bad
      have equal : c = endpoint y u := GuardedRelay.only_binary_target order width sorted
        (submodel _ flipY) (submodel _ flipU) bad
      exact absent (equal ▸ learned)
  · intro l used
    change l ∈ [(y,false),(u,false)] at used
    rcases List.mem_pair.mp used with rfl | rfl
    · exact ay
    · exact au

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.SharedGuard
