import ResidualCofactorTrim

/-! Recover independent blocks by following co-occurring hidden names only. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.Blocks

open Cslib.Logic.PL
open Trim (Query header)

abbrev Names := List Nat

def active (q : Query) : Names := q.1.distinctVars.filter q.2.contains

theorem mem_active {q : Query} {v : Nat} : v ∈ active q ↔ v ∈ q.1.distinctVars ∧ v ∈ q.2 := by
  simp [active]

private theorem row_active {q : Query} {r : Clause Nat} (hr : r ∈ q.1) {l : Literal Nat}
    (hl : l ∈ r) (off : l.1 ∈ q.2) : l.1 ∈ active q :=
  mem_active.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩),off⟩

def grow (q : Query) (seen : Names) : Names := (active q).filter fun v =>
  seen.contains v || (TwoTerminal.localRows q.1 seen).distinctVars.contains v

theorem mem_grow {q : Query} {b : Names} {v : Nat} : v ∈ grow q b ↔
    v ∈ active q ∧ (v ∈ b ∨ v ∈ (TwoTerminal.localRows q.1 b).distinctVars) := by
  simp [grow,Bool.or_eq_true]

def Closed (q : Query) (b : Names) : Prop :=
  ∀ r ∈ TwoTerminal.localRows q.1 b, ∀ l ∈ r, l.1 ∈ q.2 → l.1 ∈ b

theorem closed_iff {q : Query} {b : Names} : Closed q b ↔ grow q b ⊆ b := by
  constructor
  · intro closed v hit
    obtain ⟨live,before | near⟩ := mem_grow.mp hit
    · exact before
    · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      exact closed r hr (v,bit) hl (mem_active.mp live).2
  · intro subset r hr l hl hidden
    exact subset (mem_grow.mpr ⟨row_active (TwoTerminal.mem_local.mp hr).1 hl hidden,Or.inr
      (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))⟩)

def reach (k : Nat) (q : Query) (v : Nat) : Names := (grow q)^[k] [v]

theorem reach_succ (k : Nat) (q : Query) (v : Nat) : reach (k+1) q v = grow q (reach k q v) :=
  Function.iterate_succ_apply' _ _ _

theorem reach_active {q : Query} {v : Nat} (hv : v ∈ active q) (k : Nat) :
    v ∈ reach k q v ∧ reach k q v ⊆ active q := by
  induction k with
  | zero => exact ⟨List.mem_singleton_self v,fun w seen => (List.mem_singleton.mp seen).symm ▸ hv⟩
  | succ k ih =>
    rw [reach_succ]
    exact ⟨mem_grow.mpr ⟨hv,.inl ih.1⟩,fun _ h => (mem_grow.mp h).1⟩

def offer (k : Nat) (q : Query) (v : Nat) : Names := (active q).filter (reach k q v).contains

theorem offer_mem {k : Nat} {q : Query} {v w : Nat} (hv : v ∈ active q) :
    w ∈ offer k q v ↔ w ∈ reach k q v := by
  simp only [offer,List.mem_filter,List.contains_iff_mem]
  exact ⟨And.right,fun h => ⟨(reach_active hv k).2 h,h⟩⟩

def blocks (k : Nat) (q : Query) : List Names := ((active q).map (offer k q)).dedup

theorem block_cases {k : Nat} {q : Query} {b : Names} (member : b ∈ blocks k q) :
    ∃ v ∈ active q, offer k q v = b := List.mem_map.mp (List.mem_dedup.mp member)

theorem block_scope {k : Nat} {q : Query} {b : Names} (member : b ∈ blocks k q) : b ⊆ active q := by
  obtain ⟨v,_,rfl⟩ := block_cases member
  exact fun _ h => (List.mem_filter.mp h).1

theorem block_unique {k : Nat} {q : Query} {b : Names} (member : b ∈ blocks k q) : b.Nodup := by
  obtain ⟨v,_,rfl⟩ := block_cases member
  exact ((CNF.nodup_distinctVars _).filter _).filter _

theorem block_cover {k : Nat} {q : Query} {v : Nat} (hv : v ∈ active q) : ∃ b ∈ blocks k q, v ∈ b :=
  ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem hv),(offer_mem hv).mpr (reach_active hv k).1⟩

def blockCheck (k : Nat) (q : Query) (b : Names) : Bool := decide (b.length ≤ k) && (grow q b).all b.contains

def ready (k : Nat) (q : Query) : Bool := (blocks k q).all (blockCheck k q)

theorem check_iff {k : Nat} {q : Query} {b : Names} : blockCheck k q b = true ↔ b.length ≤ k ∧ Closed q b := by
  simp [blockCheck,closed_iff,List.all_eq_true]
  exact fun _ => Iff.rfl

theorem ready_block {k : Nat} {q : Query} (ok : ready k q = true) {b : Names} (seen : b ∈ blocks k q) :
    b.length ≤ k ∧ Closed q b := check_iff.mp (List.all_eq_true.mp ok b seen)

private theorem reach_inside {q : Query} {b : Names} (closed : Closed q b) {v : Nat} (seed : v ∈ b)
    (k : Nat) : reach k q v ⊆ b := by
  induction k with
  | zero => exact fun w h => (List.mem_singleton.mp h).symm ▸ seed
  | succ k ih =>
    intro w atDepth
    rw [reach_succ] at atDepth
    rcases (mem_grow.mp atDepth).2 with older | near
    · exact ih older
    · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      obtain ⟨used,t,ht,hit⟩ := TwoTerminal.mem_local.mp hr
      exact closed r (TwoTerminal.mem_local.mpr ⟨used,t,ht,ih hit⟩) (w,bit) hl
        (mem_active.mp (mem_grow.mp atDepth).1).2

private theorem no_enter {q : Query} {b : Names} (closed : Closed q b) {v : Nat} (hv : v ∈ active q)
    (k : Nat) {w : Nat} (path : w ∈ reach k q v) (hit : w ∈ b) : v ∈ b := by
  induction k generalizing w with
  | zero => exact (List.mem_singleton.mp path) ▸ hit
  | succ k ih =>
    rw [reach_succ] at path
    rcases (mem_grow.mp path).2 with older | near
    · exact ih older hit
    · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
      obtain ⟨used,t,ht,touched⟩ := TwoTerminal.mem_local.mp hr
      have after := closed r (TwoTerminal.mem_local.mpr ⟨used,(w,bit),hl,hit⟩) t ht
        (mem_active.mp ((reach_active hv k).2 touched)).2
      exact ih touched after

theorem overlap_equal {k : Nat} {q : Query} (ok : ready k q = true) {b c : Names}
    (hb : b ∈ blocks k q) (hc : c ∈ blocks k q) {w : Nat} (left : w ∈ b) (right : w ∈ c) : b = c := by
  have cl := (ready_block ok hb).2
  have cr := (ready_block ok hc).2
  obtain ⟨u,hu,rfl⟩ := block_cases hb
  obtain ⟨v,hv,rfl⟩ := block_cases hc
  have seedL := no_enter cr hu k ((offer_mem hu).mp left) right
  have seedR := no_enter cl hv k ((offer_mem hv).mp right) left
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact ⟨fun h => (offer_mem hv).mp (reach_inside cr seedL k h),
    fun h => (offer_mem hu).mp (reach_inside cl seedR k h)⟩

def piece (q : Query) (b : Names) : FactorOrder := ((TwoTerminal.localRows q.1 b).eval,b)

def plan (k : Nat) (q : Query) : List FactorOrder := ((header q).eval,[]) :: (blocks k q).map (piece q)

theorem plan_private {k : Nat} {q : Query} (ok : ready k q = true) : PrivateReads (plan k q) := by
  refine List.pairwise_cons.mpr ⟨?_,?_⟩
  · intro g seen
    obtain ⟨b,member,rfl⟩ := List.mem_map.mp seen
    refine ⟨?_,?_⟩
    · intro a c same
      apply CNF.eval_congr
      intro v live
      obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp live
      exact same v fun inB => (TwoTerminal.mem_outside.mp hr).2 (v,bit) hl (mem_active.mp (block_scope member inB)).2
    · intro a c same
      exact congrArg _ (funext fun v => same v List.not_mem_nil)
  · apply List.pairwise_map.mpr
    have unique : (blocks k q).Pairwise (· ≠ ·) := List.nodup_dedup _
    apply unique.imp_of_mem
    intro b c hb hc diff
    have avoid {b c : Names} (closed : Closed q b) (scope : c ⊆ active q) (separate : ∀ {v}, v ∈ b → v ∉ c) :
        Insensitive (TwoTerminal.localRows q.1 b).eval c := by
      intro a d same
      apply CNF.eval_congr
      intro v visible
      obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp visible
      exact same v fun inC => separate (closed r hr (v,bit) hl (mem_active.mp (scope inC)).2) inC
    exact ⟨avoid (ready_block ok hb).2 (block_scope hc) (fun here there => diff (overlap_equal ok hb hc here there)),
      avoid (ready_block ok hc).2 (block_scope hb) (fun there here => diff (overlap_equal ok hb hc here there))⟩

theorem plan_eval (k : Nat) (q : Query) (a : Assignment) : combines (plan k q) a = q.1.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [plan,combines,List.all_eq_true,List.forall_mem_cons,List.forall_mem_map,piece,CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨head,parts⟩ r used
    by_cases hit : TwoTerminal.touches q.2 r = true
    · obtain ⟨l,hl,hidden⟩ := (TwoTerminal.touches_iff ..).mp hit
      obtain ⟨b,hb,within⟩ := block_cover (k := k) (row_active used hl hidden)
      exact parts b hb r (TwoTerminal.mem_local.mpr ⟨used,l,hl,within⟩)
    · exact head r (List.mem_filter.mpr ⟨used,by simp [Bool.eq_false_iff.mpr hit]⟩)
  · intro valid
    exact ⟨fun r hr => valid r (TwoTerminal.mem_outside.mp hr).1,
      fun b _ r hr => valid r (TwoTerminal.mem_local.mp hr).1⟩

theorem plan_scope {k : Nat} {q : Query} {v : Nat} : v ∈ privateOrder (plan k q) ↔ v ∈ active q := by
  simp only [privateOrder,plan,List.flatMap_cons,List.nil_append,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hv⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    exact block_scope hb hv
  · intro hv
    obtain ⟨b,hb,seen⟩ := block_cover (k := k) hv
    exact ⟨piece q b,List.mem_map_of_mem hb,seen⟩

theorem plan_project (k : Nat) (q : Query) (a : Assignment) :
    project (combines (plan k q)) (privateOrder (plan k q)) a = project q.1.eval q.2 a := by
  rw [show combines (plan k q) = q.1.eval from funext (plan_eval k q)]
  apply Bool.eq_iff_iff.mpr
  simp only [project_exact]
  constructor
  · rintro ⟨b,same,model⟩
    exact ⟨b,fun v off => same v fun h => off (mem_active.mp (plan_scope.mp h)).2,model⟩
  · rintro ⟨b,same,model⟩
    let c (v : Nat) := if v ∈ q.1.distinctVars then b v else a v
    have valid : q.1.eval c = true := (CNF.eval_congr fun v hv => by simp [c,CNF.mem_distinctVars.mpr hv]).trans model
    refine ⟨c,fun v off => ?_,valid⟩
    by_cases live : v ∈ q.1.distinctVars
    · simpa [c,live] using same v (fun hit => off (plan_scope.mpr (mem_active.mpr ⟨live,hit⟩)))
    · simp [c,live]

end CanonicalResidual.PhaseJoin.Cofactor.Blocks

#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.overlap_equal
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.plan_private
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.plan_project
