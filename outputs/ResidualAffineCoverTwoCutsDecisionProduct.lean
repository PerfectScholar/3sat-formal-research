import ResidualAffineCoverTwoCutsIterationInference

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Product

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials bottom)
open AffineCoverClosure (Within Stable)
open AffineCoverTwoCuts (ask ask_correct pending_exact)
open AffineCoverGuard.Restriction (rank)
open AffineRelativeBasis (holds_append select select_exact select_sublist select_minimal)

set_option maxRecDepth 14600
set_option maxHeartbeats 2300000

def Named {n : Nat} (owner : Nat → Fin n) (i : Fin n) (e : Eqn) : Prop :=
  ∀ v ∈ e.vars,owner v = i

def BoardOn {n : Nat} (owner : Nat → Fin n) (i : Fin n) (board : Equations) : Prop :=
  ∀ e ∈ board, Named owner i e

def On {n : Nat} (owner : Nat → Fin n) (i : Fin n) (q : Query) : Prop :=
  BoardOn owner i q.1 ∧ ∀ d ∈ q.2, BoardOn owner i d

def pack {α : Type} {n : Nat} (rows : Fin n → List α) : List α :=
  (List.finRange n).flatMap rows

def fuse {n : Nat} (parts : Fin n → Query) : Query :=
  (pack fun i => (parts i).1,pack fun i => (parts i).2)

theorem pack_mem {α : Type} {n : Nat} {rows : Fin n → List α} {r : α} :
    r ∈ pack rows ↔ ∃ i : Fin n, r ∈ rows i := by
  simp [pack,List.mem_flatMap]

theorem pack_holds {n : Nat} {boards : Fin n → Equations} {a : Assignment} :
    (AffineSystem.Holds (pack boards) a) ↔ ∀ i,(boards i).Holds a := by
  exact ⟨fun on i e used => on e (pack_mem.mpr ⟨i,used⟩),fun on e used => by
    obtain ⟨i,got⟩ := pack_mem.mp used
    exact on i e got⟩

theorem row_agrees {n : Nat} {owner : Nat → Fin n} {i : Fin n} {e : Eqn} {a b : Assignment}
    (domain : Named owner i e) (same : ∀ v,owner v = i → a v = b v) : e.Holds a ↔ e.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left (fun v hv => same v (domain v hv))]

theorem board_agrees {n : Nat} {owner : Nat → Fin n} {i : Fin n} {rows : Equations} {a b : Assignment}
    (domain : BoardOn owner i rows) (same : ∀ v,owner v = i → a v = b v) : rows.Holds a ↔ rows.Holds b :=
  forall₂_congr fun e used => row_agrees (domain e used) same

private def blend {n : Nat} (owner : Nat → Fin n) (choices : Fin n → Assignment) : Assignment :=
  fun v => choices (owner v) v

private theorem blend_holds {n : Nat} {owner : Nat → Fin n} {boards : Fin n → Equations}
    {choices : Fin n → Assignment} (domain : ∀ i,BoardOn owner i (boards i))
    (holds : ∀ i,(boards i).Holds (choices i)) : (AffineSystem.Holds (pack boards) (blend owner choices)) := by
  refine pack_holds.mpr fun i => (board_agrees (domain i) ?_).mpr (holds i)
  exact fun v eq => by simp [blend,eq]

private theorem extend {n : Nat} {owner : Nat → Fin n} {boards : Fin n → Equations}
    (domain : ∀ i,BoardOn owner i (boards i)) (live : ∀ i,XORSAT.Satisfiable (boards i))
    {i : Fin n} {a : Assignment} (on : (boards i).Holds a) :
    ∃ b : Assignment, AffineSystem.Holds (pack boards) b ∧ ∀ v,owner v = i → b v = a v := by
  classical
  choose pick valid using live
  let choices : Fin n → Assignment := fun j => if j = i then a else pick j
  refine ⟨blend owner choices,blend_holds domain ?_,fun v eq => by simp [blend,choices,eq]⟩
  intro j
  by_cases same : j = i
  · subst j
    simpa [choices] using on
  · simpa [choices,same] using valid j

theorem close_located {n : Nat} {owner : Nat → Fin n} {i : Fin n} {q : Query} (locality : On owner i q) :
    BoardOn owner i (AffineCoverClosure.close q).1 := by
  intro e used v present
  have entry := (AffineCoverClosure.round_invariants q q.2.length).2.2.2 used
  change e ∈ q.1 ++ (bottom ++ q.2.flatten.map AffineWidthTwo.negate) at entry
  rcases List.mem_append.mp entry with original | generated
  · exact locality.1 e original v present
  rcases List.mem_append.mp generated with fixed | fromDeny
  · obtain rfl := List.mem_singleton.mp fixed
    exact (List.not_mem_nil present).elim
  · obtain ⟨r,logged,rfl⟩ := List.mem_map.mp fromDeny
    obtain ⟨d,hd,hr⟩ := List.mem_flatten.mp logged
    exact locality.2 d hd r hr v present

private theorem rank_pack_ge {n : Nat} {owner : Nat → Fin n} {boards : Fin n → Equations} {i : Fin n}
    {d : Equations} (domain : ∀ i,BoardOn owner i (boards i))
    (live : ∀ i,XORSAT.Satisfiable (boards i)) (denial : BoardOn owner i d)
    (near : XORSAT.Satisfiable (d ++ boards i)) :
    rank (boards i) d ≤ rank (pack boards) d := by
  let rows := select (pack boards) d
  have atHome : BoardOn owner i rows :=
    fun e used => denial e (List.mem_reverse.mp ((select_sublist ..).subset used))
  have equivalent (a : Assignment) (on : (boards i).Holds a) : rows.Holds a ↔ d.Holds a := by
    obtain ⟨b,together,same⟩ := extend domain live on
    exact (board_agrees atHome same).symm.trans
      ((select_exact (pack boards) d b together).trans (board_agrees denial same))
  exact select_minimal (boards i) d rows near equivalent

private theorem largest_includes_pack {n : Nat} {owner : Nat → Fin n} {parts : Fin n → Query} {q : Query}
    (domains : ∀ i,On owner i (parts i))
    (shape : q.2 = (fuse parts).2) (inside : Within (fuse parts).1 q.1)
    (live : ∀ i, XORSAT.Satisfiable (AffineCoverClosure.close (parts i)).1) :
    Within (pack fun i => (AffineCoverClosure.close (parts i)).1) (AffineCoverClosure.close q).1 := by
  let boards : Fin n → Equations := fun i => (AffineCoverClosure.close (parts i)).1
  have domain (i : Fin n) := close_located (domains i)
  have near : Within (pack boards) q.1 := by
    intro a on
    apply inside a
    exact pack_holds.mpr fun i =>
      (AffineCoverClosure.round_invariants (parts i) (parts i).2.length).1 a ((pack_holds.mp on) i)
  apply AffineCoverClosure.close_greatest q near
  intro d logged alive
  rw [shape] at logged
  obtain ⟨i,used⟩ := pack_mem.mp logged
  obtain ⟨a,on⟩ := alive
  obtain ⟨hit,all⟩ := (holds_append ..).mp on
  have localHit : XORSAT.Satisfiable (d ++ boards i) :=
    ⟨a,(holds_append ..).mpr ⟨hit,(pack_holds.mp all) i⟩⟩
  have localRank := AffineCoverClosure.close_stable (parts i) d used localHit
  have le := rank_pack_ge domain live ((domains i).2 d used) localHit
  exact lt_of_lt_of_le localRank le

/-- Independent consistent local boards cannot jointly trigger singleton refutation. -/
theorem product_cannot_refute {n : Nat} {owner : Nat → Fin n} {parts : Fin n → Query}
    {q : Query} (domains : ∀ i,On owner i (parts i)) (shape : q.2 = (fuse parts).2)
    (inside : Within (fuse parts).1 q.1) (live : ∀ i,ask (parts i) ≠ some false) :
    ask q ≠ some false := by
  intro no
  have possible : ∀ i,XORSAT.Satisfiable (AffineCoverClosure.close (parts i)).1 := by
    intro i
    exact Classical.byContradiction (fun notLive => live i ((ask_refutes_iff_closed_inconsistent (parts i)).mpr notLive))
  have witnesses := possible
  choose pick trips using witnesses
  have together := blend_holds (fun i => close_located (domains i)) trips
  exact (ask_refutes_iff_closed_inconsistent q).mp no
    ⟨blend owner pick,largest_includes_pack domains shape inside possible _ together⟩

/-- A live denial from an independent local closure rules out a positive answer. -/
theorem product_cannot_accept {n : Nat} {owner : Nat → Fin n} {parts : Fin n → Query}
    {q : Query} (domains : ∀ i,On owner i (parts i)) (shape : q.2 = (fuse parts).2)
    (eq : ∀ a, q.1.Holds a ↔ (fuse parts).1.Holds a) {i : Fin n} {d : Equations}
    (pending : d ∈ (AffineCoverClosure.close (parts i)).2) : ask q ≠ some true := by
  intro result
  obtain ⟨a,model⟩ := (ask_correct q true result).mp rfl
  have localSat (j : Fin n) : AffineCoverClosure.Holds (parts j) a :=
    ⟨(pack_holds.mp ((eq a).mp model.1)) j,fun d used => model.2 d (shape ▸ pack_mem.mpr ⟨j,used⟩)⟩
  have possible (j : Fin n) : XORSAT.Satisfiable (AffineCoverClosure.close (parts j)).1 :=
    ⟨a,((AffineCoverClosure.close_exact (parts j) a).mpr (localSat j)).1⟩
  let boards : Fin n → Equations := fun j => (AffineCoverClosure.close (parts j)).1
  obtain ⟨b,both⟩ := (AffineCoverClosure.close_residual (parts i) pending).1
  obtain ⟨deny,base⟩ := (holds_append ..).mp both
  obtain ⟨t,on,links⟩ := extend (boards := boards) (fun j => close_located (domains j)) possible base
  have originally := (pending_exact.mp pending).1
  have denied := (board_agrees ((domains i).2 d originally) links).mpr deny
  have closed := largest_includes_pack domains shape (fun a => (eq a).mpr) possible t on
  have live := (holds_append ..).mpr ⟨denied,closed⟩
  have existsPending : d ∈ (AffineCoverClosure.close q).2 :=
    pending_exact.mpr ⟨shape ▸ pack_mem.mpr ⟨i,originally⟩,⟨t,live⟩⟩
  have done : (AffineCoverClosure.close q).2.isEmpty = true := by
    change AffineCoverPairClosure.finish (AffineCoverClosure.close q) = some true at result
    unfold AffineCoverPairClosure.finish at result
    split at result
    · assumption
    · exact ((by decide : (none : Option Bool) ≠ some true) result).elim
  rw [List.isEmpty_iff.mp done] at existsPending
  exact List.not_mem_nil existsPending

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.Product

