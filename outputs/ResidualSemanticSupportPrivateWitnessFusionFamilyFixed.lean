import ResidualSemanticSupportPrivateWitnessFusionFamilyCost

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family

open Cslib.Logic.PL Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (Factor Board encNames encFactor)
open PairProjectionSupport (masks)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18500

def board (scopes : List Names) : Board := Join.fromCNF (scopes.map positive)

structure LinearTriples (scopes : List Names) (k : Nat) : Prop where
  unique : scopes.Nodup
  shape : ∀ s ∈ scopes, s.length = 3 ∧ s.Nodup ∧ uniform k s
  overlap : ∀ s ∈ scopes, ∀ t ∈ scopes, s ≠ t →
    ∀ x ∈ s, x ∈ t → ∀ v ∈ s, v ∈ t → v = x
  repeated : ∀ s ∈ scopes, ∀ v ∈ s, ∃ t ∈ scopes, t ≠ s ∧ v ∈ t

theorem board_eq (scopes : List Names) :
    board scopes = scopes.map (Join.rowFactor ∘ positive) := by
  simp [board,Join.fromCNF,List.map_map]

private theorem two_names {s : Names} (size : s.length = 3) (nd : s.Nodup) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  rcases s with _ | ⟨a,s⟩
  · simp at size
  rcases s with _ | ⟨b,s⟩
  · simp at size
  have different : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
  exact ⟨a,List.mem_cons_self,b,List.mem_cons_of_mem _ List.mem_cons_self,different⟩

private theorem apart_scopes {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k)
    {s t : Names} (hs : s ∈ scopes) (ht : t ∈ scopes) (ne : s ≠ t) : ¬ s ⊆ t := by
  intro contained
  obtain ⟨x,hx,y,hy,apart⟩ := two_names (shape.shape s hs).1 (shape.shape s hs).2.1
  exact apart (shape.overlap s hs t ht ne x hx (contained hx) y hy (contained hy)).symm

private theorem row_injective {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k)
    {s t : Names} (hs : s ∈ scopes) (ht : t ∈ scopes)
    (same : Join.rowFactor (positive s) = Join.rowFactor (positive t)) : s = t := by
  simpa only [positive_scope (shape.shape s hs).2.1,positive_scope (shape.shape t ht).2.1] using
    congrArg Prod.fst same

private theorem board_nodup {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k) :
    (board scopes).Nodup := by
  rw [board_eq]
  exact shape.unique.map_on (fun s hs t ht eq => row_injective shape hs ht eq)

private theorem trial_absent {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k)
    {p : Sparse.Pair} (left : p.1 ∈ board scopes) (right : p.2 ∈ board scopes) :
    Join.trial (board scopes) p = none := by
  rw [board_eq] at left right
  obtain ⟨s,hs,foundA⟩ := List.mem_map.mp left
  obtain ⟨t,ht,foundB⟩ := List.mem_map.mp right
  by_cases eq : p.1 = p.2
  · simp [Join.trial,eq]
  · have off : s ≠ t := fun h => eq (foundA.symm.trans ((congrArg (Join.rowFactor ∘ positive) h).trans foundB))
    have scopeA : p.1.1 = s := (congrArg Prod.fst foundA).symm.trans (positive_scope (shape.shape s hs).2.1)
    have scopeB : p.2.1 = t := (congrArg Prod.fst foundB).symm.trans (positive_scope (shape.shape t ht).2.1)
    have cannot : ¬ (Join.common p.1.1 (Join.remainder (board scopes) p.1)).all p.2.1.contains = true := by
      intro yes
      apply apart_scopes shape hs ht off
      intro v on
      obtain ⟨u,hu,distinct,also⟩ := shape.repeated s hs v on
      have located : Join.rowFactor (positive u) ∈ board scopes := by
        rw [board_eq]; exact List.mem_map.mpr ⟨u,hu,rfl⟩
      have other : Join.rowFactor (positive u) ≠ p.1 := fun err =>
        distinct (row_injective shape hu hs (err.trans foundA.symm))
      have shared := Join.mem_common.mpr
        ⟨scopeA.symm ▸ on,Join.rowFactor (positive u),Join.mem_remainder.mpr ⟨located,other⟩,
         (positive_scope (shape.shape u hu).2.1).symm ▸ also⟩
      have contained := List.contains_iff_mem.mp (List.all_eq_true.mp yes v shared)
      exact scopeB ▸ contained
    simp [Join.trial,eq,cannot]

private theorem without_one_length {s : Names} {x : Nat} (unique : s.Nodup) (hx : x ∈ s) :
    (s.filter (· != x)).length + 1 = s.length := by
  have counts := List.length_eq_countP_add_countP (fun v : Nat => v == x) (l := s)
  rw [← List.count_eq_countP,unique.count_of_mem hx,List.countP_eq_length_filter] at counts
  change s.length = 1 + (s.filter (· != x)).length at counts
  omega

private theorem pair_grows {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k)
    {p : Sparse.Pair} (left : p.1 ∈ board scopes) (right : p.2 ∈ board scopes)
    (different : p.1 ≠ p.2) (overlap : Sparse.shared p.1 p.2 ≠ []) :
    Peak.bits (board scopes) < Peak.bits (Sparse.replace (board scopes) p) := by
  have total := Peak.Batch.rest_bits (ts := board scopes) different
  have distinctBoard := board_nodup shape
  rw [Peak.Batch.removedCost,distinctBoard.count_of_mem left,distinctBoard.count_of_mem right,
    Nat.one_mul,Nat.one_mul] at total
  rw [board_eq] at left right
  obtain ⟨s,hs,aEq⟩ := List.mem_map.mp left
  obtain ⟨t,ht,bEq⟩ := List.mem_map.mp right
  have apart : s ≠ t := fun eq => different (aEq.symm.trans ((congrArg (Join.rowFactor ∘ positive) eq).trans bEq))
  have scA : p.1.1 = s := (congrArg Prod.fst aEq).symm.trans (positive_scope (shape.shape s hs).2.1)
  have scB : p.2.1 = t := (congrArg Prod.fst bEq).symm.trans (positive_scope (shape.shape t ht).2.1)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ overlap
  have shared := Sparse.mem_shared.mp hx
  have xS : x ∈ s := scA ▸ shared.1
  have xT : x ∈ t := scB ▸ shared.2
  let free := (s.filter (· != x)) ++ (t.filter (· != x))
  let visible := Sparse.boundary (board scopes) p
  have unique : free.Nodup := by
    apply ((shape.shape s hs).2.1.filter _).append ((shape.shape t ht).2.1.filter _)
    intro v l r
    obtain ⟨ls,off⟩ := List.mem_filter.mp l
    obtain ⟨rs,_⟩ := List.mem_filter.mp r
    exact (bne_iff_ne.mp off) (shape.overlap s hs t ht apart x xS xT v ls rs)
  have four : free.length = 4 := by
    have l := without_one_length (shape.shape s hs).2.1 xS
    have r := without_one_length (shape.shape t ht).2.1 xT
    have threeL := (shape.shape s hs).1
    have threeR := (shape.shape t ht).1
    change ((s.filter (· != x)) ++ (t.filter (· != x))).length = 4
    rw [List.length_append]
    omega
  have xOff : x ∉ free := by simp [free]
  have valueWidth : uniform k free := by
    intro v hv
    rcases List.mem_append.mp hv with l | r
    · exact (shape.shape s hs).2.2 v (List.mem_filter.mp l).1
    · exact (shape.shape t ht).2.2 v (List.mem_filter.mp r).1
  have outsideFree (v : Nat) (hfree : v ∈ free) :
      ∃ u ∈ scopes, u ≠ s ∧ u ≠ t ∧ v ∈ u := by
    rcases List.mem_append.mp hfree with l | r
    · obtain ⟨l,away⟩ := List.mem_filter.mp l
      obtain ⟨u,hu,off,live⟩ := shape.repeated s hs v l
      refine ⟨u,hu,off,?_ ,live⟩
      intro eq
      exact (bne_iff_ne.mp away) (shape.overlap s hs t ht apart x xS xT v l (eq ▸ live))
    · obtain ⟨r,away⟩ := List.mem_filter.mp r
      obtain ⟨u,hu,off,live⟩ := shape.repeated t ht v r
      refine ⟨u,hu,?_ ,off,live⟩
      intro eq
      exact (bne_iff_ne.mp away) (shape.overlap s hs t ht apart x xS xT v (eq ▸ live) r)
  have incl : free ⊆ visible := by
    intro v hv
    obtain ⟨u,hu,offA,offB,on⟩ := outsideFree v hv
    have liveU : Join.rowFactor (positive u) ∈ board scopes := by
      rw [board_eq]; exact List.mem_map.mpr ⟨u,hu,rfl⟩
    have noA : Join.rowFactor (positive u) ≠ p.1 := fun h =>
      offA (row_injective shape hu hs (h.trans aEq.symm))
    have noB : Join.rowFactor (positive u) ≠ p.2 := fun h =>
      offB (row_injective shape hu ht (h.trans bEq.symm))
    refine Sparse.mem_boundary.mpr ⟨?_,
      Join.rowFactor (positive u),Sparse.mem_rest.mpr ⟨liveU,noA,noB⟩,
      (positive_scope (shape.shape u hu).2.1).symm ▸ on⟩
    rcases List.mem_append.mp hv with h | h
    · exact Or.inl (scA.symm ▸ (List.mem_filter.mp h).1)
    · exact Or.inr (scB.symm ▸ (List.mem_filter.mp h).1)
  have witness (row : Names) (_ : row ∈ masks free.length free) :
      Holds (fun v => row.contains v || !free.contains v) (Sparse.fuse visible p) := by
    let a := fun v => row.contains v || !free.contains v
    have on : a x = true := by simp [a,xOff]
    have asg {u : Names} (hu : u.length = 3) (ux : x ∈ u) : Holds a (Join.rowFactor (positive u)) := by
      apply (Join.row_factor_exact (r := positive u) (a := a) ?_).mpr
      · exact (Clause.eval_eq_true_iff ..).mpr
          ⟨(x,true),List.mem_map.mpr ⟨x,ux,rfl⟩,on⟩
      · simp [positive,hu]
    have within (v : Nat) (h : v ∈ visible) : v ∈ p.1.1 ∨ v ∈ p.2.1 :=
      (Sparse.mem_boundary.mp h).1
    exact (Sparse.fuse_exact within a).mpr
      ⟨a,fun _ _ => rfl,aEq ▸ asg (shape.shape s hs).1 xS,bEq ▸ asg (shape.shape t ht).1 xT⟩
  have rows := full_projection_lower (f := Sparse.fuse visible p) rfl incl unique valueWidth witness
  have names := list_cost_inclusion encNat unique incl
  change (encNames free).length ≤ (encNames visible).length at names
  rw [names_length free valueWidth,four] at names
  rw [four] at rows
  have fstCost : (encFactor p.1).length = 30*(2*k+1)+8 :=
    aEq ▸ positive3_length (shape.shape s hs).1 (shape.shape s hs).2.1 (shape.shape s hs).2.2
  have sndCost : (encFactor p.2).length = 30*(2*k+1)+8 :=
    bEq ▸ positive3_length (shape.shape t ht).1 (shape.shape t ht).2.1 (shape.shape t ht).2.2
  have frame : (encFactor (Sparse.fuse visible p)).length =
    2*(encNames visible).length+1+(encList encNames (Sparse.fuse visible p).2).length := by
    change (encPair encNames (encList encNames) (Sparse.fuse visible p)).length = _
    rw [length_encPair]
    rfl
  rw [Sparse.replace,Peak.Batch.bits_cons]
  unfold Peak.Batch.weight at total ⊢
  change Peak.bits (board scopes) < Peak.bits (Sparse.rest (board scopes) p) +
    (2 * (encFactor (Sparse.fuse visible p)).length + 1)
  rw [fstCost,sndCost] at total
  rw [frame]
  norm_num at rows
  omega

theorem positive_board_fixed {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k) :
    Sparse.step (board scopes) = none := by
  have noSimple : Join.step (board scopes) = none := by
    unfold Join.step
    apply List.findSome?_eq_none_iff.mpr
    intro p hp
    obtain ⟨l,r⟩ := Join.mem_pairs.mp hp
    exact trial_absent shape l r
  simp only [Sparse.step,noSimple,Option.orElse_none]
  apply List.findSome?_eq_none_iff.mpr
  intro p hp
  obtain ⟨l,r⟩ := Join.mem_pairs.mp hp
  cases h : Sparse.offer (board scopes) p with
  | none => rfl
  | some out =>
    obtain ⟨ne,result,fits⟩ := Sparse.offer_result h
    have shared : Sparse.shared p.1 p.2 ≠ [] := by
      intro empty
      simp [Sparse.offer,empty] at h
    have strict := pair_grows shape l r ne shared
    rw [result] at strict
    exact (Nat.not_le_of_gt strict fits).elim

theorem positive_board_run {scopes : List Names} {k : Nat} (shape : LinearTriples scopes k) :
    Sparse.run (board scopes) = board scopes := by
  have one : Sparse.advance (board scopes) = board scopes := by
    simp [Sparse.advance,positive_board_fixed shape]
  have all (n : Nat) : Sparse.advance^[n] (board scopes) = board scopes := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,one]
  exact all _

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family
