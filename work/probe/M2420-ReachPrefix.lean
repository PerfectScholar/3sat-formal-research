import ResidualNAEQuadraticSignedBalanceParityClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encVertices encBalances)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (table table_poly)
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityTransport (moveRow move_row_poly)
set_option maxHeartbeats 500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Ns := encList N
private abbrev L := encPair N B
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev T := encList (encPair N (encPair N B))
abbrev encState := encPair Ps Bs
private abbrev S := encState
private abbrev O := encOption S

theorem names_poly : ComputableInPolyTime names Bs Ns :=
  (ComputableInPolyTime.flatten N).comp (map (map (fst N B)))

theorem scope_poly : ComputableInPolyTime scopeNames S Ns :=
  listAppend' (SignedClique.scope_poly.comp (fst Ps Bs)) (names_poly.comp (snd Ps Bs))

theorem pool_poly : ComputableInPolyTime pool Ns Ps := by
  let X := encPair Ns N
  let x := (fst X N).snd'
  let y := snd X N
  let key := x.prod y
  let two := cons' (key.prod (const (encOut:=B) false))
    (cons' (key.prod (const (encOut:=B) true)) (const (encOut:=Ps) []))
  let inner := flatMapWithInput (f:=fun (p : List Nat×Nat) y=>[((p.2,y),false),((p.2,y),true)]) (fst Ns N) two
  exact flatMapWithInput (f:=fun (ns : List Nat) x=>ns.flatMap (fun y=>[((x,y),false),((x,y),true)])) id' inner

private theorem move_with_poly : ComputableInPolyTime (fun p : CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Table×Balances=>p.2.map (moveRow p.1))
    (encPair T Bs) Bs := by
  let J := encPair T Bs
  exact mapWithInput (f:=fun (p : CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Table×Balances) r=>moveRow p.1 r)
    (snd T Bs) (move_row_poly.comp ((fst J Ls).fst'.prod (snd J Ls)))

theorem round_poly : ComputableInPolyTime (fun p : List Nat×State=>round p.1 p.2) (encPair Ns S) O := by
  let src := snd Ns S
  let tb := table_poly.comp ((fst Ns S).prod src.fst')
  let moved := move_with_poly.comp (tb.prod src.snd')
  let result := Dominance.classify_all_poly.comp (BalanceExchange.reduce_poly.comp moved)
  let base := (AutarkyProfile.dedup_poly P).comp (listAppend' src.fst' result.snd'.fst')
  let next := (optionSome S).comp (base.prod result.snd'.snd')
  exact result.fst'.ite next (const none)

theorem tick_poly : ComputableInPolyTime (fun p : List Nat×Option State=>tick p.1 p.2) (encPair Ns O) O := by
  let X := encPair Ns O
  let n := (fst X S).fst'
  have out := optionElimWithInput (body:=fun (p : List Nat×Option State) s=>round p.1 s)
    (snd Ns O) (const none) (round_poly.comp (n.prod (snd X S)))
  exact out.of_enc_eq (fun p=>by cases p.2 <;> rfl)

def stock (s : State) : List Pin := s.1++pool (scopeNames s)

def dummy (ns : List Nat) : Balances := [ns.map (fun n=>(n,true))]

theorem dummy_names (ns : List Nat) : names (dummy ns)=ns := by
  simp [dummy,names,List.map_map,Function.comp_def]

theorem dummy_poly : ComputableInPolyTime dummy Ns Bs :=
  cons' (map (id'.prod (const (encOut:=B) true))) (const [])

theorem stock_poly : ComputableInPolyTime stock S Ps :=
  listAppend' (fst Ps Bs) (pool_poly.comp scope_poly)

theorem pin_encoding {ps stock : List Pin} (nd : ps.Nodup) (sub : ps⊆stock) :
    (Ps ps).length≤(Ps stock).length := by
  obtain ⟨zs,perm,listed⟩ := List.subperm_iff.mp (List.subperm_of_subset nd sub)
  have same : (Ps zs).length=(Ps stock).length := by
    rw [length_encList,length_encList]
    exact (perm.map _).sum_eq
  exact (list_encoding_le P listed).trans same.le

theorem reachable (s : State) (i : Nat) {out : State}
    (h : (tick (scopeNames s))^[i] (some s)=some out) :
    out.1⊆pool (scopeNames s) ∧ (Ps out.1).length≤(Ps (stock s)).length ∧
      names out.2⊆scopeNames s ∧ positions out.2≤positions s.2 ∧ out.2.length ≤ s.2.length := by
  induction i generalizing out with
  | zero =>
    have eq : s=out := Option.some.inj h
    subst out
    exact ⟨base_scope s,list_encoding_le P (List.prefix_append _ _).sublist,
      fun _ hx=>List.mem_append_right _ hx,le_rfl,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases before : (tick (scopeNames s))^[i] (some s) with
    | none => simp [tick,before] at h
    | some mid =>
      obtain ⟨oldBase,_,oldNames,oldPos,oldLen⟩ := ih before
      obtain ⟨nd,base,names,positions,rows⟩ := round_resources _ mid out
        (by simpa [tick,before] using h) oldNames oldBase
      exact ⟨base,pin_encoding nd (fun _ hx=>List.mem_append_right _ (base hx)),names,
        positions.trans oldPos,rows.trans oldLen⟩


#print axioms reachable
end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback
