import ResidualNAEQuadraticSignedBalanceParityClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encVertices encBalances)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (table table_poly)
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityTransport (moveRow move_row_poly)
set_option maxHeartbeats 800000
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

private theorem option_bind_left_poly {α β γ : Type}
    (A : α ↪ List Bool) (B : β ↪ List Bool) (G : γ ↪ List Bool)
    {f : α×β→Option γ}
    (hf : ComputableInPolyTime f (encPair A B) (encOption G)) :
    ComputableInPolyTime (fun p : α×Option β=>p.2.bind (fun q=>f (p.1,q)))
      (encPair A (encOption B)) (encOption G) := by
  let X := encPair A (encOption B)
  have body : ComputableInPolyTime (fun p : (α×Option β)×β=>f (p.1.1,p.2))
      (encPair X B) (encOption G) := hf.comp ((fst X B).fst'.prod (snd X B))
  have out := optionElimWithInput (value:=Prod.snd) (fallback:=fun (_ : α×Option β)=>(none : Option γ))
    (body:=fun p q=>f (p.1,q)) (snd A (encOption B)) (const (encOut:=encOption G) none) body
  refine out.of_enc_eq ?_
  rintro ⟨a,o⟩
  cases o <;> rfl

attribute [local irreducible] round in
theorem tick_poly : ComputableInPolyTime (fun p : List Nat×Option State=>tick p.1 p.2) (encPair Ns O) O :=
  option_bind_left_poly Ns S S round_poly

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

def cap (s : State) : Nat :=
  2*(Ps (stock s)).length+2+2*(S s).length*(4*(Bs (dummy (scopeNames s))).length+5)+(S s).length

theorem cap_poly : PolyBounded (fun s : State=>(S s).length) cap := by
  have n : PolyBounded (fun s : State=>(S s).length) (fun s=>(S s).length) := .self
  have stockSize := stock_poly.polyBounded_length
  have dummySize := (dummy_poly.comp scope_poly).polyBounded_length
  exact ((((PolyBounded.const 2).mul stockSize).add (.const 2)).add
    (((PolyBounded.const 2).mul n).mul (((PolyBounded.const 4).mul dummySize).add (.const 5)))).add n

theorem cap_reachable (s : State) (i : Nat) :
    (O ((tick (scopeNames s))^[i] (some s))).length ≤ cap s := by
  cases h : (tick (scopeNames s))^[i] (some s) with
  | none => simp [encOption_none,cap]
  | some out =>
    obtain ⟨_,base,cover,pos,rows⟩ := reachable s i h
    have size : (Bs out.2).length ≤ 2*positions out.2*(4*(Bs (dummy (scopeNames s))).length+5)+out.2.length :=
      system_size (dummy (scopeNames s)) out.2 (by rw [dummy_names]; exact cover)
    have p : positions out.2≤(S s).length := pos.trans ((positions_size s.2).trans
      (length_le_encPair_right Ps Bs s))
    have r : out.2.length≤(S s).length := rows.trans ((length_le_length_encList Ls s.2).trans
      (length_le_encPair_right Ps Bs s))
    have large := Nat.mul_le_mul_right (4*(Bs (dummy (scopeNames s))).length+5) (Nat.mul_le_mul_left 2 p)
    rw [encOption_some,List.length_cons,length_encPair]
    change 2*(Ps out.1).length+1+(Bs out.2).length+1≤cap s
    unfold cap
    omega

theorem close_poly : ComputableInPolyTime close S O := by
  let count := unary_add' ((length_list Ls).comp (snd Ps Bs)) (const 1)
  exact iterateWith (step:=tick) scope_poly count ((optionSome S).comp id') tick_poly cap_poly
    (fun s i _=>cap_reachable s i)

#print axioms round_poly
#print axioms reachable
#print axioms cap_reachable
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Feedback



