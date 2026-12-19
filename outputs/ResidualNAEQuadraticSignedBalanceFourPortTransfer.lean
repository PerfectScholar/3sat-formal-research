import ResidualNAEQuadraticSignedBalanceFourPortProjectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Transfer

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encBalances encVertices)
open FourPortTable (Pattern Mask)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def embed (t : Ports) (base x : Nat) : Nat :=
  if x=0 then t.1 else if x=1 then t.2.1 else if x=2 then t.2.2.1
  else if x=3 then t.2.2.2 else base+(x-4)

theorem embed_port (t : Ports) (base x : Nat) (hx : x<4) :
    embed t base x∈ports t := by
  interval_cases x <;> simp [ports,embed]

theorem port_image (t : Ports) (base x : Nat) (hx : x∈ports t) :
    ∃ j<4,embed t base j=x := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩

theorem embed_high (t : Ports) (base x : Nat) (hx : 4≤x) :
    embed t base x=base+(x-4) := by
  simp [embed,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega,show x≠3 by omega]

theorem embed_injective (t : Ports) (base : Nat) (ne : distinct t)
    (high : ∀ x∈ports t,x<base) : Function.Injective (embed t base) := by
  intro x y eq
  by_cases hx : x<4
  · by_cases hy : y<4
    · rcases ne with ⟨⟨uv,uw,vw⟩,ux,vx,wx⟩
      change t.1≠t.2.1 at uv
      change t.1≠t.2.2.1 at uw
      change t.2.1≠t.2.2.1 at vw
      interval_cases x <;> interval_cases y <;>
        simp [embed,uv,uw,vw,ux,vx,wx,uv.symm,uw.symm,vw.symm,ux.symm,vx.symm,wx.symm] at eq ⊢
    · have lo := high _ (embed_port t base x hx)
      rw [eq,embed_high t base y (by omega)] at lo
      omega
  · by_cases hy : y<4
    · have lo := high _ (embed_port t base y hy)
      rw [←eq,embed_high t base x (by omega)] at lo
      omega
    · rw [embed_high t base x (by omega),embed_high t base y (by omega)] at eq
      omega

def moveRow (t : Ports) (base : Nat) (r : Vertices) : Vertices :=
  r.map fun l=>(embed t base l.1,l.2)

def moveBank (t : Ports) (base : Nat) (rs : Balances) : Balances :=
  rs.map (moveRow t base)

def emit (t : Ports) (base : Nat) (m : Mask) : Balances :=
  moveBank t base (FourPortTable.canonical m)

theorem move_tally (t : Ports) (base : Nat) (a : Nat→Bool) (r : Vertices) :
    tally a (moveRow t base r)=tally (a ∘ embed t base) r := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    change tally a ((embed t base l.1,l.2)::moveRow t base r)=_
    rw [tally_cons,tally_cons,ih]
    rfl

theorem move_exact (t : Ports) (base : Nat) (a : Nat→Bool) (rs : Balances) :
    HoldsBalances a (moveBank t base rs)↔HoldsBalances (a ∘ embed t base) rs := by
  simp only [moveBank,HoldsBalances,List.forall_mem_map,move_tally]

theorem pull_pattern (t : Ports) (base : Nat) (a : Nat→Bool) :
    FourPortTable.patternOf (a ∘ embed t base)=patternOf t a := by
  simp [FourPortTable.patternOf,patternOf,edgeBit,embed,Function.comp_apply]

theorem emit_agreement (t : Ports) (base : Nat) (m : Mask) (a : Nat→Bool)
    (ne : distinct t) (high : ∀ x∈ports t,x<base) :
    (∃ b : Nat→Bool,(∀ x∈ports t,b x=a x) ∧ HoldsBalances b (emit t base m))↔
      FourPortTable.allows m (patternOf t a)=true := by
  rw [←pull_pattern t base a,←FourPortTable.canonical_exact]
  constructor
  · rintro ⟨b,same,fit⟩
    exact ⟨b ∘ embed t base,fun x hx=>same _ (embed_port t base x hx),
      (move_exact _ _ _ _).mp fit⟩
  · rintro ⟨c,same,fit⟩
    let b := c ∘ Function.invFun (embed t base)
    have decoded : b ∘ embed t base=c := funext (fun x=>
      congrArg c (Function.leftInverse_invFun (embed_injective t base ne high) x))
    refine ⟨b,?_,(move_exact _ _ _ _).mpr (decoded.symm ▸ fit)⟩
    intro x xp
    obtain ⟨j,jh,rfl⟩ := port_image t base x xp
    exact congrFun decoded j |>.trans (same j jh)

theorem emit_relation (t : Ports) (base : Nat) (m : Mask) (p : Pattern)
    (ne : distinct t) (high : ∀ x∈ports t,x<base) :
    (∃ a : Nat→Bool,HoldsBalances a (emit t base m) ∧ patternOf t a=p)↔
      FourPortTable.allows m p=true := by
  constructor
  · rintro ⟨a,fit,rfl⟩
    exact (emit_agreement t base m a ne high).mp ⟨a,fun _ _=>rfl,fit⟩
  · intro yes
    let a := realize t p
    have pa := realize_pattern t p ne
    obtain ⟨b,same,fit⟩ := (emit_agreement t base m a ne high).mpr (pa.symm ▸ yes)
    have eq : patternOf t b=patternOf t a := by
      simp only [patternOf,edgeBit,same t.1 (by simp [ports]),same t.2.1 (by simp [ports]),
        same t.2.2.1 (by simp [ports]),same t.2.2.2 (by simp [ports])]
    exact ⟨b,fit,eq.trans pa⟩

theorem emit_count (t : Ports) (base : Nat) (m : Mask) :
    (emit t base m).length≤8 := by
  simpa [emit,moveBank] using (FourPortTable.canonical_shape m).1

theorem emit_row (t : Ports) (base : Nat) (m : Mask) (r : Vertices) (rm : r∈emit t base m) :
    r.length=5 ∧ ∀ l∈r,l.1∈ports t∨(base≤l.1 ∧ l.1<base+8) := by
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  obtain ⟨len,scope⟩ := (FourPortTable.canonical_shape m).2 q qm
  refine ⟨by simpa [moveRow] using len,?_⟩
  intro l lm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp lm
  by_cases h : v.1<4
  · exact Or.inl (embed_port t base _ h)
  · have high := scope v vm
    rw [embed_high t base _ (by omega)]
    exact Or.inr ⟨by omega,by omega⟩

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encPair N (encPair N (encPair N N))
private abbrev TB := encPair T N
private abbrev M := encPair B (encPair B (encPair B (encPair B (encPair B (encPair B (encPair B B))))))
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances

theorem embed_poly : ComputableInPolyTime
    (fun q : (Ports×Nat)×Nat=>embed q.1.1 q.1.2 q.2) (encPair TB N) N := by
  let t := (fst TB N).fst'
  let base := (fst TB N).snd'
  let x := snd TB N
  let high := binary_add' base (binary_sub' x (const 4))
  refine ((beq x (const 0)).ite t.fst' ((beq x (const 1)).ite t.snd'.fst'
    ((beq x (const 2)).ite t.snd'.snd'.fst' ((beq x (const 3)).ite t.snd'.snd'.snd' high)))).of_enc_eq ?_
  intro q
  by_cases h0 : q.2=0
  · simp [embed,h0]
  · by_cases h1 : q.2=1
    · simp [embed,h1]
    · by_cases h2 : q.2=2
      · simp [embed,h2]
      · by_cases h3 : q.2=3 <;> simp [embed,h0,h1,h2,h3]

theorem move_row_poly : ComputableInPolyTime
    (fun q : (Ports×Nat)×Vertices=>moveRow q.1.1 q.1.2 q.2) (encPair TB R) R := by
  let ctx := fst (encPair TB R) L
  let l := snd (encPair TB R) L
  exact mapWithInput (f:=fun (q : (Ports×Nat)×Vertices) (l : Vertex)=>(embed q.1.1 q.1.2 l.1,l.2))
    (snd TB R) ((embed_poly.comp (ctx.fst'.prod l.fst')).prod l.snd')

theorem move_bank_poly : ComputableInPolyTime
    (fun q : (Ports×Nat)×Balances=>moveBank q.1.1 q.1.2 q.2) (encPair TB RS) RS :=
  mapWithInput (f:=fun (q : (Ports×Nat)×Balances) r=>moveRow q.1.1 q.1.2 r)
    (snd TB RS) (move_row_poly.comp ((fst (encPair TB RS) R).fst'.prod (snd (encPair TB RS) R)))

theorem emit_poly : ComputableInPolyTime
    (fun q : (Ports×Nat)×Mask=>emit q.1.1 q.1.2 q.2) (encPair TB M) RS :=
  move_bank_poly.comp ((fst TB M).prod (FourPortTable.canonical_poly.comp (snd TB M)))

#print axioms embed_injective
#print axioms emit_agreement
#print axioms emit_relation
#print axioms emit_row
#print axioms emit_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Transfer
