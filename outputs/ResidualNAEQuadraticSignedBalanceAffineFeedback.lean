import ResidualNAEQuadraticSignedBalanceAffineProjection

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encVertices encBalances)
open Feedback (State OptionModels Models scopeNames pool)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def propose (ns : List Nat) (s : State) : Option State :=
  (AffineProjection.propagateWith ns s).bind (Feedback.round ns)

theorem propose_exact (ns : List Nat) (s : State) (a : Nat→Bool) (cover : names s.2⊆ns) :
    OptionModels (propose ns s) a↔Models s a := by
  have first := AffineProjection.propagate_with_exact ns s a
  cases h : AffineProjection.propagateWith ns s with
  | none => simpa [propose,h,OptionModels] using first
  | some mid =>
    have same : mid.2=s.2 := by
      unfold AffineProjection.propagateWith at h
      dsimp only at h
      split at h
      · exact (congrArg Prod.snd (Option.some.inj h)).symm
      · contradiction
    have support : names mid.2⊆ns := by rw [same]; exact cover
    have second := Feedback.round_exact ns mid a support
    have firstExact : Models mid a↔Models s a := by simpa [h,OptionModels] using first
    simpa [propose,h,OptionModels] using second.trans firstExact

theorem propose_resources (ns : List Nat) (s out : State) (hit : propose ns s=some out)
    (cover : names s.2⊆ns) (base : s.1⊆pool ns) :
    out.1.Nodup ∧ out.1⊆pool ns ∧ names out.2⊆ns ∧
      positions out.2≤positions s.2 ∧ out.2.length ≤ s.2.length := by
  cases h : AffineProjection.propagateWith ns s with
  | none => simp [propose,h] at hit
  | some mid =>
    obtain ⟨pins,same⟩ := AffineProjection.propagate_resources ns s mid h base
    have support : names mid.2⊆ns := by rw [same]; exact cover
    have resources := Feedback.round_resources ns mid out (by simpa [propose,h] using hit) support pins
    simpa only [same] using resources

def measure (ns : List Nat) (s : State) : Nat :=
  (pool ns).length-s.1.dedup.length+positions s.2+s.2.length

/-- A proposed equivalent state is accepted only if the global finite resource
measure decreases. A failed affine system is an exact rejection. -/
def improve (ns : List Nat) (s : State) : Option State :=
  match propose ns s with
  | none => none
  | some out => if measure ns out<measure ns s then some out else some s

theorem improve_exact (ns : List Nat) (s : State) (a : Nat→Bool) (cover : names s.2⊆ns) :
    OptionModels (improve ns s) a↔Models s a := by
  have first := propose_exact ns s a cover
  cases h : propose ns s with
  | none => simpa [improve,h] using first
  | some out =>
    by_cases less : measure ns out<measure ns s
    · simpa [improve,h,less] using first
    · simp [improve,h,less,OptionModels]

theorem improve_change (ns : List Nat) (s out : State) (hit : improve ns s=some out) (changed : out≠s) :
    propose ns s=some out ∧ measure ns out<measure ns s := by
  cases h : propose ns s with
  | none => simp [improve,h] at hit
  | some q =>
    by_cases less : measure ns q<measure ns s
    · have eq : q=out := by simpa [improve,h,less] using hit
      subst out
      exact ⟨rfl,less⟩
    · have eq : s=out := by simpa [improve,h,less] using hit
      exact (changed eq.symm).elim

def tick (ns : List Nat) (s : Option State) : Option State := s.bind (improve ns)

def rank (ns : List Nat) (s : Option State) : Nat :=
  match s with
  | none => 0
  | some q => measure ns q+1

def close (s : State) : Option State := (tick (scopeNames s))^[measure (scopeNames s) s+1] (some s)

theorem tick_decreases (ns : List Nat) (s : Option State) (h : tick ns s≠s) :
    rank ns (tick ns s)<rank ns s := by
  cases s with
  | none => exact (h rfl).elim
  | some s =>
    cases hit : improve ns s with
    | none => simp [tick,hit,rank]
    | some out =>
      have changed : out≠s := by intro eq; exact h (by simp [tick,hit,eq])
      have less := (improve_change ns s out hit changed).2
      simp [tick,hit,rank,less]

theorem close_fixed (s : State) : tick (scopeNames s) (close s)=close s := by
  have stop (ns : List Nat) (q : Option State) (n : Nat) (enough : rank ns q ≤ n) :
      tick ns ((tick ns)^[n] q)=(tick ns)^[n] q := by
    induction n generalizing q with
    | zero =>
      simp only [Function.iterate_zero_apply]
      by_contra changed
      have strict := tick_decreases ns q changed
      omega
    | succ n ih =>
      by_cases same : tick ns q=q
      · rwa [Function.iterate_fixed same]
      · have strict := tick_decreases ns q same
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop (scopeNames s) (some s) _ le_rfl

theorem close_exact (s : State) (a : Nat→Bool) : OptionModels (close s) a↔Models s a := by
  let ns := scopeNames s
  have inv (i : Nat) :
      let q := (tick ns)^[i] (some s)
      (OptionModels q a↔Models s a) ∧
        ∀ out,q=some out → out.1⊆pool ns ∧ names out.2⊆ns := by
    induction i with
    | zero =>
      refine ⟨Iff.rfl,?_⟩
      intro out h
      obtain rfl : s=out := Option.some.inj h
      exact ⟨Feedback.base_scope s,fun _ hx=>List.mem_append_right _ hx⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨exactBefore,cover⟩ := ih
      cases h : (tick ns)^[i] (some s) with
      | none =>
        refine ⟨?_,?_⟩
        · simpa [tick,OptionModels,h] using exactBefore
        · intro out hit
          simp [tick] at hit
      | some mid =>
        obtain ⟨base,support⟩ := cover mid h
        have eq := improve_exact ns mid a support
        refine ⟨?_,?_⟩
        · simpa [tick,h,OptionModels] using eq.trans
            (show Models mid a↔Models s a by simpa [h,OptionModels] using exactBefore)
        · intro out hit
          have answer : improve ns mid=some out := by simpa [tick,h] using hit
          by_cases same : out=mid
          · subst out
            exact ⟨base,support⟩
          · have good := propose_resources ns mid out (improve_change ns mid out answer same).1 support base
            exact ⟨good.2.1,good.2.2.1⟩
  exact (inv _).1

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Ns := encList N
private abbrev S := Feedback.encState
private abbrev O := encOption S
private abbrev X := encPair Ns S

private theorem bind_poly {α β γ : Type}
    (A : α ↪ List Bool) (B : β ↪ List Bool) (G : γ ↪ List Bool)
    {value : α→Option β} {f : α×β→Option γ}
    (hv : ComputableInPolyTime value A (encOption B))
    (hf : ComputableInPolyTime f (encPair A B) (encOption G)) :
    ComputableInPolyTime (fun p=> (value p).bind (fun q=>f (p,q))) A (encOption G) := by
  have out := optionElimWithInput (body:=fun p q=>f (p,q)) hv (const (encOut:=encOption G) none) hf
  refine out.of_enc_eq ?_
  intro p
  cases value p <;> rfl

attribute [local irreducible] AffineProjection.propagateWith Feedback.round in
theorem propose_poly : ComputableInPolyTime (fun p : List Nat×State=>propose p.1 p.2) X O :=
  bind_poly X S S AffineProjection.propagate_with_poly
    (Feedback.round_poly.comp ((fst X S).fst'.prod (snd X S)))

theorem measure_poly : ComputableInPolyTime (fun p : List Nat×State=>measure p.1 p.2) X U := by
  let p := (length_list P).comp (Feedback.pool_poly.comp (fst Ns S))
  let known := (length_list P).comp ((AutarkyProfile.dedup_poly P).comp (snd Ns S).fst')
  let rows := (snd Ns S).snd'
  exact unary_add' (unary_add' (unary_sub' p known) (positions_poly.comp rows))
    ((length_list Ls).comp rows)

attribute [local irreducible] propose in
theorem improve_poly : ComputableInPolyTime (fun p : List Nat×State=>improve p.1 p.2) X O := by
  let old := fst X S
  let new := snd X S
  let before := measure_poly.comp old
  let after := measure_poly.comp (old.fst'.prod new)
  let body := (unary_lt' after before).ite ((optionSome S).comp new) ((optionSome S).comp old.snd')
  have out := optionElimWithInput (body:=fun (p : List Nat×State) q=>
      if measure p.1 q<measure p.1 p.2 then some q else some p.2)
    propose_poly (const (encOut:=O) none)
    (body.of_enc_eq (fun p=>by simp [Function.comp_apply]))
  refine out.of_enc_eq ?_
  intro p
  cases h : propose p.1 p.2 <;> simp only [improve,h,Option.elim_none,Option.elim_some]

attribute [local irreducible] improve in
theorem tick_poly : ComputableInPolyTime (fun p : List Nat×Option State=>tick p.1 p.2) (encPair Ns O) O :=
  bind_poly (encPair Ns O) S S (snd Ns O)
    (improve_poly.comp ((fst (encPair Ns O) S).fst'.prod (snd (encPair Ns O) S)))

theorem reachable (s : State) (i : Nat) {out : State}
    (h : (tick (scopeNames s))^[i] (some s)=some out) :
    out.1⊆pool (scopeNames s) ∧ (Ps out.1).length≤(Ps (Feedback.stock s)).length ∧
      names out.2⊆scopeNames s ∧ positions out.2≤positions s.2 ∧ out.2.length ≤ s.2.length := by
  induction i generalizing out with
  | zero =>
    have eq : s=out := Option.some.inj h
    subst out
    exact ⟨Feedback.base_scope s,list_encoding_le P (List.prefix_append _ _).sublist,
      fun _ hx=>List.mem_append_right _ hx,le_rfl,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases before : (tick (scopeNames s))^[i] (some s) with
    | none => simp [tick,before] at h
    | some mid =>
      obtain ⟨oldBase,oldBits,oldNames,oldPos,oldLen⟩ := ih before
      have hit : improve (scopeNames s) mid=some out := by simpa [tick,before] using h
      by_cases same : out=mid
      · subst out
        exact ⟨oldBase,oldBits,oldNames,oldPos,oldLen⟩
      · obtain ⟨nd,base,names,pos,rows⟩ := propose_resources _ mid out
          (improve_change _ _ _ hit same).1 oldNames oldBase
        exact ⟨base,Feedback.pin_encoding nd (fun _ hx=>List.mem_append_right _ (base hx)),names,
          pos.trans oldPos,rows.trans oldLen⟩

theorem cap_reachable (s : State) (i : Nat) :
    (O ((tick (scopeNames s))^[i] (some s))).length ≤ Feedback.cap s := by
  cases h : (tick (scopeNames s))^[i] (some s) with
  | none => simp [encOption_none,Feedback.cap]
  | some out =>
    obtain ⟨_,base,cover,pos,rows⟩ := reachable s i h
    have size : (Bs out.2).length ≤ 2*positions out.2*(4*(Bs (Feedback.dummy (scopeNames s))).length+5)+out.2.length :=
      system_size (Feedback.dummy (scopeNames s)) out.2 (by rw [Feedback.dummy_names]; exact cover)
    have p : positions out.2≤(S s).length := pos.trans ((positions_size s.2).trans
      (length_le_encPair_right Ps Bs s))
    have r : out.2.length ≤ (S s).length := rows.trans ((length_le_length_encList Ls s.2).trans
      (length_le_encPair_right Ps Bs s))
    have large := Nat.mul_le_mul_right (4*(Bs (Feedback.dummy (scopeNames s))).length+5) (Nat.mul_le_mul_left 2 p)
    rw [encOption_some,List.length_cons,length_encPair]
    change 2*(Ps out.1).length+1+(Bs out.2).length+1≤Feedback.cap s
    change 2*(Ps out.1).length+1+(Bs out.2).length+1 ≤
      2*(Ps (Feedback.stock s)).length+2+2*(S s).length*(4*(Bs (Feedback.dummy (scopeNames s))).length+5)+(S s).length
    omega

theorem close_poly : ComputableInPolyTime close S O := by
  let count := unary_add' (measure_poly.comp (Feedback.scope_poly.prod id')) (const 1)
  exact iterateWith (step:=tick) Feedback.scope_poly count ((optionSome S).comp id') tick_poly
    Feedback.cap_poly (fun s i _=>cap_reachable s i)

#print axioms propose_exact
#print axioms close_exact
#print axioms close_fixed
#print axioms cap_reachable
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.AffineFeedback


