import ResidualNAEQuadraticSignedBalanceAffineFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.GenericFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Feedback (State Models OptionModels scopeNames pool)
open AffineFeedback (measure measure_poly)
open Constraint (encVertices encBalances)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Rule := List Nat→State→Option State

/-- A reusable rule contract. Rejection and transformation are model exact;
successful transformations stay inside the original variable and pin pool. -/
structure Good (run : Rule) : Prop where
  exactModels : ∀ ns s a, names s.2⊆ns → (OptionModels (run ns s) a↔Models s a)
  resources : ∀ ns s out,run ns s=some out→names s.2⊆ns→s.1⊆pool ns→
    out.1.Nodup ∧ out.1⊆pool ns ∧ names out.2⊆ns ∧
      positions out.2≤positions s.2 ∧ out.2.length ≤ s.2.length

def improve (run : Rule) (ns : List Nat) (s : State) : Option State :=
  match run ns s with
  | none => none
  | some out => if measure ns out<measure ns s then some out else some s

theorem improve_exact {run : Rule} (good : Good run) (ns : List Nat) (s : State) (a : Nat→Bool)
    (cover : names s.2⊆ns) :
    OptionModels (improve run ns s) a↔Models s a := by
  have first := good.exactModels ns s a cover
  cases h : run ns s with
  | none => simpa [improve,h] using first
  | some out =>
    by_cases less : measure ns out<measure ns s
    · simpa [improve,h,less] using first
    · simp [improve,h,less,OptionModels]

theorem improve_change (run : Rule) (ns : List Nat) (s out : State)
    (hit : improve run ns s=some out) (changed : out≠s) :
    run ns s=some out ∧ measure ns out<measure ns s := by
  cases h : run ns s with
  | none => simp [improve,h] at hit
  | some q =>
    by_cases less : measure ns q<measure ns s
    · have eq : q=out := by simpa [improve,h,less] using hit
      subst out
      exact ⟨rfl,less⟩
    · have eq : s=out := by simpa [improve,h,less] using hit
      exact (changed eq.symm).elim

def tick (run : Rule) (ns : List Nat) (s : Option State) : Option State := s.bind (improve run ns)

def close (run : Rule) (s : State) : Option State :=
  (tick run (scopeNames s))^[measure (scopeNames s) s+1] (some s)

theorem tick_decreases (run : Rule) (ns : List Nat) (s : Option State) (h : tick run ns s≠s) :
    AffineFeedback.rank ns (tick run ns s)<AffineFeedback.rank ns s := by
  cases s with
  | none => exact (h rfl).elim
  | some s =>
    cases hit : improve run ns s with
    | none => simp [tick,hit,AffineFeedback.rank]
    | some out =>
      have changed : out≠s := by intro eq; exact h (by simp [tick,hit,eq])
      have less := (improve_change run ns s out hit changed).2
      simp [tick,hit,AffineFeedback.rank,less]

theorem close_fixed (run : Rule) (s : State) : tick run (scopeNames s) (close run s)=close run s := by
  have stop (ns : List Nat) (q : Option State) (n : Nat) (enough : AffineFeedback.rank ns q ≤ n) :
      tick run ns ((tick run ns)^[n] q)=(tick run ns)^[n] q := by
    induction n generalizing q with
    | zero =>
      simp only [Function.iterate_zero_apply]
      by_contra changed
      have strict := tick_decreases run ns q changed
      omega
    | succ n ih =>
      by_cases same : tick run ns q=q
      · rwa [Function.iterate_fixed same]
      · have strict := tick_decreases run ns q same
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop (scopeNames s) (some s) _ le_rfl

theorem close_exact {run : Rule} (good : Good run) (s : State) (a : Nat→Bool) :
    OptionModels (close run s) a↔Models s a := by
  let ns := scopeNames s
  have inv (i : Nat) :
      let q := (tick run ns)^[i] (some s)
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
      cases h : (tick run ns)^[i] (some s) with
      | none =>
        refine ⟨?_,?_⟩
        · simpa [tick,OptionModels,h] using exactBefore
        · intro out hit
          simp [tick] at hit
      | some mid =>
        obtain ⟨base,support⟩ := cover mid h
        have eq := improve_exact good ns mid a support
        refine ⟨?_,?_⟩
        · simpa [tick,h,OptionModels] using eq.trans
            (show Models mid a↔Models s a by simpa [h,OptionModels] using exactBefore)
        · intro out hit
          have answer : improve run ns mid=some out := by simpa [tick,h] using hit
          by_cases same : out=mid
          · subst out
            exact ⟨base,support⟩
          · have outGood := good.resources ns mid out (improve_change run ns mid out answer same).1 support base
            exact ⟨outGood.2.1,outGood.2.2.1⟩
  exact (inv _).1

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ls := encVertices
private abbrev Bs := encBalances
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Ns := encList N
private abbrev S := Feedback.encState
private abbrev O := encOption S
private abbrev X := encPair Ns S

theorem bind_poly {α β γ : Type}
    (A : α ↪ List Bool) (B : β ↪ List Bool) (G : γ ↪ List Bool)
    {value : α→Option β} {f : α×β→Option γ}
    (hv : ComputableInPolyTime value A (encOption B))
    (hf : ComputableInPolyTime f (encPair A B) (encOption G)) :
    ComputableInPolyTime (fun p=> (value p).bind (fun q=>f (p,q))) A (encOption G) := by
  have out := optionElimWithInput (body:=fun p q=>f (p,q)) hv (const (encOut:=encOption G) none) hf
  refine out.of_enc_eq ?_
  intro p
  cases value p <;> rfl

theorem improve_poly {run : Rule}
    (native : ComputableInPolyTime (fun p : List Nat×State=>run p.1 p.2) X O) :
    ComputableInPolyTime (fun p : List Nat×State=>improve run p.1 p.2) X O := by
  let old := fst X S
  let new := snd X S
  let before := measure_poly.comp old
  let after := measure_poly.comp (old.fst'.prod new)
  let body := (unary_lt' after before).ite ((optionSome S).comp new) ((optionSome S).comp old.snd')
  have out := optionElimWithInput (body:=fun (p : List Nat×State) q=>
      if measure p.1 q<measure p.1 p.2 then some q else some p.2)
    native (const (encOut:=O) none)
    (body.of_enc_eq (fun p=>by simp [Function.comp_apply]))
  refine out.of_enc_eq ?_
  intro p
  cases h : run p.1 p.2 <;> simp only [improve,h,Option.elim_none,Option.elim_some]

attribute [local irreducible] improve in
theorem tick_poly {run : Rule}
    (native : ComputableInPolyTime (fun p : List Nat×State=>run p.1 p.2) X O) :
    ComputableInPolyTime (fun p : List Nat×Option State=>tick run p.1 p.2) (encPair Ns O) O :=
  bind_poly (encPair Ns O) S S (snd Ns O)
    ((improve_poly native).comp ((fst (encPair Ns O) S).fst'.prod (snd (encPair Ns O) S)))

theorem reachable {run : Rule} (good : Good run) (s : State) (i : Nat) {out : State}
    (h : (tick run (scopeNames s))^[i] (some s)=some out) :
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
    cases before : (tick run (scopeNames s))^[i] (some s) with
    | none => simp [tick,before] at h
    | some mid =>
      obtain ⟨oldBase,oldBits,oldNames,oldPos,oldLen⟩ := ih before
      have hit : improve run (scopeNames s) mid=some out := by simpa [tick,before] using h
      by_cases same : out=mid
      · subst out
        exact ⟨oldBase,oldBits,oldNames,oldPos,oldLen⟩
      · obtain ⟨nd,base,names,pos,rows⟩ := good.resources _ mid out
          (improve_change run _ _ _ hit same).1 oldNames oldBase
        exact ⟨base,Feedback.pin_encoding nd (fun _ hx=>List.mem_append_right _ (base hx)),names,
          pos.trans oldPos,rows.trans oldLen⟩

theorem cap_reachable {run : Rule} (good : Good run) (s : State) (i : Nat) :
    (O ((tick run (scopeNames s))^[i] (some s))).length ≤ Feedback.cap s := by
  cases h : (tick run (scopeNames s))^[i] (some s) with
  | none => simp [encOption_none,Feedback.cap]
  | some out =>
    obtain ⟨_,base,cover,pos,rows⟩ := reachable good s i h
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

theorem close_poly {run : Rule} (good : Good run)
    (native : ComputableInPolyTime (fun p : List Nat×State=>run p.1 p.2) X O) :
    ComputableInPolyTime (close run) S O := by
  let count := unary_add' (measure_poly.comp (Feedback.scope_poly.prod id')) (const 1)
  exact iterateWith (step:=tick run) Feedback.scope_poly count ((optionSome S).comp id') (tick_poly native)
    Feedback.cap_poly (fun s i _=>cap_reachable good s i)

#print axioms close_fixed
#print axioms close_exact
#print axioms cap_reachable
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.GenericFeedback

