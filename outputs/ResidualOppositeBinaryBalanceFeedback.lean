import ResidualOppositeBinaryBalanceNative

/-! Two checked phase exclusions certify one signed equality. The pending
catalogue removes each learned relation once and shares the entire accumulated
affine frame with the next pass. -/
namespace CanonicalResidual.OppositeBinaryBalance.Feedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 8200
set_option maxHeartbeats 2200000

abbrev Target := Edge × Bool
abbrev Pending := List Target

def parityRow (t : Target) : AffineEquation Nat := ⟨[t.1.1,t.1.2],t.2⟩

def oppositeRow (t : Target) : AffineEquation Nat := parityRow (t.1,!t.2)

def earlier (q : CNF Nat × Nat) : List Nat :=
  q.1.distinctVars.filter fun v => Decidable.decide (q.2 < v)

def targetsFrom (q : CNF Nat × Nat) : Pending :=
  (earlier q).flatMap fun v => [((q.2,v),false),((q.2,v),true)]

def catalogue (f : CNF Nat) : Pending :=
  f.distinctVars.flatMap fun u => targetsFrom (f,u)

def learned (p : CNF Nat × Pending) : Equations :=
  ((catalogue p.1).filter fun t => !p.2.contains t).map parityRow

def queryWith (p : Query × Pending) : Query :=
  (learned (p.1.2,p.2) ++ p.1.1,p.1.2)

def known (p : Equations × Target) : Bool :=
  !XORSAT.solve (oppositeRow p.2 :: p.1)

def excluded (p : Query × Target) : Bool :=
  let uv := p.2.1
  if p.2.2 then
    phaseImpossible p.1 uv false false && phaseImpossible p.1 uv true true
  else
    phaseImpossible p.1 uv false true && phaseImpossible p.1 uv true false

def offer (p : Query × Target) : Bool :=
  if known (p.1.1,p.2) then true else excluded p

def step (q : Query) (pending : Pending) : Pending :=
  let shared := queryWith (q,pending)
  pending.filter fun t => !offer (shared,t)

def close (q : Query) : Pending :=
  let catalog := catalogue q.2
  (step q)^[catalog.length] catalog

abbrev State := Pending × Bool

def advance (q : Query) (state : State) : State :=
  if state.2 then state else
    let next := step q state.1
    (next,next == state.1)

def fastClose (q : Query) : Pending :=
  let catalog := catalogue q.2
  ((advance q)^[catalog.length] (catalog,false)).1

def snapshot (q : Query) : Query := queryWith (q,fastClose q)

theorem parityRow_exact (a : Assignment) (t : Target) :
    (parityRow t).Holds a ↔ ((a t.1.1) ^^ (a t.1.2)) = t.2 := by
  simp [parityRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]

theorem known_sound {F : Equations} {t : Target} {a : Assignment}
    (checked : known (F,t) = true) (model : F.Holds a) : (parityRow t).Holds a := by
  by_contra independent
  have notParity := fun yes => independent ((parityRow_exact a t).mpr yes)
  have opp : (oppositeRow t).Holds a := by
    apply (parityRow_exact a (t.1,!t.2)).mpr
    cases val : (a t.1.1 ^^ a t.1.2) <;> cases b : t.2 <;> simp_all
  have both : AffineSystem.Holds (oppositeRow t :: F) a := by
    intro e member
    rcases List.mem_cons.mp member with rfl | included
    · exact opp
    · exact model e included
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,both⟩
  simp [known,live] at checked

theorem known_exact {F : Equations} {t : Target} :
    known (F,t) = true ↔ ∀ a : Assignment,F.Holds a → (parityRow t).Holds a := by
  refine ⟨fun yes _ base => known_sound yes base,?_⟩
  intro covers
  change (!XORSAT.solve (oppositeRow t :: F)) = true
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp live
  have original := (parityRow_exact a t).mp (covers a (fun e he => model e (List.mem_cons_of_mem _ he)))
  have other : ((a t.1.1) ^^ (a t.1.2)) = !t.2 :=
    (parityRow_exact a (t.1,!t.2)).mp (model _ List.mem_cons_self)
  rw [original] at other
  cases bit : t.2 <;> simp [bit] at other

theorem excluded_sound {q : Query} {t : Target} {a : Assignment}
    (checked : excluded (q,t) = true) (model : AffineUnitPropagation.Holds q a) : (parityRow t).Holds a := by
  apply (parityRow_exact a t).mpr
  cases hu : a t.1.1 <;> cases hv : a t.1.2 <;> cases bit : t.2
  · rfl
  · have first := (Bool.and_eq_true_iff.mp (by simpa [excluded,bit] using checked)).1
    exact (phaseImpossible_sound first model hu hv).elim
  · have first := (Bool.and_eq_true_iff.mp (by simpa [excluded,bit] using checked)).1
    exact (phaseImpossible_sound first model hu hv).elim
  · rfl
  · have second := (Bool.and_eq_true_iff.mp (by simpa [excluded,bit] using checked)).2
    exact (phaseImpossible_sound second model hu hv).elim
  · rfl
  · rfl
  · have second := (Bool.and_eq_true_iff.mp (by simpa [excluded,bit] using checked)).2
    exact (phaseImpossible_sound second model hu hv).elim

theorem offer_sound {q : Query} {t : Target} {a : Assignment}
    (checked : offer (q,t) = true) (model : AffineUnitPropagation.Holds q a) : (parityRow t).Holds a := by
  by_cases old : known (q.1,t) = true
  · exact known_sound old model.1
  · exact excluded_sound (by simpa only [offer,ite_eq_right old] using checked) model

theorem offer_of_excluded {q : Query} {t : Target} (one : excluded (q,t) = true) :
    offer (q,t) = true := by
  simp [offer,one]

theorem catalogue_exact {f : CNF Nat} {t : Target} :
    t ∈ catalogue f ↔ t.1.1 ∈ f.distinctVars ∧ t.1.2 ∈ f.distinctVars ∧ t.1.1 < t.1.2 := by
  rcases t with ⟨⟨u,v⟩,b⟩
  cases b <;> simp [catalogue,targetsFrom,earlier]

theorem learned_exact {f : CNF Nat} {pending : Pending} {r : AffineEquation Nat} :
    r ∈ learned (f,pending) ↔ ∃ t ∈ catalogue f,t ∉ pending ∧ parityRow t = r := by
  have absence (e : Target) : (pending.contains e ≠ true) ↔ e ∉ pending :=
    not_congr List.contains_iff_mem
  simp only [learned,List.mem_map,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,absence,and_assoc]

theorem initial_exact (q : Query) : queryWith (q,catalogue q.2) = q := by
  have start : learned (q.2,catalogue q.2) = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ h => by
    obtain ⟨t,here,missing,_⟩ := learned_exact.mp h
    exact missing here)
  simp [queryWith,start]

theorem step_sublist (q : Query) (pending : Pending) : (step q pending).Sublist pending :=
  List.filter_sublist

theorem iterate_sublist (q : Query) (pending : Pending) (i : Nat) :
    ((step q)^[i] pending).Sublist pending := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step_sublist _ _).trans ih

theorem advance_exact (q : Query) (pool : Pending) (i : Nat) :
    let state := (advance q)^[i] (pool,false)
    state.1 = (step q)^[i] pool ∧ (state.2 = true → step q state.1 = state.1) := by
  induction i with
  | zero => exact ⟨rfl,fun h => by cases h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let state := (advance q)^[i] (pool,false)
    change (advance q state).1 = step q ((step q)^[i] pool) ∧
      ((advance q state).2 = true → step q (advance q state).1 = (advance q state).1)
    have tag : state.1 = (step q)^[i] pool ∧ (state.2 = true → step q state.1 = state.1) := ih
    by_cases done : state.2 = true
    · rw [advance,ite_eq_left done,← tag.1]
      exact ⟨(tag.2 done).symm,fun _ => tag.2 done⟩
    · rw [advance,ite_eq_right done,← tag.1]
      refine ⟨rfl,fun h => ?_⟩
      have eq : step q state.1 = state.1 := beq_iff_eq.mp h
      change step q (step q state.1) = step q state.1
      rw [eq,eq]

theorem fastClose_exact (q : Query) : fastClose q = close q :=
  (advance_exact q (catalogue q.2) (catalogue q.2).length).1

theorem close_fixed (q : Query) : step q (close q) = close q := by
  have drop {pool : Pending} (h : step q pool ≠ pool) : (step q pool).length < pool.length := by
    have sub := step_sublist q pool
    by_contra! eq
    exact h (sub.eq_of_length (Nat.le_antisymm sub.length_le eq))
  have bounded (i : Nat) (pool : Pending) (fuel : pool.length ≤ i) :
      step q ((step q)^[i] pool) = (step q)^[i] pool := by
    induction i generalizing pool with
    | zero =>
      change step q pool = pool
      by_contra h
      have less := drop h
      omega
    | succ i ih =>
      by_cases stable : step q pool = pool
      · simpa only [Function.iterate_fixed stable] using stable
      · rw [Function.iterate_succ_apply]
        exact ih (step q pool) (by have less := drop stable; omega)
  exact bounded _ _ le_rfl

theorem snapshot_contains_final {q : Query} {t : Target} (live : t ∈ catalogue q.2)
    (checked : offer (snapshot q,t) = true) : parityRow t ∈ (snapshot q).1 := by
  have stable : step q (fastClose q) = fastClose q := by rw [fastClose_exact,close_fixed]
  change parityRow t ∈ learned (q.2,fastClose q) ++ q.1
  apply List.mem_append_left _
  refine learned_exact.mpr ⟨t,live,?_,rfl⟩
  intro pending
  have kept : t ∈ step q (fastClose q) := stable.symm ▸ pending
  have no := (List.mem_filter.mp kept).2
  change (!offer (snapshot q,t)) = true at no
  rw [checked] at no
  contradiction

theorem snapshot_contains_initial {q : Query} {t : Target} (live : t ∈ catalogue q.2)
    (checked : offer (q,t) = true) : parityRow t ∈ (snapshot q).1 := by
  have nonempty : 0 < (catalogue q.2).length :=
    List.length_pos_iff.mpr (fun h => by rw [h] at live; exact List.not_mem_nil live)
  have rest := iterate_sublist q (step q (catalogue q.2)) ((catalogue q.2).length - 1)
  have contained : (close q).Sublist (step q (catalogue q.2)) := by
    change ((step q)^[(catalogue q.2).length] (catalogue q.2)).Sublist _
    have succ : (catalogue q.2).length = (catalogue q.2).length - 1 + 1 := by omega
    conv_lhs => rw [succ,Function.iterate_succ_apply]
    exact rest
  change parityRow t ∈ learned (q.2,fastClose q) ++ q.1
  rw [fastClose_exact]
  apply List.mem_append_left _
  refine learned_exact.mpr ⟨t,live,?_,rfl⟩
  intro remaining
  have captured := (List.mem_filter.mp (contained.subset remaining)).2
  rw [initial_exact q,checked] at captured
  contradiction

theorem step_exact (q : Query) (pending : Pending) (a : Assignment) :
    AffineUnitPropagation.Holds (queryWith (q,step q pending)) a ↔
      AffineUnitPropagation.Holds (queryWith (q,pending)) a := by
  constructor
  · intro new
    have parts := (holds_append ..).mp new.1
    refine ⟨(holds_append ..).mpr ⟨?_,parts.2⟩,new.2⟩
    intro e h
    obtain ⟨t,live,absent,rfl⟩ := learned_exact.mp h
    have stillAbsent : t ∉ step q pending := fun pendingNow => absent ((step_sublist q pending).subset pendingNow)
    exact parts.1 _ (learned_exact.mpr ⟨t,live,stillAbsent,rfl⟩)
  · intro old
    have parts := (holds_append ..).mp old.1
    refine ⟨(holds_append ..).mpr ⟨?_,parts.2⟩,old.2⟩
    intro e member
    obtain ⟨t,live,absent,rfl⟩ := learned_exact.mp member
    by_cases was : t ∈ pending
    · have went : offer (queryWith (q,pending),t) = true := by
        by_contra no
        exact absent (List.mem_filter.mpr ⟨was,by simp [Bool.eq_false_iff.mpr no]⟩)
      exact offer_sound went old
    · exact parts.1 _ (learned_exact.mpr ⟨t,live,was,rfl⟩)

theorem snapshot_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (snapshot q) a ↔ AffineUnitPropagation.Holds q a := by
  have proof (i : Nat) :
      AffineUnitPropagation.Holds (queryWith (q,(step q)^[i] (catalogue q.2))) a ↔
        AffineUnitPropagation.Holds q a := by
    induction i with
    | zero => change AffineUnitPropagation.Holds (queryWith (q,catalogue q.2)) a ↔ _; rw [initial_exact]
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  rw [snapshot,fastClose_exact]
  exact proof _

end CanonicalResidual.OppositeBinaryBalance.Feedback
