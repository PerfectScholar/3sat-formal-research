import ResidualHornSharedProductFactoredTransversalGeometry
import ResidualAffineCoverGroupedSaturation

/-! A grouped cover over independent odd triples can kill a side precisely
    when one selector is incompatible with every selector of another triple. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverGrouped (ProperSide Enclosed RawCover)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)
open AffineClauseVolume (deny)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank
  (sums sums_represent xorRow value_zero)

set_option maxRecDepth 20000
set_option maxHeartbeats 4800000

abbrev Graph := List (Nat × Nat)

def query (f : CNF Nat) (g : Graph) : Query :=
  (board f,g.map fun p => deny (edge p.1 p.2))

def Shaped (f : CNF Nat) (g : Graph) : Prop :=
  ∀ p ∈ g, p.1 ≠ p.2 ∧ p.1/3 < f.length+1 ∧ p.2/3 < f.length+1

def Adj (g : Graph) (u v : Nat) : Prop := (u,v) ∈ g ∨ (v,u) ∈ g

def Fan (f : CNF Nat) (g : Graph) (u : Nat) : Prop :=
  ∃ i < f.length+1, i ≠ u/3 ∧ ∀ j < 3, Adj g u (slot i j)

theorem slot_block (i : Nat) {j : Nat} (hj : j < 3) : slot i j/3 = i := by
  dsimp [slot]
  omega

private theorem slot_position (i : Nat) {j : Nat} (hj : j < 3) : slot i j%3 = j := by
  dsimp [slot]
  omega

private theorem slot_decode (v : Nat) : slot (v/3) (v%3) = v := by
  dsimp [slot]
  omega

theorem deny_edge (a : Assignment) (u v : Nat) :
    (deny (edge u v)).Holds a ↔ a u = true ∧ a v = true := by
  rw [AffineClauseVolume.deny_exact]
  cases hu : a u <;> cases hv : a v <;> simp [edge,Clause.eval_cons,Literal.eval,hu,hv]

theorem query_pair_stopped {f : CNF Nat} {g : Graph} (shape : Shaped f g) :
    AffineCoverPairClosure.Stopped (query f g) := by
  let q := query f g
  have common (d : Equations) (used : d ∈ q.2) : d.Holds (fun _ => true) := by
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp used
    exact (deny_edge ..).mpr ⟨rfl,rfl⟩
  have large (d : Equations) (used : d ∈ q.2) : 1 < AffineCoverGuard.Restriction.rank q.1 d := by
    obtain ⟨⟨u,v⟩,edgeUsed,rfl⟩ := List.mem_map.mp used
    rw [show q.1 = board f from rfl,denial_rank_two f (shape _ edgeUsed).1]
    decide
  have base : q.1.Holds (fun _ => true) := one_affine f
  apply (AffineCoverPairClosure.stopped_iff_pairStable q).mpr
  refine ⟨fun d hd => ⟨_,(holds_append ..).mpr ⟨common d hd,base⟩⟩,
    fun d hd _ => large d hd,?_⟩
  rintro c hc d hd cl dl ⟨e,union⟩
  exact (AffineCoverGuard.Restriction.stable_union_ranks cl dl (large c hc) (large d hd) union).2.2.1
    ⟨_,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨common c hc,common d hd⟩,base⟩⟩

private theorem board_reads {f : CNF Nat} {a : Assignment} (on : (board f).Holds a)
    {i : Nat} (live : i < f.length+1) :
    (a (slot i 0) ^^ (a (slot i 1) ^^ a (slot i 2))) = true :=
  (row_exact ..).mp (on (row i) (List.mem_map_of_mem (List.mem_range.mpr live)))

private def flipTwo (x y : Nat) : Assignment := fun v => decide (v ≠ x ∧ v ≠ y)

/-! The all-true affine model can be varied in one triple while protecting any
    edge that fixes at most one other position in that triple. -/
private theorem flip_two_affine (f : CNF Nat) {x y : Nat}
    (apart : x ≠ y) (same : x/3 = y/3) : (board f).Holds (flipTwo x y) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  apply (row_exact ..).mpr
  by_cases hi : i = x/3
  · have cx : x = slot i 0 ∨ x = slot i 1 ∨ x = slot i 2 := by simp only [slot]; omega
    have cy : y = slot i 0 ∨ y = slot i 1 ∨ y = slot i 2 := by simp only [slot]; omega
    rcases cx with cx | cx | cx <;> rcases cy with cy | cy | cy <;>
      simp [flipTwo,cx,cy,slot] at apart ⊢
  · have avoids (j : Nat) (hj : j < 3) : flipTwo x y (slot i j) = true := by
      have part := slot_block i hj
      exact decide_eq_true ⟨fun e => hi (e ▸ part.symm),fun e => hi ((e ▸ part.symm).trans same.symm)⟩
    rw [avoids 0 (by decide),avoids 1 (by decide),avoids 2 (by decide)]
    rfl

private theorem pick_partner {x l r : Nat}
    (notBoth : ¬ (l/3 = x/3 ∧ r/3 = x/3)) :
    ∃ y, y/3 = x/3 ∧ y ≠ x ∧ y ≠ l ∧ y ≠ r := by
  let i := x/3
  have three (j : Nat) (small : j < 3) : slot i j / 3 = i := slot_block i small
  have unavailable (j : Nat) (hj : j < 3)
      (no : ¬ (slot i j ≠ x ∧ slot i j ≠ l ∧ slot i j ≠ r)) :
      slot i j = x ∨ slot i j = l ∨ slot i j = r := by tauto
  by_contra no
  have pick (j : Nat) (hj : j < 3) :
      slot i j = x ∨ slot i j = l ∨ slot i j = r :=
    unavailable j hj (fun h => no ⟨slot i j,three j hj,h⟩)
  have h0 := pick 0 (by decide)
  have h1 := pick 1 (by decide)
  have h2 := pick 2 (by decide)
  have no' : ¬ (l/3 = i ∧ r/3 = i) := notBoth
  simp only [slot] at h0 h1 h2
  omega

private theorem enclosed_pin {f : CNF Nat} {l r x : Nat}
    (enc : Enclosed (board f) (pin (x,true)) (deny (edge l r))) :
    l = x ∨ r = x ∨ (l/3 = x/3 ∧ r/3 = x/3) := by
  by_contra! miss
  obtain ⟨y,same,yx,yl,yr⟩ := pick_partner (x := x) (fun h => miss.2.2 h.1 h.2)
  have a := flip_two_affine f (Ne.symm yx) same.symm
  have on : (deny (edge l r)).Holds (flipTwo x y) := (deny_edge ..).mpr
    ⟨decide_eq_true ⟨miss.1,Ne.symm yl⟩,decide_eq_true ⟨miss.2.1,Ne.symm yr⟩⟩
  have read := (AffineClauseVolume.pin_holds _ _).mp (enc _ a on)
  simp [flipTwo] at read

def equalSide (x y : Nat) : Eqn := ⟨[x,y],false⟩

theorem equal_side_exact (x y : Nat) (a : Assignment) :
    (equalSide x y).Holds a ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;>
    simp [equalSide,AffineEquation.Holds,hx,hy,Bool.add_eq_xor]

private theorem equal_side_forces_endpoint {f : CNF Nat} {l r x y : Nat}
    (blocks : x/3 ≠ y/3)
    (enc : Enclosed (board f) (equalSide x y) (deny (edge l r))) : l = x ∨ r = x := by
  have incident {u v : Nat} (separate : u/3 ≠ v/3)
      (entails : Enclosed (board f) (equalSide u v) (deny (edge l r))) :
      l = u ∨ r = u ∨ (l/3 = u/3 ∧ r/3 = u/3) := by
    by_contra! miss
    obtain ⟨w,same,wu,wl,wr⟩ := pick_partner (x := u) (fun h => miss.2.2 h.1 h.2)
    have a := flip_two_affine f (Ne.symm wu) same.symm
    have on : (deny (edge l r)).Holds (flipTwo u w) := (deny_edge ..).mpr
      ⟨decide_eq_true ⟨miss.1,Ne.symm wl⟩,decide_eq_true ⟨miss.2.1,Ne.symm wr⟩⟩
    have read := (equal_side_exact ..).mp (entails _ a on)
    have vu : v ≠ u := fun h => separate (congrArg (· / 3) h.symm)
    have vw : v ≠ w := fun h => separate (same.symm.trans (congrArg (· / 3) h.symm))
    simp [flipTwo,vu,vw] at read
  have first := incident blocks enc
  have second := incident blocks.symm (fun a ha hd =>
    (equal_side_exact ..).mpr ((equal_side_exact ..).mp (enc a ha hd)).symm)
  rcases first with first | first | ⟨left,right⟩
  · exact .inl first
  · exact .inr first
  · rcases second with e | e | ⟨e,_⟩
    · exact (blocks (left.symm.trans (congrArg (· / 3) e))).elim
    · exact (blocks (right.symm.trans (congrArg (· / 3) e))).elim
    · exact (blocks (left.symm.trans e)).elim

theorem cross_side_uncovered {f : CNF Nat} {g : Graph} {x y : Nat} (blocks : x/3 ≠ y/3) :
    ¬ RawCover (query f g) (equalSide x y) := by
  intro cover
  have different : x ≠ y := fun h => blocks (congrArg (· / 3) h)
  obtain ⟨a,on,ax,ay⟩ := pair_realizable f different false false
  have side := (equal_side_exact ..).mpr (ax.trans ay.symm)
  obtain ⟨d,used,_,_,enc,h⟩ := cover a on side
  obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp used
  have both := (deny_edge ..).mp h
  rcases equal_side_forces_endpoint blocks enc with e | e
  · exact Bool.false_ne_true (ax.symm.trans (e ▸ both.1))
  · exact Bool.false_ne_true (ax.symm.trans (e ▸ both.2))

private def singleton (p : Nat → Nat) : Assignment := fun v => decide (v%3 = p (v/3))

private theorem singleton_row (p : Nat → Nat) {i : Nat} (small : p i < 3) :
    (row i).Holds (singleton p) := by
  have pick : p i = 0 ∨ p i = 1 ∨ p i = 2 := by omega
  apply (row_exact ..).mpr
  have read (j : Nat) (hj : j < 3) : singleton p (slot i j) = decide (j = p i) := by
    simp only [singleton,slot_block i hj,slot_position i hj]
  rw [read 0 (by decide),read 1 (by decide),read 2 (by decide)]
  rcases pick with h | h | h <;> simp [h]

theorem pin_cover_iff_fan {f : CNF Nat} {g : Graph} (shape : Shaped f g) (x : Nat) :
    RawCover (query f g) (pin (x,true)) ↔ Fan f g x := by
  classical
  constructor
  · intro cover
    by_contra noFan
    have oneAllowed (i : Nat) (live : i < f.length+1) (other : i ≠ x/3) :
        ∃ j < 3, ¬ Adj g x (slot i j) := by
      by_contra! all
      exact noFan ⟨i,live,other,all⟩
    let p (i : Nat) := if h : i < f.length+1 ∧ i ≠ x/3 then
      (oneAllowed i h.1 h.2).choose else x%3
    let a := singleton p
    have on : (board f).Holds a := by
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      apply singleton_row
      unfold p
      split
      · rename_i h
        exact (oneAllowed i h.1 h.2).choose_spec.1
      · omega
    have ax : a x = true := by simp [a,singleton,p]
    obtain ⟨d,used,_,_,enc,h⟩ := cover a on ((AffineClauseVolume.pin_holds ..).mpr ax)
    obtain ⟨⟨l,r⟩,edgeUsed,rfl⟩ := List.mem_map.mp used
    obtain ⟨diff,left,right⟩ := shape (l,r) edgeUsed
    obtain ⟨al,ar⟩ := (deny_edge ..).mp h
    have lr : l/3 ≠ r/3 := by
      change decide (l%3 = p (l/3)) = true at al
      change decide (r%3 = p (r/3)) = true at ar
      have h₁ := of_decide_eq_true al
      have h₂ := of_decide_eq_true ar
      intro eq
      rw [eq] at h₁
      exact diff (by omega)
    have noEdge (v : Nat) (live : v/3 < f.length+1) (other : v/3 ≠ x/3)
        (read : a v = true) : ¬ Adj g x v := by
      let proof : v/3 < f.length+1 ∧ v/3 ≠ x/3 := ⟨live,other⟩
      have chosen : v%3 = (oneAllowed (v/3) live other).choose := by
        have seen : v%3 = p (v/3) := of_decide_eq_true read
        rw [show p (v/3) = (oneAllowed (v/3) live other).choose from dite_eq_left proof] at seen
        exact seen
      have absent := (oneAllowed (v/3) live other).choose_spec.2
      rwa [← chosen,slot_decode] at absent
    rcases enclosed_pin enc with e | e | ⟨e,h'⟩
    · change l = x at e
      subst l
      exact noEdge r right lr.symm ar (.inl edgeUsed)
    · change r = x at e
      subst r
      exact noEdge l left lr al (.inr edgeUsed)
    · exact lr (e.trans h'.symm)
  · rintro ⟨i,live,other,adj⟩ a on side
    have ax := (AffineClauseVolume.pin_holds ..).mp side
    have existsJ : ∃ j < 3, a (slot i j) = true := by
      have odd := board_reads on live
      cases h0 : a (slot i 0)
      · cases h1 : a (slot i 1)
        · exact ⟨2,by decide,by simpa [h0,h1] using odd⟩
        · exact ⟨1,by decide,h1⟩
      · exact ⟨0,by decide,h0⟩
    obtain ⟨j,hj,aj⟩ := existsJ
    let y := slot i j
    have distinct : x ≠ y := by intro e; exact other ((slot_block i hj).symm.trans (congrArg (· / 3) e.symm))
    have make (l r : Nat) (used : (l,r) ∈ g) (neq : l ≠ r) (readL : a l = true) (readR : a r = true)
        (included : Enclosed (board f) (pin (x,true)) (deny (edge l r))) :
        ∃ d ∈ (query f g).2, XORSAT.Satisfiable (d ++ (query f g).1) ∧
          AffineCoverGuard.Restriction.rank (query f g).1 d = 2 ∧
          Enclosed (query f g).1 (pin (x,true)) d ∧ d.Holds a := by
      have hit := (deny_edge ..).mpr ⟨readL,readR⟩
      exact ⟨_,List.mem_map_of_mem used,⟨a,(holds_append ..).mpr ⟨hit,on⟩⟩,
        denial_rank_two f neq,included,hit⟩
    rcases adj j hj with h | h
    · exact make x y h distinct ax aj (fun w _ d =>
        (AffineClauseVolume.pin_holds ..).mpr ((deny_edge ..).mp d).1)
    · exact make y x h distinct.symm aj ax (fun w _ d =>
        (AffineClauseVolume.pin_holds ..).mpr ((deny_edge ..).mp d).2)

private theorem cover_congr {q : Query} {e r : Eqn}
    (same : ∀ a : Assignment,q.1.Holds a → (e.Holds a ↔ r.Holds a)) :
    RawCover q e ↔ RawCover q r := by
  constructor
  · intro cover a on hr
    obtain ⟨d,used,live,two,enc,h⟩ := cover a on ((same a on).mpr hr)
    exact ⟨d,used,live,two,fun w hw hit => (same w hw).mp (enc w hw hit),h⟩
  · intro cover a on he
    obtain ⟨d,used,live,two,enc,h⟩ := cover a on ((same a on).mp he)
    exact ⟨d,used,live,two,fun w hw hit => (same w hw).mpr (enc w hw hit),h⟩

private theorem same_block_equal {f : CNF Nat} {x y : Nat}
    (live : x/3 < f.length+1) (same : x/3 = y/3) (apart : x ≠ y) :
    ∃ z, ∀ a : Assignment,(board f).Holds a →
      ((equalSide x y).Holds a ↔ (pin (z,true)).Holds a) := by
  let i := x/3
  have posx : x = slot i (x%3) := (slot_decode x).symm
  have posy : y = slot i (y%3) := by rw [show i = y/3 from same,slot_decode]
  have diff : x%3 ≠ y%3 := fun equal => apart (posx.trans ((congrArg (slot i) equal).trans posy.symm))
  have pair : (x%3 = 0 ∧ y%3 = 1) ∨ (x%3 = 1 ∧ y%3 = 0) ∨
      (x%3 = 0 ∧ y%3 = 2) ∨ (x%3 = 2 ∧ y%3 = 0) ∨
      (x%3 = 1 ∧ y%3 = 2) ∨ (x%3 = 2 ∧ y%3 = 1) := by omega
  have three (a : Assignment) (on : (board f).Holds a) :
      (a (slot i 0) = a (slot i 1) ↔ a (slot i 2) = true) ∧
      (a (slot i 0) = a (slot i 2) ↔ a (slot i 1) = true) ∧
      (a (slot i 1) = a (slot i 2) ↔ a (slot i 0) = true) := by
    have law : (a (slot i 0) ^^ (a (slot i 1) ^^ a (slot i 2))) = true := board_reads on live
    cases h0 : a (slot i 0) <;> cases h1 : a (slot i 1) <;> cases h2 : a (slot i 2) <;>
      simp [h0,h1,h2] at law ⊢
  rcases pair with h | h | h | h | h | h <;>
    rw [h.1] at posx <;> rw [h.2] at posy
  · refine ⟨slot i 2,fun a on => ?_⟩
    rw [equal_side_exact,AffineClauseVolume.pin_holds,posx,posy]
    exact (three a on).1
  · refine ⟨slot i 2,fun a on => ?_⟩
    rw [equal_side_exact,AffineClauseVolume.pin_holds,posx,posy,eq_comm]
    exact (three a on).1
  · refine ⟨slot i 1,fun a on => ?_⟩
    rw [equal_side_exact,AffineClauseVolume.pin_holds,posx,posy]
    exact (three a on).2.1
  · refine ⟨slot i 1,fun a on => ?_⟩
    rw [equal_side_exact,AffineClauseVolume.pin_holds,posx,posy,eq_comm]
    exact (three a on).2.1
  · refine ⟨slot i 0,fun a on => ?_⟩
    rw [equal_side_exact,AffineClauseVolume.pin_holds,posx,posy]
    exact (three a on).2.2
  · refine ⟨slot i 0,fun a on => ?_⟩
    rw [equal_side_exact,AffineClauseVolume.pin_holds,posx,posy,eq_comm]
    exact (three a on).2.2

theorem covered_side_is_fan {f : CNF Nat} {g : Graph} (shape : Shaped f g) {e : Eqn}
    (proper : ProperSide (board f) e) (cover : RawCover (query f g) e) :
    ∃ x, Fan f g x ∧ ∀ a : Assignment,(board f).Holds a →
      (e.Holds a ↔ (pin (x,true)).Holds a) := by
  obtain ⟨a,on⟩ := proper.1
  have on' : AffineSystem.Holds ([e] ++ board f) a := on
  obtain ⟨side,base⟩ := (holds_append ..).mp on'
  obtain ⟨d,used,live,_,enc,_⟩ := cover a base (side e List.mem_cons_self)
  obtain ⟨⟨l,r⟩,hit,rfl⟩ := List.mem_map.mp used
  obtain ⟨eq,sum,rep⟩ := sums_represent live enc
  have same (w : Assignment) (hw : (board f).Holds w) : e.Holds w ↔ eq.Holds w := by
    rw [← value_zero e w,← value_zero eq w,rep w hw]
  have casesEq : eq = (⟨[],false⟩ : Eqn) ∨ eq = pin (r,true) ∨
      eq = pin (l,true) ∨ eq = equalSide l r := by
    simpa [query,deny,edge,AffineClauseVolume.opposite,pin,equalSide,sums,xorRow,Bool.add_eq_xor] using sum
  have ready (x : Nat) (good : ∀ w : Assignment,(board f).Holds w →
      (e.Holds w ↔ (pin (x,true)).Holds w)) :
      ∃ x, Fan f g x ∧ ∀ w : Assignment,(board f).Holds w →
        (e.Holds w ↔ (pin (x,true)).Holds w) :=
    ⟨x,(pin_cover_iff_fan shape x).mp ((cover_congr good).mp cover),good⟩
  rcases casesEq with rfl | rfl | rfl | rfl
  · exact (proper.2 (fun w hw => (same w hw).mpr rfl)).elim
  · exact ready r same
  · exact ready l same
  · obtain ⟨distinct,left,_⟩ := shape (l,r) hit
    by_cases blocks : l/3 = r/3
    · obtain ⟨z,law⟩ := same_block_equal left blocks distinct
      exact ready z (fun w hw => (same w hw).trans (law w hw))
    · exact (cross_side_uncovered blocks ((cover_congr same).mp cover)).elim

theorem fan_side_proper (f : CNF Nat) (x : Nat) : ProperSide (board f) (pin (x,true)) := by
  refine ⟨⟨fun _ => true,(holds_append [pin (x,true)] (board f) _).mpr
    ⟨fun r hr => by obtain rfl := List.mem_singleton.mp hr; rfl,one_affine f⟩⟩,?_⟩
  intro forced
  obtain ⟨a,on,off,_⟩ := pair_realizable f (Nat.ne_of_lt (Nat.lt_succ_self x)) false false
  exact Bool.false_ne_true (off.symm.trans ((AffineClauseVolume.pin_holds ..).mp (forced a on)))

theorem no_grouped_offer_iff {f : CNF Nat} {g : Graph} (shape : Shaped f g) :
    AffineCoverGrouped.Saturation.offer (query f g) = none ↔ ∀ x, ¬ Fan f g x := by
  rw [AffineCoverGrouped.Saturation.offer_none]
  constructor
  · intro no x fan
    exact no (pin (x,true)) (fan_side_proper f x) ((pin_cover_iff_fan shape x).mpr fan)
  · intro no e proper cover
    obtain ⟨x,fan,_⟩ := covered_side_is_fan shape proper cover
    exact no x fan

theorem grouped_stopped_iff {f : CNF Nat} {g : Graph} (shape : Shaped f g) :
    AffineCoverGrouped.Saturation.Stopped (query f g) ↔ ∀ x, ¬ Fan f g x :=
  ⟨fun h => (no_grouped_offer_iff shape).mp h.2,
    fun no => ⟨query_pair_stopped shape,(no_grouped_offer_iff shape).mpr no⟩⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Fans
