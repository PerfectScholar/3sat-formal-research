import ResidualNAEQuadraticAlternatingMass
import ResidualNAEQuadraticEnergyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Alternating

open Cslib.Complexity Turing.MultiTapeTM
open Budget (mass edgeMass rounds)
open Iteration (fuel tick advance live_hit live_nodup)

set_option maxHeartbeats 1900000

def potential (e : Energy) : Nat := e.2.length + 8*fuel e

theorem advance_pays_rows {e r : Energy} {cs : Centres} (h : advance e = some (cs,r)) :
    potential r ≤ potential e := by
  obtain ⟨chosen,ts,valid,packed⟩ := Iteration.advance_data h
  obtain ⟨ready,_,aggregate⟩ := Iteration.reduced_data valid
  have unique : cs.Nodup := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).1
  have disjoint : Disjoint (liveNames r.2).toFinset cs.toFinset := by
    apply Finset.disjoint_left.mpr
    intro v hv hc
    exact (Iteration.output_names h v (List.mem_toFinset.mp hv)).2 (List.mem_toFinset.mp hc)
  have merged : (liveNames r.2).toFinset ∪ cs.toFinset ⊆ (liveNames e.2).toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp hv with old | center
    · exact (Iteration.output_names h v (List.mem_toFinset.mp old)).1
    · exact ((Iteration.picked_profile chosen).2 v (List.mem_toFinset.mp center)).1
  have count := Finset.card_le_card merged
  rw [Finset.card_union_of_disjoint disjoint,List.toFinset_card_of_nodup (live_nodup _),
    List.toFinset_card_of_nodup unique,List.toFinset_card_of_nodup (live_nodup _)] at count
  have emit : ts.length ≤ e.2.length + 8*cs.length := by
    rw [← aggregate]
    exact (Iteration.aggregate_count _).trans (Iteration.polynomial_count _)
  have rows : r.2.length ≤ e.2.length + 8*cs.length := by
    rw [← packed]
    simpa only [Iteration.resume,Iteration.pairs,List.length_map] using
      (List.length_filter_le (fun t : Term => t.1.length == 2) ts).trans emit
  change fuel r + cs.length ≤ fuel e at count
  unfold potential
  omega

private theorem tick_rows (e : Energy) : potential (tick e) ≤ potential e := by
  cases h : advance e with
  | none => simp [tick,h]
  | some r =>
    obtain ⟨cs,next⟩ := r
    simpa [tick,h] using advance_pays_rows h

theorem pass_resources {e r : Energy} (h : pass (some e) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256*mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  cases eq : Budget.step e with
  | none => simp [pass,eq] at h
  | some q =>
    have after : tick q = r := Option.some.inj (by simpa only [pass,Option.bind_some,eq,
      Option.map_some] using h)
    obtain ⟨weights,rows,names⟩ := Budget.step_resources eq
    subst r
    have rank_le := fuel_le names
    refine ⟨(tick_rows q).trans ?_,(tick_mass q).trans (Nat.mul_le_mul_left _ weights),
      fun _ hv => names (Iteration.tick_live q hv)⟩
    unfold potential
    omega

theorem reachable_resources (e : Energy) (i : Nat) {r : Energy}
    (h : pass^[i] (some (Budget.normalize e)) = some r) :
    potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  induction i generalizing r with
  | zero =>
    change some (Budget.normalize e) = some r at h
    rw [← Option.some.inj h]
    have names := Budget.normalize_names e
    have rows : (Budget.normalize e).2.length ≤ e.2.length := Budget.transport_count ..
    have rank_le := fuel_le names
    have mag : mass (Budget.normalize e) ≤ mass e := Budget.transport_mass [] e
    refine ⟨?_,by simpa only [pow_zero,one_mul] using mag,names⟩
    unfold potential
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at h
    cases eq : pass^[i] (some (Budget.normalize e)) with
    | none => simp [eq,pass] at h
    | some q =>
      obtain ⟨p,m,n⟩ := ih eq
      obtain ⟨sp,sm,sn⟩ := pass_resources (by rw [eq] at h; exact h)
      refine ⟨sp.trans p,?_,fun _ hv => n (sn hv)⟩
      exact sm.trans ((Nat.mul_le_mul_left _ m).trans_eq (by rw [pow_succ']; ac_rfl))

def cap (n : Nat) : Nat := 36*n+26 + (17*n)*(48*n+31)

theorem cap_poly : PolyBounded (fun e : Energy => (encEnergy e).length)
    (fun e => cap (encEnergy e).length) := by
  have n : PolyBounded (fun e : Energy => (encEnergy e).length) (fun e => (encEnergy e).length) := .self
  exact (((PolyBounded.const 36).mul n).add (.const 26)).add
    (((PolyBounded.const 17).mul n).mul (((PolyBounded.const 48).mul n).add (.const 31)))

private theorem list_count (e : Energy) : e.2.length ≤ (encEnergy e).length :=
  (SizedListEncoding.length_le (encA := encCoupling) (encL := encList encCoupling) e.2).trans
    (length_le_encPair_right ..)

private theorem fuel_count (e : Energy) : fuel e ≤ 2*(encEnergy e).length := by
  have flat (es : List Coupling) : (es.flatMap (fun r => [r.1.1,r.1.2])).length = 2*es.length := by
    induction es with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_succ]
  unfold fuel liveNames
  apply (List.eraseDups_sublist _).length_le.trans
  rw [flat]
  exact Nat.mul_le_mul_left _ (list_count e)

private theorem coupling_width {e : Energy} {r : Coupling} (h : r ∈ e.2) :
    (encCoupling r).length ≤ (encEnergy e).length :=
  (SizedListEncoding.length_elem_le e.2 r h :
    (encCoupling r).length ≤ (encList encCoupling e.2).length).trans (length_le_encPair_right ..)

private theorem name_width {e : Energy} {v : Nat} (used : v ∈ liveNames e.2) :
    (encNat v).length ≤ (encEnergy e).length := by
  obtain ⟨r,hr,loc⟩ := live_hit.mp used
  have keyWidth := (length_le_encPair_left encKey encIntBin r).trans (coupling_width hr)
  rcases loc with rfl | rfl
  · exact (length_le_encPair_left encNat encNat r.1).trans keyWidth
  · exact (length_le_encPair_right encNat encNat r.1).trans keyWidth

private theorem initial_mass (e : Energy) : mass e ≤ 2^(2*(encEnergy e).length+1) := by
  let n := (encEnergy e).length
  have width (k : Int) (h : (encIntBin k).length ≤ n) : k.natAbs ≤ 2^n := by
    rw [length_encIntBin] at h
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have tail (rs : List Coupling) (h : ∀ r ∈ rs, r.2.natAbs ≤ 2^n) : edgeMass rs ≤ rs.length*2^n := by
    induction rs with
    | nil => simp [edgeMass]
    | cons r rs ih =>
      change r.2.natAbs + edgeMass rs ≤ (rs.length+1)*2^n
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun r hr => h _ (List.mem_cons_of_mem _ hr)))
        |>.trans_eq (Nat.add_comm ..)
  have ls := (tail e.2 (fun r hr =>
    width r.2 ((length_le_encPair_right encKey encIntBin r).trans (coupling_width hr)))).trans
      (Nat.mul_le_mul_right _ (list_count e))
  have hd := width e.1 (length_le_encPair_left ..)
  calc
    mass e ≤ 2^n+n*2^n := Nat.add_le_add hd ls
    _ = (n+1)*2^n := by ring
    _ ≤ 2^(n+1)*2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(2*n+1) := by rw [← pow_add]; congr 1; omega

private theorem edge_weight {e : Energy} {r : Coupling} (h : r ∈ e.2) : r.2.natAbs ≤ mass e := by
  have one (es : List Coupling) (hr : r ∈ es) : r.2.natAbs ≤ edgeMass es := by
    induction es with
    | nil => cases hr
    | cons x xs ih =>
      rcases List.mem_cons.mp hr with rfl | rest
      · exact Nat.le_add_right ..
      · exact (ih rest).trans (Nat.le_add_left ..)
  exact (one e.2 h).trans (Nat.le_add_left ..)

private theorem coefficient_width (k : Int) (n : Nat) (h : k.natAbs ≤ 2^(18*n+9)) :
    (encIntBin k).length ≤ 18*n+12 := by
  rw [length_encIntBin]
  have high : 2^(18*n+9) < (2 : Nat)^(18*n+10) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have size := Nat.size_le.mpr (h.trans_lt high)
  omega

theorem storage_from_width (e : Energy) (i : Nat) (hi : i ≤ 2*(encEnergy e).length+1) (s : Option Energy)
    (bounded : ∀ r, s = some r →
      potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2) :
    (encOption encEnergy s).length ≤ cap (encEnergy e).length := by
  let n := (encEnergy e).length
  cases s with
  | none => simp [encOption_none]
  | some r =>
    obtain ⟨rows,mag,names⟩ := bounded r rfl
    have f := fuel_count e
    have hlen : r.2.length ≤ 17*n := by
      have lc := list_count e
      unfold potential at rows
      omega
    have iCap : 8*i+(2*n+1) ≤ 18*n+9 := by
      omega
    have max : mass r ≤ 2^(18*n+9) := by
      calc
        mass r ≤ 256^i * mass e := mag
        _ ≤ 256^i * 2^(2*n+1) := Nat.mul_le_mul_left _ (initial_mass e)
        _ = 2^(8*i+(2*n+1)) := by rw [pow_add 2 (8*i) (2*n+1),pow_mul 2 8 i]; rfl
        _ ≤ 2^(18*n+9) := Nat.pow_le_pow_right (by decide) iCap
    have hw : (encIntBin r.1).length ≤ 18*n+12 :=
      coefficient_width r.1 n ((Nat.le_add_right .. : r.1.natAbs ≤ mass r).trans max)
    have each (p : Coupling) (hp : p ∈ r.2) : (encCoupling p).length ≤ 24*n+15 := by
      have x := name_width (names (live_hit.mpr ⟨p,hp,Or.inl rfl⟩))
      have y := name_width (names (live_hit.mpr ⟨p,hp,Or.inr rfl⟩))
      have w := coefficient_width p.2 n ((edge_weight hp).trans max)
      rw [encCoupling,length_encPair,encKey,length_encPair]
      change 2*(2*(encNat p.1.1).length+1+(encNat p.1.2).length)+1+(encIntBin p.2).length ≤ 24*n+15
      omega
    have table : (encList encCoupling r.2).length ≤ (17*n)*(48*n+31) := by
      have bound := (length_encList_le encCoupling r.2 each).trans (Nat.mul_le_mul_right _ hlen)
      have width : 2*(24*n+15)+1 = 48*n+31 := by omega
      rw [width] at bound
      exact bound
    rw [encOption_some,List.length_cons,encEnergy,length_encPair,cap]
    change 2*(encIntBin r.1).length+1+(encList encCoupling r.2).length+1 ≤
      36*n+26+(17*n)*(48*n+31)
    omega

theorem storage_from_resources (e : Energy) (i : Nat) (hi : i ≤ rounds e) (s : Option Energy)
    (bounded : ∀ r, s = some r →
      potential r ≤ potential e ∧ mass r ≤ 256^i * mass e ∧ liveNames r.2 ⊆ liveNames e.2) :
    (encOption encEnergy s).length ≤ cap (encEnergy e).length :=
  storage_from_width e i (hi.trans (Nat.add_le_add_right (fuel_count e) 1)) s bounded

theorem storage_reachable (e : Energy) (i : Nat) (hi : i ≤ rounds e) :
    (encOption encEnergy (pass^[i] (some (Budget.normalize e)))).length ≤ cap (encEnergy e).length :=
  storage_from_resources e i hi _ (fun _ h => reachable_resources e i h)

#print axioms advance_pays_rows
#print axioms reachable_resources
#print axioms cap_poly
#print axioms storage_from_resources
#print axioms storage_reachable
#print axioms storage_from_width

end CanonicalResidual.NAE.QuadraticStar.Batch.Alternating
