import ResidualAffineCoverGuardRestriction

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select select_exact step select_minimal)
open DistinctSupports (support support_mem support_triple)
open Linear (Pins Nonzero query make_pins pin_row pattern rank_stays_large_of_free)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family
  (make relative shift_good)

set_option maxRecDepth 11800
set_option maxHeartbeats 2200000

private abbrev encodeFamily :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

private theorem implies_false {rows : Equations} {e : Eqn} {a : Assignment}
    (on : rows.Holds a) (off : ¬ e.Holds a) : AffineWidthTwo.implies (rows,e) = false := by
  apply Bool.eq_false_of_not_eq_true
  exact fun yes => off ((AffineWidthTwo.implies_exact rows e).mp yes a on)

theorem make_rank_three {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    (nz : 0 ∉ support c) : rank [] (make c) = 3 := by
  obtain ⟨⟨x,b⟩,⟨y,d⟩,⟨z,k⟩,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp shape
  have x0 : x ≠ 0 := fun eq => nz (by simp [support_triple,eq])
  have y0 : y ≠ 0 := fun eq => nz (by simp [support_triple,eq])
  have z0 : z ≠ 0 := fun eq => nz (by simp [support_triple,eq])
  let point (u v w : Bool) : Assignment :=
    fun i => if i = x then u else if i = y then v else if i = z then w else false
  let first : Eqn := ⟨[0,x],!b⟩
  let middle : Eqn := ⟨[y,z],d ^^ k⟩
  let last : Eqn := ⟨[0,y],!d⟩
  have at_first (u v w : Bool) : first.Holds (point u v w) ↔ u = !b := by
    simp [first,point,Ne.symm x0,Ne.symm y0,Ne.symm z0,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  have at_mid (u v w : Bool) : middle.Holds (point u v w) ↔ (v ^^ w) = (d ^^ k) := by
    simp [middle,point,Ne.symm xy,Ne.symm xz,Ne.symm yz,AffineEquation.Holds,Bool.add_eq_xor,
      Bool.zero_eq_false]
  have at_last (u v w : Bool) : last.Holds (point u v w) ↔ v = !d := by
    simp [last,point,Ne.symm x0,Ne.symm y0,Ne.symm z0,Ne.symm xy,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  have off (t : Bool) : t ≠ !t := by cases t <;> decide
  have novel₁ : AffineWidthTwo.implies (([] : Equations),first) = false :=
    implies_false (a := point b d k) (by simp [AffineSystem.Holds]) (fun h => off b ((at_first ..).mp h))
  have novel₂ : AffineWidthTwo.implies ([first],middle) = false := by
    have inside := (at_first (!b) (!d) k).mpr rfl
    have misses : ¬ middle.Holds (point (!b) (!d) k) := by
      intro hit
      have bad := (at_mid ..).mp hit
      have inverse : ∀ u v : Bool, ((!u) ^^ v) ≠ (u ^^ v) := by decide
      exact inverse _ _ bad
    exact implies_false (by simpa [AffineSystem.Holds] using inside) misses
  have novel₃ : AffineWidthTwo.implies ([middle,first],last) = false := by
    have inside := (at_first (!b) d k).mpr rfl
    have second := (at_mid (!b) d k).mpr rfl
    exact implies_false (by simpa [AffineSystem.Holds] using And.intro second inside)
      (fun h => off d ((at_last ..).mp h))
  change (select [] [first,middle,last]).length = 3
  simp [select,AffineRelativeBasis.step,novel₁,novel₂,novel₃]

theorem encoded_rank_three {f : CNF Nat} (shape : f.IsExactThreeDistinct) {d : Equations}
    (used : d ∈ encodeFamily f) : rank [] d = 3 := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  have good := shift_good shape
  apply make_rank_three (good.1 c hc)
  intro zero
  obtain ⟨l,hl,eq⟩ := support_mem.mp zero
  have check := List.all_eq_true.mp (good.2 c hc) l hl
  simp [eq] at check

theorem encoded_guard_is_redundant {f : CNF Nat} (shape : f.IsExactThreeDistinct) (h : Equations)
    (a : Assignment) : (exclude ([],encodeFamily f) h).Holds a := by
  apply any_guard_no_new_cut (q := ([],encodeFamily f)) ?_ h a (by simp [AffineSystem.Holds])
  intro d used
  exact (encoded_rank_three shape used).ge

noncomputable def pinRows (s : Finset Nat) (a : Assignment) : Equations :=
  s.toList.map fun v => ⟨[0,v],relative a v⟩

theorem pinRows_exact (s : Finset Nat) (a b : Assignment) :
    (pinRows s a).Holds b ↔ Pins s (relative a) b := by
  simp only [pinRows,AffineSystem.Holds,List.forall_mem_map,Finset.mem_toList,pin_row,Pins]

private theorem follows_from_view {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {h : Equations} (known : ∀ a : Assignment,(make c).Holds a → h.Holds a)
    {a b : Assignment} (aOn : h.Holds a) (pin : Pins (support c) (relative a) b)
    {m : Assignment} (mOn : (make c).Holds m) : h.Holds b := by
  let mix : Assignment := fun v => a v + b v + m v
  have mixOn : (make c).Holds mix := by
    apply (make_pins shape _).mpr
    intro v hv
    have agree := pin v hv
    have cancel : ∀ x x₀ y y₀ z z₀ : Bool,
        ((y ^^ y₀) = (x ^^ x₀)) →
        (((x + y + z) ^^ (x₀ + y₀ + z₀))) = (z ^^ z₀) := by decide
    exact (cancel (a v) (a 0) (b v) (b 0) (m v) (m 0) agree).trans
      ((make_pins shape _).mp mOn v hv)
  have mixed := AffineWidthTwo.mix3 aOn (known m mOn) (known mix mixOn)
  have recover : (fun v => a v + m v + mix v) = b := by
    funext v
    have cancel : ∀ x y z : Bool, x + z + (x + y + z) = y := by decide
    exact cancel (a v) (b v) (m v)
  rwa [recover] at mixed

theorem rank_two_guard_open {f : CNF Nat} (linear : HornPair.LinearThree f) (nz : Nonzero f)
    {h : Equations} (small : rank [] h ≤ 2) (live : XORSAT.Satisfiable h) :
    impossible (query f) h = false := by
  let p := query f
  have closeLive : XORSAT.Satisfiable (AffineCoverClosure.close (h,p.2)).1 := by
    by_cases stable : AffineCoverClosure.Stable p.2 h
    · obtain ⟨a,on⟩ := live
      exact ⟨a,AffineCoverClosure.close_greatest (h,p.2) (fun _ h => h) stable a on⟩
    · have encounter : ∃ d ∈ p.2, XORSAT.Satisfiable (d ++ h) ∧ rank h d ≤ 1 := by
        by_contra absent
        apply stable
        intro d used hit
        change 1 < rank h d
        by_contra notLarge
        exact absent ⟨d,used,hit,by omega⟩
      obtain ⟨d,hd,dLive,dSmall⟩ := encounter
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      have correct := CoveredPivot.Linear.exact_three linear c hc
      have initial := make_rank_three correct (nz c hc)
      have hit : XORSAT.Satisfiable (make c ++ (h ++ [])) := by simpa using dLive
      have triggered := (rank_two_activation hit initial small).mp (by simpa using dSmall)
      have forces (a : Assignment) (denial : (make c).Holds a) : h.Holds a :=
        triggered.2 a (by simpa using denial)
      have bound := rank_drop_le hit
      have notEntails : ¬ Entails h (make c) := by
        intro all
        have zero := (rank_zero_iff dLive).mpr all
        rw [List.append_nil,initial,triggered.1,zero] at bound
        omega
      classical
      obtain ⟨a,miss⟩ := not_forall.mp notEntails
      obtain ⟨aOn,aOff⟩ := not_imp.mp miss
      obtain ⟨m,mBoth⟩ := dLive
      have mOn := ((holds_append ..).mp mBoth).1
      let board := pinRows (support c) a
      have inside : AffineCoverClosure.Within board h := fun b on =>
        follows_from_view correct forces aOn ((pinRows_exact ..).mp on) mOn
      have stays : AffineCoverClosure.Stable p.2 board := by
        intro d used dBoard
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
        by_cases same : r = c
        · subst r
          obtain ⟨b,bBoth⟩ := dBoard
          obtain ⟨bDenial,bOn⟩ := (holds_append ..).mp bBoth
          have ties := (pinRows_exact ..).mp bOn
          have model := (make_pins correct b).mp bDenial
          exact (aOff ((make_pins correct a).mpr fun v hv => (ties v hv).symm.trans (model v hv))).elim
        · have split := Finset.card_sdiff_add_card_inter (support r) (support c)
          have smallOverlap := linear.2 r hr c hc same
          have width := (linear.1 r hr).2
          exact rank_stays_large_of_free (pinRows_exact (support c) a) (CoveredPivot.Linear.exact_three linear r hr)
            (by omega) (nz r hr) dBoard
      have aPinned : board.Holds a := (pinRows_exact ..).mpr (fun _ _ => rfl)
      exact ⟨a,AffineCoverClosure.close_greatest (h,p.2) inside stays a aPinned⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr closeLive
  have eq : (h ++ p.1,p.2) = (h,p.2) := by
    change (h ++ [],p.2) = (h,p.2)
    rw [List.append_nil]
  change impossible p h = false
  rw [impossible,eq,yes]
  rfl

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
