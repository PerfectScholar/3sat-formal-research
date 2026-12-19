import ResidualColourPaletteBoundaryGateWitnessComponents

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSplit

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private def linkedRows (s : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,s),(3,true),(4,true)]]

private def lanes (f : CNF Nat) : List (CNF Nat) :=
  components ((prepare f).2.1.1,trim (prepare f).2.1)

theorem polarity_controls :
    (lanes (linkedRows true)).length = 2 ∧ (lanes (linkedRows false)).length = 1 := by
  decide +kernel

private def pairRows (n : Nat) : CNF Nat :=
  [[(n,true),(n+1,true),(n+2,true)],[(n,false),(n+1,false),(n+2,false)]]

private def trio : CNF Nat := pairRows 0 ++ pairRows 3 ++ pairRows 6

theorem trio_partition :
    (lanes trio).length = 3 ∧ (lanes trio).all (fun b => b.length == 2) = true := by
  decide +kernel

theorem trio_local_replays :
    (lanes trio).all (fun b => localYes ((prepare trio).2,b)) = true := by
  decide +kernel

theorem trio_solver : runBank [trio] = some true := by
  have live : (prepare trio).1 = false := by decide +kernel
  have noEmpty : (trim (prepare trio).2.1).contains [] = false := by decide +kernel
  have noRow : [] ∉ trim (prepare trio).2.1 :=
    fun h => Bool.false_ne_true (noEmpty.symm.trans (List.contains_iff_mem.mpr h))
  have localWins := trio_local_replays
  unfold lanes at localWins
  have win : attempt (prepare trio) = some true := by simp [attempt,live,noRow,localWins]
  change (attempt (prepare trio)).orElse (fun _ => Witness.runBank [trio]) = some true
  simp [win]

private theorem trio_board : Cones.board trio = [] := by decide +kernel

private theorem trio_letter {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ Cones.wide trio) (hl : l ∈ r) : l ∈ (Support.setup trio).2 :=
  (GuardImplicationTable.vertices_mem ..).mpr
    (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩)

private theorem free_pair {p l : Literal Nat} (hp : p ∈ (Support.setup trio).2) (hl : l ∈ (Support.setup trio).2) :
    Support.allowedPair (Support.setup trio).1.1 p l = true ↔ p.1 ≠ l.1 ∨ p.2 = l.2 := by
  rw [Support.allowed_pair_exact hp hl,trio_board]
  constructor
  · rintro ⟨a,_,held⟩
    by_cases eq : p.1 = l.1
    · have leftOn : a p.1 = p.2 := held _ List.mem_cons_self
      have rightOn : a l.1 = l.2 := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact Or.inr (leftOn.symm.trans (eq.symm ▸ rightOn))
    · exact Or.inl eq
  · intro compatible
    let a (v : Nat) := if v = p.1 then p.2 else l.2
    have left : a p.1 = p.2 := by simp [a]
    have right : a l.1 = l.2 := by
      by_cases eq : l.1 = p.1
      · simp [a,eq,compatible.resolve_left (fun e => e eq.symm)]
      · simp [a,eq]
    refine ⟨a,rfl,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact left
    · exact right

private theorem triple_in_row (n : Nat) (b : Bool) :
    ∃ x ∈ ([(n,b),(n+1,b),(n+2,b)] : Clause Nat), ∃ y ∈ ([(n,b),(n+1,b),(n+2,b)] : Clause Nat),
      ∃ z ∈ ([(n,b),(n+1,b),(n+2,b)] : Clause Nat), x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
  exact ⟨(n,b),by simp,(n+1,b),by simp,(n+2,b),by simp,by simp,by simp,by simp⟩

private theorem trio_fresh {r : Clause Nat} (hr : r ∈ Cones.wide trio) (p l : Literal Nat) :
    ∃ w ∈ r, w.1 ≠ p.1 ∧ w.1 ≠ l.1 := by
  have used : r ∈ trio := (List.mem_filter.mp hr).1
  simp only [trio,pairRows,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
  have three : ∃ x ∈ r, ∃ y ∈ r, ∃ z ∈ r, x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> exact triple_in_row _ _
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := three
  have fresh : (x.1 ≠ p.1 ∧ x.1 ≠ l.1) ∨ (y.1 ≠ p.1 ∧ y.1 ≠ l.1) ∨
      (z.1 ≠ p.1 ∧ z.1 ≠ l.1) := by omega
  rcases fresh with first | second | third
  · exact ⟨x,hx,first⟩
  · exact ⟨y,hy,second⟩
  · exact ⟨z,hz,third⟩

private theorem initial_visible {p l : Literal Nat} (hp : p ∈ (Support.setup trio).2)
    (hl : l ∈ Support.initial (Support.setup trio,p)) : l ∈ (Support.setup trio).2 := by
  change l ∈ GuardImplicationTable.read (Support.cache
    (GuardImplicationTable.build (Cones.board trio),GuardImplicationTable.vertices trio)) p at hl
  change p ∈ GuardImplicationTable.vertices trio at hp
  unfold Support.cache at hl
  rw [GuardImplicationTable.read_records,ite_eq_left hp] at hl
  exact (List.mem_filter.mp hl).1

private theorem trio_keeps {p : Literal Nat} (hp : p ∈ (Support.setup trio).2) :
    Support.initial (Support.setup trio,p) ⊆ Support.close (Support.setup trio,p) := by
  apply Support.close_greatest _ (fun _ h => h)
  intro l hl r hr
  obtain ⟨x,hx,apartP,apartL⟩ := trio_fresh hr p l
  have xLive := trio_letter hr hx
  have yes := (free_pair hp xLive).mpr (Or.inl apartP.symm)
  exact ⟨x,hx,List.contains_iff_mem.mp yes,
    (free_pair (initial_visible hp hl) xLive).mpr (Or.inl apartL.symm)⟩

private theorem trio_no_denials : Support.denials (Support.setup trio) = [] := by
  have live (p : Literal Nat) (hp : p ∈ (Support.setup trio).2) :
      Support.doomed (Support.setup trio,p) = false := by
    have self := (free_pair hp hp).mpr (Or.inr rfl)
    unfold Support.doomed
    rw [ite_eq_left self]
    apply Bool.eq_false_iff.mpr
    intro empty
    obtain ⟨r,hr,starved⟩ := List.any_eq_true.mp empty
    obtain ⟨l,hl,away,_⟩ := trio_fresh hr p p
    have present := trio_keeps hp (List.contains_iff_mem.mp ((free_pair hp (trio_letter hr hl)).mpr (Or.inl away.symm)))
    have success : r.any (Support.close (Support.setup trio,p)).contains = true :=
      List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr present⟩
    simp [Support.starved,success] at starved
  unfold Support.denials
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [live x hx])]
  rfl

private theorem opposed_head (i : Nat) (inside : i = 0 ∨ i = 3 ∨ i = 6) (side : Bool) :
    [(i,side),(i+1,side),(i+2,side)] ∈ Cones.wide trio := by
  rcases inside with rfl | rfl | rfl <;> cases side <;> decide +kernel

private theorem no_global_of_opposed {f : CNF Nat}
    (free : ∀ {p l}, p ∈ (Support.setup f).2 → l ∈ (Support.setup f).2 →
      (Support.allowedPair (Support.setup f).1.1 p l = true ↔ p.1 ≠ l.1 ∨ p.2 = l.2))
    (keeps : ∀ {p}, p ∈ (Support.setup f).2 →
      Support.initial (Support.setup f,p) ⊆ Support.close (Support.setup f,p))
    (initialRange : ∀ {p l}, p ∈ (Support.setup f).2 →
      l ∈ Support.initial (Support.setup f,p) → l ∈ (Support.setup f).2)
    (opposed : ∀ p l : Literal Nat, ∃ i : Nat, i ≠ p.1 ∧ i ≠ l.1 ∧
      ∀ b : Bool, [(i,b),(i+1,b),(i+2,b)] ∈ Cones.wide f) :
    Witness.anySeed (Support.setup f) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,hp,checked⟩ := List.any_eq_true.mp yes
  obtain ⟨n,hn,test⟩ := List.any_eq_true.mp checked
  obtain ⟨l,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hn)
  let pool := Support.close (Support.setup f,p)
  let n := Support.liveNeighbors (((Support.setup f).1,pool),l)
  have lLive := initialRange hp (Witness.close_subset (Support.setup f,p) live)
  obtain ⟨i,awayP,awayL,atRow⟩ := opposed p l
  have original (s : Bool) : (i,s) ∈ (Support.setup f).2 :=
    (GuardImplicationTable.vertices_mem ..).mpr
      (CNF.mem_vars.mpr ⟨_,(List.mem_filter.mp (atRow s)).1,s,List.mem_cons_self⟩)
  have visible (s : Bool) : (i,s) ∈ n :=
    List.mem_filter.mpr ⟨keeps hp
      (List.contains_iff_mem.mp ((free hp (original s)).mpr (Or.inl awayP.symm))),
      (free lLive (original s)).mpr (Or.inl awayL.symm)⟩
  let picked := Witness.picks (n,Cones.wide f)
  have take (s : Bool) : (i,s) ∈ picked := by
    refine List.mem_filterMap.mpr ⟨_,atRow s,?_⟩
    rw [List.find?_cons]
    simp only [List.contains_iff_mem.mpr (visible s),ite_true]
  have fits : (picked.length == (Cones.wide f).length) &&
      Witness.clique ((Support.setup f).1.1,(p :: picked).dedup) = true := test
  have both := (Witness.clique_exact _).mp (Bool.and_eq_true_iff.mp fits).2 (i,true)
    (List.mem_dedup.mpr (List.mem_cons_of_mem _ (take true))) (i,false)
    (List.mem_dedup.mpr (List.mem_cons_of_mem _ (take false)))
  have impossible := (free (original true) (original false)).mp both
  simp at impossible

theorem trio_no_global_certificate : Witness.anySeed (Support.setup trio) = false := by
  apply @no_global_of_opposed trio (@free_pair) (@trio_keeps) (@initial_visible)
  intro p l
  have fresh : (0 ≠ p.1 ∧ 0 ≠ l.1) ∨ (3 ≠ p.1 ∧ 3 ≠ l.1) ∨ (6 ≠ p.1 ∧ 6 ≠ l.1) := by omega
  rcases fresh with h | h | h
  · exact ⟨0,h.1,h.2,opposed_head 0 (Or.inl rfl)⟩
  · exact ⟨3,h.1,h.2,opposed_head 3 (Or.inr (Or.inl rfl))⟩
  · exact ⟨6,h.1,h.2,opposed_head 6 (Or.inr (Or.inr rfl))⟩

theorem trio_strict : Witness.runBank [trio] = none ∧ runBank [trio] = some true := by
  have withEmpty : Cones.runBank [[],trio] = none := by decide +kernel
  have without : Cones.runBank [trio] = none := by decide +kernel
  have fed : Support.feedback [trio] = [[],trio] := by
    change Support.denials (Support.setup trio) :: [trio] = [[],trio]
    rw [trio_no_denials]
  have old : Support.runBank [trio] = none := by simp [Support.runBank,fed,withEmpty,without]
  exact ⟨by simpa [Witness.runBank,trio_no_global_certificate] using old,trio_solver⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSplit
