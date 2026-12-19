import ResidualBinaryTorsoScopedFlips
import ResidualBinaryTorsoTwoCutSingleScope

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form Triple)
open CanonicalResidual.BinaryTorsoPath

private def low : TwoCut.ScopedFlips.Word := (false,true,true)
private def high : TwoCut.ScopedFlips.Word := (true,false,false)

private theorem rows_as_branch (t : Triple) : signedRows t = [TwoCut.ScopedFlips.row t low,TwoCut.ScopedFlips.row t high] := rfl

theorem signed_table {f : Form} {s : Triple} (hs : s ∈ f) (w : TwoCut.ScopedFlips.Word) :
    TwoCut.ScopedFlips.bit (TwoCut.ScopedFlips.tableAt (cnf f) s) w = true ↔ w = low ∨ w = high := by
  simp only [TwoCut.ScopedFlips.tableAt,TwoCut.ScopedFlips.bit_tabulate,List.contains_iff_mem,
    cnf,List.mem_flatMap,rows_as_branch,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨t,_,eq | eq⟩
    · exact .inl (by simpa only [TwoCut.ScopedFlips.row_word] using congrArg TwoCut.ScopedFlips.wordAt eq)
    · exact .inr (by simpa only [TwoCut.ScopedFlips.row_word] using congrArg TwoCut.ScopedFlips.wordAt eq)
  · rintro (rfl | rfl)
    · exact ⟨s,hs,.inl rfl⟩
    · exact ⟨s,hs,.inr rfl⟩

private theorem signed_table_bit {f : Form} {s : Triple} (hs : s ∈ f) (w : TwoCut.ScopedFlips.Word) :
    TwoCut.ScopedFlips.bit (TwoCut.ScopedFlips.tableAt (cnf f) s) w = (w == low || w == high) := by
  apply Bool.eq_iff_iff.mpr
  rw [signed_table hs w]
  simp

theorem signed_mask_equal {f : Form} {m : Nat → Bool} (cert : (TwoCut.ScopedFlips.compile (cnf f)).Holds m)
    {s : Triple} (hs : s ∈ f) : m s.1 = m s.2.1 ∧ m s.1 = m s.2.2 := by
  have input : TwoCut.ScopedFlips.row s low ∈ cnf f := List.mem_flatMap.mpr ⟨s,hs,by simp [rows_as_branch]⟩
  have group : s ∈ TwoCut.ScopedFlips.scopeList (cnf f) := List.mem_dedup.mpr
    (List.mem_map.mpr ⟨TwoCut.ScopedFlips.row s low,input,TwoCut.ScopedFlips.row_scope _ _⟩)
  have both := (TwoCut.ScopedFlips.permits_iff ..).mp ((TwoCut.ScopedFlips.compile_exact ..).mp cert s group) low
  rw [signed_table_bit hs,signed_table_bit hs] at both
  obtain ⟨a,b,c⟩ := s
  cases ha : m a <;> cases hb : m b <;> cases hc : m c <;>
    simp_all [TwoCut.ScopedFlips.shift,TwoCut.ScopedFlips.restrict,low,high]

theorem signed_constant_mask (f : Form) (b : Bool) : (TwoCut.ScopedFlips.compile (cnf f)).Holds (fun _ => b) := by
  apply (TwoCut.ScopedFlips.compile_exact ..).mpr
  intro s hs
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp used
  have rt : TwoCut.ScopedFlips.scopeAt r = t := by
    rw [rows_as_branch] at hr
    rcases List.mem_cons.mp hr with rfl | second
    · exact TwoCut.ScopedFlips.row_scope ..
    · obtain rfl := List.mem_singleton.mp second
      exact TwoCut.ScopedFlips.row_scope ..
  rw [rt]
  apply (TwoCut.ScopedFlips.permits_iff ..).mpr
  intro w
  rw [signed_table_bit ht,signed_table_bit ht]
  obtain ⟨i,j,k⟩ := w
  cases b <;> cases i <;> cases j <;> cases k <;> rfl

theorem signed_width (f : Form) : TwoCut.ScopedFlips.Width (cnf f) := by
  intro r hr
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hr
  rw [rows_as_branch] at ht
  rcases List.mem_cons.mp ht with rfl | h
  · rfl
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem signed_diagonal_mask (p : Located) (b : Bool) : TwoCut.ScopedFlips.projected (asQuery p) (b,b) = true := by
  apply (TwoCut.ScopedFlips.projected_exact ..).mpr
  exact ⟨signed_width _,(fun _ => b),signed_constant_mask _ b,rfl,rfl⟩

theorem placed_projection (q : Query) (shape : ∀ r ∈ q.1, (Names r).Nodup) (d : TwoCut.Bits) :
    TwoCut.ScopedFlips.projected (asQuery (place q)) d = true ↔ d.1 = d.2 := by
  rw [TwoCut.ScopedFlips.projected_exact]
  change (TwoCut.ScopedFlips.Width (cnf (regionQuery (place q)).1) ∧ ∃ m : Nat → Bool,
    (TwoCut.ScopedFlips.compile (cnf (regionQuery (place q)).1)).Holds m ∧
      m (coreName q.2.1) = d.1 ∧ m (coreName q.2.2) = d.2) ↔ _
  rw [scoped_rows_exact q shape]
  constructor
  · rintro ⟨_,m,cert,ml,mr⟩
    have left : spoke q.2.1 ∈ localRows q := List.mem_append_right _
      (List.mem_map_of_mem (show q.2.1 ∈ Ports.Closure.keys q by simp [Ports.Closure.keys]))
    have right : spoke q.2.2 ∈ localRows q := List.mem_append_right _
      (List.mem_map_of_mem (show q.2.2 ∈ Ports.Closure.keys q by simp [Ports.Closure.keys]))
    exact ml.symm.trans ((signed_mask_equal cert left).1.trans ((signed_mask_equal cert right).1.symm.trans mr))
  · intro same
    exact ⟨signed_width _,fun _ => d.1,signed_constant_mask _ _,rfl,same⟩

theorem hard_image_projection {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) (d : TwoCut.Bits) :
    TwoCut.ScopedFlips.projected (asQuery (image g f)) d = true ↔ d.1 = d.2 :=
  placed_projection (wireImage g f) (wireImage_fixed g f).1.1.1 d

theorem opposite_orbit_exact (p : Located) :
    (TwoCut.admits (asQuery p) (true,false) ∨ TwoCut.admits (asQuery p) (false,true)) ↔ Pinned (regionQuery p) := by
  have flip : TwoCut.admits (asQuery p) (true,false) ↔ TwoCut.admits (asQuery p) (false,true) :=
    TwoCut.ScopedFlips.projected_admits (signed_diagonal_mask p true) (true,false)
  have pinned : TwoCut.admits (asQuery p) (true,false) ↔ Pinned (regionQuery p) := by
    simp [asQuery,TwoCut.admits,cnf_exact,Pinned]
  exact (or_iff_left_of_imp flip.mpr).trans pinned

theorem P_eq_NP_of_opposite_orbit_solver (answer : Located → Bool)
    (cost : ComputableInPolyTime answer encoding encBool)
    (spec : ∀ p, Admissible p → (∀ d, TwoCut.ScopedFlips.projected (asQuery p) d = true ↔ d.1 = d.2) →
      (answer p = true ↔
      TwoCut.admits (asQuery p) (true,false) ∨ TwoCut.admits (asQuery p) (false,true)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  have decideImage : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨fun f => answer (image g f),cost.comp (image_poly g),fun f => ?_⟩
    exact ((spec _ (image_promise g f) (hard_image_projection g f)).trans
      ((opposite_orbit_exact _).trans (image_exact g f))).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decideImage enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
