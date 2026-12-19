import ResidualSignedSingleSlackNative
import ResidualSignedKernelAutarkyBarrier
import ResidualColourNeighbourhoodBoundaryNAEGraphPivot

namespace CanonicalResidual.SignedKernelAutarky.SingleSlack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (pad home localName gadget)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (paired paired_eval flip)

set_option maxHeartbeats 5300000

private theorem flipped_sum (z : Direction) (r : Clause Nat) : rowSum z (r.map flip) = -rowSum z r := by
  induction r with
  | nil => simp [rowSum]
  | cons l r ih =>
    rcases l with ⟨v,s⟩
    change signed z (flip (v,s)) + rowSum z (r.map flip) = -(signed z (v,s) + rowSum z r)
    have opposite : signed z (flip (v,s)) = -signed z (v,s) := by
      change signed z (v,!s) = -signed z (v,s)
      cases s <;> simp [signed]
    rw [opposite,ih]
    ring

theorem paired_nonnegative_is_balanced {f : CNF Nat} {z : Direction} (ok : Nonnegative (paired f) z) : Balanced f z := by
  intro c hc
  have pos := ok c (List.mem_append_left _ hc)
  have neg := ok (c.map flip) (List.mem_append_right _ (List.mem_map_of_mem hc))
  rw [flipped_sum] at neg
  linarith

private theorem paired_vars {f : CNF Nat} {v : Nat} (used : v ∈ (paired f).vars) : v ∈ f.vars := by
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with base | twin
  · exact CNF.mem_vars.mpr ⟨c,base,b,hl⟩
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp twin
    obtain ⟨⟨w,sign⟩,hw,eq⟩ := List.mem_map.mp hl
    have name : w = v := congrArg Prod.fst eq
    subst w
    exact CNF.mem_vars.mpr ⟨r,hr,sign,hw⟩

def hardImage (f : CNF Nat) : CNF Nat := paired (pad f)

/-- This family has no nonzero nonnegative direction, even with arbitrarily many slack rows. -/
theorem hardImage_no_direction {f : CNF Nat} {z : Direction} (ok : Nonnegative (hardImage f) z) :
    ∀ v ∈ (hardImage f).vars, z v = 0 := by
  intro v hv
  exact pad_direction_zero (paired_nonnegative_is_balanced ok) (CNF.mem_distinctVars.mpr (paired_vars hv))

theorem hardImage_unmarked (f : CNF Nat) (reserved : List Nat) : marked (hardImage f,reserved) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨x,ok,nonzero⟩ := (marked_exact _ _).mp hv
  have inside : v ∈ columns (hardImage f,reserved) := by
    by_contra absent
    exact nonzero (interpret_outside _ _ absent)
  exact nonzero (hardImage_no_direction (admissible_nonnegative ok) v
    (CNF.mem_distinctVars.mp (List.mem_filter.mp inside).1))

theorem hardImage_fixed (f : CNF Nat) (reserved : List Nat) : erase (hardImage f,reserved) = hardImage f := by
  simp [erase,hardImage_unmarked]

private def extend (a : Nat → Bool) (v : Nat) : Bool := a (v / 16)

private theorem extend_local (a : Nat → Bool) (v k : Nat) (hk : k < 9) :
    extend a (localName v k) = a v := by
  have q : (16 * v + k) / 16 = v := by omega
  simp [extend,localName,home,q]

private theorem pad_eval_extend (f : CNF Nat) (a : Nat → Bool) (sat : f.eval a = true) :
    (pad f).eval (extend a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  rcases List.mem_append.mp hc with source | block
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp source
    have eq : extend a ∘ home = a := funext fun v => by
      simpa [localName] using extend_local a v 0 (by decide)
    rw [Clause.eval_relabel,eq]
    exact (CNF.eval_eq_true_iff ..).mp sat r hr
  · obtain ⟨v,_,inGadget⟩ := List.mem_flatMap.mp block
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (show c ∈ DenseLinearPadding.table.map (Clause.relabel (localName v)) from inGadget)
    have uniform (b : Bool) : DenseLinearPadding.table.all (fun c => c.eval (fun _ => b)) = true := by
      cases b <;> decide +kernel
    obtain ⟨⟨k,s⟩,hk,bit⟩ := (Clause.eval_eq_true_iff ..).mp (List.all_eq_true.mp (uniform (a v)) r hr)
    have rangeCheck : DenseLinearPadding.table.all (fun r => r.all fun l => decide (l.1 < 9)) = true := by decide +kernel
    have small := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp rangeCheck r hr) (k,s) hk)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(localName v k,s),List.mem_map_of_mem (f := Prod.map (localName v) id) hk,
      (extend_local a v k small).trans bit⟩

theorem pad_nae_sat (f : CNF Nat) : (pad f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨b,good⟩
    have source (a : Nat → Bool) (ha : (pad f).eval a = true) : f.eval (a ∘ home) = true := by
      have main : (f.relabel home).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp ha c (List.mem_append_left _ hc)
      rwa [CNF.eval_relabel] at main
    obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨b ∘ home,Bool.and_eq_true_iff.mpr ⟨source _ pos,source _ neg⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨extend a,Bool.and_eq_true_iff.mpr ⟨pad_eval_extend f a pos,pad_eval_extend f (fun v => !(a v)) neg⟩⟩

theorem hardImage_sat (f : CNF Nat) : (hardImage f).Satisfiable ↔ f.NAESatisfiable := by
  change (∃ a, (paired (pad f)).eval a = true) ↔ _
  simp only [paired_eval]
  exact pad_nae_sat f

theorem hardImage_width (f : CNF Nat) : (∀ c ∈ hardImage f,c.length ≤ 3) ↔ ∀ c ∈ f,c.length ≤ 3 := by
  constructor
  · intro narrow c hc
    have listed : c.relabel home ∈ hardImage f := List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc))
    simpa using narrow _ listed
  · intro narrow
    have each (c : Clause Nat) (hc : c ∈ pad f) : c.length ≤ 3 := by
      rcases List.mem_append.mp hc with source | block
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp source
        simpa using narrow r hr
      · obtain ⟨v,_,inBlock⟩ := List.mem_flatMap.mp block
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (show c ∈ DenseLinearPadding.table.map (Clause.relabel (localName v)) from inBlock)
        simpa using (DenseLinearPadding.table_linear.1 r hr).1.le
    intro c hc
    rcases List.mem_append.mp hc with source | block
    · exact each c source
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp block
      simpa using each r hr

private theorem hardImage_poly : ComputableInPolyTime hardImage encCNF encCNF := by
  let L := BatchBinary.encLit
  have flipPoly : ComputableInPolyTime flip L L := (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  have copy := map (map flipPoly)
  exact (listAppend' id' copy).comp DenseLinearPadding.pad_poly

def FixedSAT : Set (CNF Nat) := {f | marked (f,[]) = [] ∧ f ∈ ThreeSAT}

theorem fixed_complete : NPComplete encCNF FixedSAT := by
  let guard (f : CNF Nat) := (marked (f,[])).isEmpty
  have guardPoly : ComputableInPolyTime guard encCNF encBool :=
    (listIsEmpty' encNat).comp (marked_poly.comp (id'.prod (const [])))
  have memNP : FixedSAT ∈ NP encCNF := mem_NP_of_guard (c := guard) guardPoly ThreeSAT_npComplete.1
    (fun f => by simp [guard,FixedSAT])
  have hard : NPHard encCNF FixedSAT := NAEThreeSAT_npHard.trans ⟨hardImage,hardImage_poly,fun f => by
    change ((∀ c ∈ f,c.length ≤ 3) ∧ f.NAESatisfiable) ↔
      marked (hardImage f,[]) = [] ∧ ((∀ c ∈ hardImage f,c.length ≤ 3) ∧ (hardImage f).Satisfiable)
    simp [hardImage_unmarked,hardImage_width,hardImage_sat]⟩
  exact ⟨memNP,hard⟩

#print axioms hardImage_no_direction
#print axioms hardImage_fixed
#print axioms hardImage_sat
#print axioms fixed_complete

end CanonicalResidual.SignedKernelAutarky.SingleSlack
