import ResidualScopeMomentBallBarrier
import ResidualPureSweepBarrier
import ResidualAutarkyPolarityLower

/-! Connected parity-balanced inputs can have full falsifier hull at linear degree. -/
namespace CanonicalResidual.PinSummary.MomentBall.Connected

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports ScopePadding AutarkyProfile
open Partial (SmallSupport supportRow)
open SignedPropagationSubstitution (signedValue)

theorem polarity_hub (k : Nat) (f : CNF Nat) : 0 ∈ (parityImage k f).vars := by
  rw [parityImage,PolarityChange.vars_formula]
  exact ((autarkyPad_retains (2*k) f).names_eq 0).mpr (aux_used _ _ (by simp [fenceSize]))

theorem uniform_ball_rejected {k d : Nat} (enough : d < k) (f : CNF Nat) (b : Bool) :
    ball (n := (frame (parityImage k f)).length) (fun _ => b) d ⊆ finiteFalsifiers (parityImage k f) := by
  classical
  let q := parityImage k f
  rintro _ ⟨s,rfl⟩
  let a := decode q (translate (fun _ => b) (supportRow s.val))
  change q.eval a = false
  apply Bool.eq_false_of_not_eq_true
  intro model
  obtain ⟨p₀,q₀,rows₀,_⟩ := parity_tests k f 0 (polarity_hub k f) b
  let i₀ : Fin k := ⟨0,by omega⟩
  have first := (CNF.eval_eq_true_iff ..).mp model _ (rows₀ i₀)
  obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp first
  have sees : l.1 ∈ q.vars := CNF.mem_vars.mpr ⟨_,rows₀ i₀,l.2,used⟩
  have hasSign : l.2 = b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> rfl
  have root : a l.1 = b := hit.trans hasSign
  obtain ⟨p₁,q₁,rows₁,apart⟩ := parity_tests k f l.1 sees (!b)
  have partners (i : Fin k) :
      ∃ j : Fin (frame q).length, j ∈ s.val ∧ readName q j ∈ ({p₁ i,q₁ i} : Finset Nat) := by
    have checks := (CNF.eval_eq_true_iff ..).mp model _ (rows₁ i)
    obtain ⟨w,seen,good⟩ := (Clause.eval_eq_true_iff ..).mp checks
    have inFrame : w.1 ∈ frame q := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,rows₁ i,w.2,seen⟩)
    have where_ : w.2 = !b ∧ w.1 ∈ ({p₁ i,q₁ i} : Finset Nat) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl | rfl
      · exact False.elim (by rw [root] at good; cases b <;> contradiction)
      · exact ⟨rfl,by simp⟩
      · exact ⟨rfl,by simp⟩
    have changed : rank q inFrame ∈ s.val := by
      have value : decode q (translate (fun _ => b) (supportRow s.val)) w.1 = !b := good.trans where_.1
      rw [decode_rank q _ inFrame] at value
      cases b <;> simpa [translate,supportRow] using value
    exact ⟨rank q inFrame,changed,by simpa only [readName_rank] using where_.2⟩
  choose selected active selectedIn using partners
  let move (i : Fin k) : ↑s.val := ⟨selected i,active i⟩
  have unique : Function.Injective move := by
    intro i j eq
    by_contra different
    have same : readName q (selected i) = readName q (selected j) :=
      congrArg (fun x : ↑s.val => readName q x.val) eq
    exact Finset.disjoint_left.mp (apart different) (selectedIn i) (by rw [same]; exact selectedIn j)
  have count := Fintype.card_le_of_injective move unique
  rw [Fintype.card_fin,Fintype.card_coe] at count
  have small := s.property
  omega

theorem parity_full {k d : Nat} (enough : d < k) (f : CNF Nat) :
    degreeHull d (parityImage k f) = ⊤ :=
  ball_in_falsifiers_forces_full (fun _ => false) (uniform_ball_rejected enough f false)

def budget (extra : Nat) (f : CNF Nat) : Nat := (BinaryLookahead.reduce f).length + extra + 32

def image (extra : Nat) (f : CNF Nat) : CNF Nat :=
  parityImage (budget extra f) (BinaryLookahead.reduce f)

theorem image_sat (extra : Nat) (f : CNF Nat) : (image extra f).Satisfiable ↔ f ∈ ThreeSAT :=
  (parity_image_sat _ _).trans (BinaryLookahead.reduce_sat f)

theorem image_shape (extra : Nat) (f : CNF Nat) : DistinctThree (image extra f) :=
  PolarityChange.shape_formula (autarkyPad_shape _ _ (BinaryLookahead.reduceShape f)) _

theorem image_both (extra : Nat) (f : CNF Nat) : PureSweep.BothSigns (image extra f) := by
  intro v used b
  have live : v ∈ (autarkyPad (2*budget extra f) (BinaryLookahead.reduce f)).vars := by
    simpa only [image,parityImage,PolarityChange.vars_formula] using used
  have pos : 0 < 2*budget extra f := by unfold budget; omega
  obtain ⟨c,hc,hl⟩ := autarkyPad_both_signs _ pos _ live (signedValue b (parityMask v))
  refine ⟨PolarityChange.row parityMask c,List.mem_map_of_mem hc,?_⟩
  have affected := List.mem_map_of_mem (f := PolarityChange.lit parityMask) hl
  have same : PolarityChange.lit parityMask (v,signedValue b (parityMask v)) = (v,b) := by
    cases bit : parityMask v <;> cases b <;> simp [PolarityChange.lit,signedValue,bit]
  rwa [same] at affected

theorem image_pure_fixed (extra : Nat) (f : CNF Nat) :
    PureSweep.prepare (image extra f) = image extra f :=
  PureSweep.prepare_of_both (image_both extra f)

theorem image_connected (extra : Nat) (f : CNF Nat) :
    Components.blocks (CanonicalResidual.encode (image extra f)) =
      {CanonicalResidual.vars (CanonicalResidual.encode (image extra f))} := by
  apply PureSweep.components_of_hub _ (image_shape extra f)
    (polarity_hub (budget extra f) (BinaryLookahead.reduce f))
  intro v live
  have used : v ∈ (autarkyPad (2*budget extra f) (BinaryLookahead.reduce f)).vars := by
    simpa only [image,parityImage,PolarityChange.vars_formula] using live
  obtain ⟨r,hr,hv,h0⟩ := autarkyPad_hub _ _ used
  refine ⟨PolarityChange.row parityMask r,List.mem_map_of_mem hr,?_,?_⟩ <;>
    rwa [PolarityChange.support_row]

theorem image_names_bound (extra : Nat) (f : CNF Nat) :
    (image extra f).numVars ≤ 20 * budget extra f := by
  let src := BinaryLookahead.reduce f
  let k := budget extra f
  let cap := autarkyCap (2*k)
  let g := autarkyPad (2*k) src
  have names : (image extra f).vars = g.vars := PolarityChange.vars_formula _ _
  have inside : g.vars.toFinset ⊆ Finset.range (fenceSize cap) ∪ src.vars.toFinset.image (renamed cap) := by
    intro v marked
    have prior : v ∈ (ScopePadding.pad cap src).vars :=
      (autarkyPad_retains (2*k) src).names_included (List.mem_toFinset.mp marked)
    rcases name_origin cap src v prior with low | ⟨w,hw,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr low)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,List.mem_toFinset.mpr hw,rfl⟩)
  have varsBound : g.numVars ≤ fenceSize cap + src.numVars := by
    change g.vars.toFinset.card ≤ fenceSize cap + src.vars.toFinset.card
    apply (Finset.card_le_card inside).trans
    simpa only [Finset.card_range,Finset.card_image_of_injective _ (renamed_injective cap)] using
      Finset.card_union_le (Finset.range (fenceSize cap)) (src.vars.toFinset.image (renamed cap))
  have srcBound : src.numVars ≤ 3*src.length :=
    CNF.numVars_le_mul_length (fun r hr => ((BinaryLookahead.reduceShape f).1 r hr).1.le)
  have enough : src.length + 32 ≤ k := by dsimp [src,k,budget]; omega
  change (image extra f).vars.toFinset.card ≤ 20*k
  rw [names]
  change g.vars.toFinset.card ≤ fenceSize cap + src.numVars at varsBound
  dsimp [cap,autarkyCap,fenceSize] at varsBound
  omega

theorem image_fraction_full (extra : Nat) (f : CNF Nat) {d : Nat}
    (small : 20*d < (image extra f).numVars) : degreeHull d (image extra f) = ⊤ := by
  have upper := image_names_bound extra f
  exact parity_full (show d < budget extra f by omega) _

theorem image_fixed_full (d : Nat) (f : CNF Nat) : degreeHull d (image d f) = ⊤ :=
  parity_full (by unfold budget; omega) _

theorem image_no_small_autarky (extra : Nat) (f : CNF Nat) :
    AutarkyWidth.NoSmallAutarky (image extra f) ((image extra f).numVars / 10) := by
  intro assigned value inside nonempty safe
  let src := BinaryLookahead.reduce f
  let k := budget extra f
  have names : (image extra f).vars = (autarkyPad (2*k) src).vars := PolarityChange.vars_formula _ _
  rw [names] at inside
  have wide := autarkyPad_no_small (2*k) src assigned (PolarityChange.assignment parityMask value)
    inside nonempty (PolarityChange.autarky_to_original safe)
  have upper := image_names_bound extra f
  change (image extra f).numVars ≤ 20*k at upper
  omega

theorem image_uniform_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => image p.1 p.2) (encPair encUnary encCNF) encCNF := by
  have lengthSrc : ComputableInPolyTime (fun f : CNF Nat => (BinaryLookahead.reduce f).length)
      encCNF encUnary := (length_list BatchBinary.encRow).comp BinaryLookahead.reduce_poly
  have limit : ComputableInPolyTime (fun p : Nat × CNF Nat => budget p.1 p.2)
      (encPair encUnary encCNF) encUnary :=
    unary_add' (unary_add' (lengthSrc.comp (snd encUnary encCNF)) (fst encUnary encCNF)) (const 32)
  exact parity_image_poly.comp (limit.prod (BinaryLookahead.reduce_poly.comp (snd encUnary encCNF)))

theorem image_poly (extra : Nat) : ComputableInPolyTime (image extra) encCNF encCNF := by
  have lengthSrc : ComputableInPolyTime (fun f : CNF Nat => (BinaryLookahead.reduce f).length)
      encCNF encUnary := (length_list BatchBinary.encRow).comp BinaryLookahead.reduce_poly
  have fixed : ComputableInPolyTime (fun _ : CNF Nat => extra) encCNF encUnary := const extra
  have limit : ComputableInPolyTime (budget extra) encCNF encUnary :=
    unary_add' (unary_add' lengthSrc fixed) (const 32)
  exact parity_image_poly.comp (limit.prod BinaryLookahead.reduce_poly)

def Promised (d : Nat) (f : CNF Nat) : Prop :=
  DistinctThree f ∧ PureSweep.BothSigns f ∧
  Components.blocks (CanonicalResidual.encode f) = {CanonicalResidual.vars (CanonicalResidual.encode f)} ∧
  AutarkyWidth.NoSmallAutarky f (f.numVars / 10) ∧ degreeHull d f = ⊤ ∧
  ∀ e, 20*e < f.numVars → degreeHull e f = ⊤

theorem image_promised (d : Nat) (f : CNF Nat) : Promised d (image d f) :=
  ⟨image_shape d f,image_both d f,image_connected d f,image_no_small_autarky d f,image_fixed_full d f,
    fun _ => image_fraction_full d f⟩

def MomentSAT (d : Nat) : Set (CNF Nat) := {f | Promised d f ∧ f.Satisfiable}

theorem connected_full_hull_hard (d : Nat) : NPHard encCNF (MomentSAT d) :=
  ThreeSAT_npHard.trans ⟨image d,image_poly d,fun f =>
    ⟨fun yes => ⟨image_promised d f,(image_sat d f).mpr yes⟩,fun yes => (image_sat d f).mp yes.2⟩⟩

end CanonicalResidual.PinSummary.MomentBall.Connected
