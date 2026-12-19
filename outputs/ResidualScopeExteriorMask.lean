import ResidualScopeExteriorRecognition
import CslibFrontier.Computability.PolyTime.BitString.SmallBias
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! A common deterministic mask table exposes every bounded exterior obstruction. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL Cslib.BitString
open scoped BigOperators Cslib.Probability.PMF
open MomentBall (frame readName rank readName_injective readName_mem readName_rank)

def precision (q : Nat) : Nat := 2^(2*q+2)

theorem powering_masks_hit (n q : Nat) (pins : Finset (Fin n)) (small : pins.card ≤ q)
    (target : Fin n → Bool) :
    ∃ word ∈ poweringMasks n (precision q), ∀ i ∈ pins, word.getD i.val false = target i := by
  classical
  let rows := poweringMasks n (precision q)
  have kpos : 0 < precision q := by unfold precision; positivity
  have nonempty : 0 < rows.length := by
    change 0 < (poweringMasks n (precision q)).length
    rw [(poweringMasks_size ..).1]
    positivity
  let _ : NeZero rows.length := ⟨Nat.ne_of_gt nonempty⟩
  let read (i : Fin rows.length) : Fin n → Bool := ofList n (rows.getD i.val [])
  let raw := (Cslib.Probability.PMF.uniformOfFintype (Fin rows.length)).map read
  let marginal := raw.map pins.restrict
  let uniform := Cslib.Probability.PMF.uniformOfFintype (pins → Bool)
  let pattern := pins.restrict target
  have bias : IsSmallBias (1 / (precision q : ℝ)) raw :=
    isSmallBias_poweringMasks n kpos
  have near : dist marginal uniform ≤ Real.sqrt ((2 : ℝ)^pins.card - 1) * (1 / (precision q : ℝ)) / 2 :=
    (bias.isKWiseSmallBias q).dist_map_restrict_le small
  by_contra missing
  have absent : marginal pattern = 0 := by
    by_contra nz
    obtain ⟨x,hx,equal⟩ := (_root_.PMF.mem_support_map_iff pins.restrict raw pattern).mp
      ((_root_.PMF.mem_support_iff ..).mpr nz)
    obtain ⟨i,_,rfl⟩ := (_root_.PMF.mem_support_map_iff read _ x).mp hx
    apply missing
    refine ⟨rows.getD i.val [],?_,?_⟩
    · change rows.getD i.val [] ∈ rows
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem i.isLt
    · intro j on
      exact congrFun equal (⟨j,on⟩ : pins)
  let scale : ℝ := (2 : ℝ)^q
  have pos : 0 < scale := by dsimp [scale]; positivity
  have one : 1 ≤ scale := one_le_pow₀ (by norm_num)
  have widths : (2 : ℝ)^pins.card ≤ scale := pow_le_pow_right₀ (by norm_num) small
  have sqrt : Real.sqrt ((2 : ℝ)^pins.card - 1) ≤ scale := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨pos.le,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr one) pos.le]
  have mass : (uniform pattern).toReal = 1 / (2 : ℝ)^pins.card := by
    simp [uniform,Cslib.Probability.PMF.uniformOfFintype_apply,div_eq_mul_inv]
  have atom : 1 / scale ≤ (uniform pattern).toReal := by
    rw [mass]
    exact one_div_le_one_div_of_le (by positivity) widths
  have oneSummand : (uniform pattern).toReal ≤
      ∑ x : pins → Bool, |(marginal x).toReal - (uniform x).toReal| := by
    have le := Finset.single_le_sum (f := fun x : pins → Bool =>
      |(marginal x).toReal - (uniform x).toReal|) (fun _ _ => abs_nonneg _) (Finset.mem_univ pattern)
    simpa only [abs_sub_comm,abs_of_nonneg ENNReal.toReal_nonneg,abs_neg,abs_zero,ENNReal.toReal_zero,
      absent,zero_sub,sub_zero] using le
  have lower : (1 / scale) / 2 ≤ dist marginal uniform := by
    rw [Cslib.Probability.PMF.dist_eq]
    exact div_le_div_of_nonneg_right (atom.trans oneSummand) (by norm_num)
  have K : (precision q : ℝ) = 4 * scale^2 := by
    calc
      _ = (2:ℝ)^(q*2+2) := by
        rw [precision,show 2*q+2 = q*2+2 by omega]
        norm_cast
      _ = _ := by rw [pow_add,pow_mul]; norm_num [scale]; ring
  have upper : dist marginal uniform ≤ scale * (1 / (precision q : ℝ)) / 2 := by
    apply near.trans
    gcongr
  rw [K,show scale * (1 / (4 * scale^2)) / 2 = (1 / scale) / 8 by field_simp; norm_num] at upper
  have positive : 0 < 1 / scale := by positivity
  linarith

def paint (vars : List Nat) (bits : List Bool) : List Nat :=
  ((vars.zip bits).filter Prod.snd).map Prod.fst

theorem paint_map (vars : List Nat) (a : Nat → Bool) : paint vars (vars.map a) = vars.filter a := by
  induction vars with
  | nil => rfl
  | cons v rest ih =>
    cases bit : a v <;> simp [paint,bit,paint] at ih ⊢
    · exact ih
    · rw [ih]

theorem mem_paint_iff {vars : List Nat} {bits : List Bool} {v : Nat} :
    v ∈ paint vars bits ↔ ∃ i : Nat, vars[i]? = some v ∧ bits[i]? = some true := by
  constructor
  · intro present
    obtain ⟨⟨u,b⟩,used,rfl⟩ := List.mem_map.mp present
    obtain ⟨hit,eq⟩ := List.mem_filter.mp used
    change b = true at eq
    subst b
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hit
    exact ⟨i,List.getElem?_zip_eq_some.mp atIndex⟩
  · rintro ⟨i,hx,hb⟩
    have hit : (v,true) ∈ vars.zip bits := List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr ⟨hx,hb⟩⟩
    exact List.mem_map.mpr ⟨(v,true),List.mem_filter.mpr ⟨hit,rfl⟩,rfl⟩

theorem paint_subset (vars : List Nat) (bits : List Bool) : paint vars bits ⊆ vars := by
  intro v h
  obtain ⟨i,atIndex,_⟩ := mem_paint_iff.mp h
  exact List.mem_iff_getElem?.mpr ⟨i,atIndex⟩

theorem paint_bit {vars : List Nat} (distinct : vars.Nodup) (bits : List Bool) (i : Fin vars.length) :
    (paint vars bits).contains vars[i.val] = bits.getD i.val false := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,mem_paint_iff,List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨j,hj,bit⟩
    obtain ⟨bound,read⟩ := List.getElem?_eq_some_iff.mp hj
    have same : j = i.val := distinct.getElem_inj.mp read
    rw [← same,bit]
    rfl
  · intro yes
    refine ⟨i.val,List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩,?_⟩
    cases status : bits[i.val]? <;> simp_all

def exteriorMasks (k : Nat) (f : CNF Nat) : List (List Nat) :=
  (poweringMasks f.distinctVars.length k).map (paint f.distinctVars)

theorem exteriorMasks_count (k : Nat) (f : CNF Nat) :
    (exteriorMasks k f).length ≤ 4 * (f.numVars*k+1)^2 := by
  simpa only [exteriorMasks,List.length_map,CNF.length_distinctVars] using (poweringMasks_size f.numVars k).2.1

theorem exteriorMasks_hit {q : Nat} {f : CNF Nat} {trace : List Nat}
    (small : trace.length ≤ q) (live : trace ⊆ f.distinctVars) (a : Nat → Bool) :
    ∃ x ∈ exteriorMasks (precision q) f, ∀ v ∈ trace, x.contains v = a v := by
  classical
  let pins : Finset (Fin (frame f).length) := Finset.univ.filter (fun i => readName f i ∈ trace)
  have used (i : pins) : readName f i.val ∈ trace := (Finset.mem_filter.mp i.property).2
  let labels (i : pins) : ↑trace.toFinset := ⟨readName f i.val,List.mem_toFinset.mpr (used i)⟩
  have one : Function.Injective labels := fun i j eq =>
    Subtype.ext (readName_injective f (congrArg Subtype.val eq))
  have count := Fintype.card_le_of_injective labels one
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have tiny := count.trans ((List.toFinset_card_le trace).trans small)
  obtain ⟨bits,mem,exact_⟩ := powering_masks_hit _ q pins tiny (fun i => a (readName f i))
  refine ⟨paint (frame f) bits,List.mem_map.mpr ⟨bits,mem,rfl⟩,?_⟩
  intro v seen
  have fit := live seen
  let i := rank f fit
  have atName : readName f i = v := readName_rank f fit
  have atPin : i ∈ pins := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [atName]⟩
  have agrees := (paint_bit f.nodup_distinctVars bits i).trans (exact_ i atPin)
  change (paint (frame f) bits).contains (readName f i) = a (readName f i) at agrees
  rwa [atName] at agrees

theorem mask_failure_iff {f : CNF Nat} {s : List Nat} {d : Nat} (wide : WidthThree f)
    (size : s.length ≤ d) :
    (∃ a : Nat → Bool, Fails f s a) ↔
      ∃ row ∈ exteriorMasks (precision (footprint d)) f, Fails f s row.contains := by
  constructor
  · rintro ⟨a,bad⟩
    obtain ⟨trace,len,live,_,locked⟩ := failed_exterior_has_trace wide bad
    have grows : footprint s.length ≤ footprint d := by unfold footprint; gcongr
    obtain ⟨row,sees,match_⟩ := exteriorMasks_hit (len.trans grows) live a
    exact ⟨row,sees,locked row.contains match_⟩
  · rintro ⟨row,_,fails⟩
    exact ⟨row.contains,fails⟩

end CanonicalResidual.PinSummary.ExteriorScope
