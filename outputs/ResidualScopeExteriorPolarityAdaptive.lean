import ResidualScopeExteriorPolarityNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-! A single machine computes its own exterior assignment budget. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Polarity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev K := encList encNat
private abbrev Q := encPair encCNF K
private abbrev P := encPair Q K
private abbrev U := encUnary
private abbrev UP := encPair U P

def parameter (q : Query) : Nat := (bipolar q.1 q.2).length

def adaptive (q : Query) : Option Bool :=
  let prep := prepare q
  checkPrepared (2^prep.2.length) prep

theorem adaptive_eq_check (q : Query) : adaptive q = check (2^parameter q) q := by
  simp [adaptive,check,parameter]

theorem adaptive_ready (q : Query) :
    (adaptive q).isSome = true ↔ binaryInside (prepare q).1.1 q.2 = true := by
  rw [adaptive_eq_check,check_ready]
  simp [parameter]

theorem adaptive_exact (q : Query) (answer : Bool) (returned : adaptive q = some answer) :
    answer = true ↔ Universal q.1 q.2 := by
  rw [adaptive_eq_check] at returned
  exact check_exact returned

def scale (r : Nat) : Nat := (r+1)*2^r+2

private theorem native_budgetedInput : ∃ d : Nat,
    ComputableInO (fun q : Query => (2^parameter q,prepare q)) Q UP
      (fun q => scale (parameter q) * ((Q q).length+1)^d)
      (fun q => scale (parameter q) * ((Q q).length+1)^d) := by
  have size : ComputableInPolyTime parameter Q U := (length_list encNat).comp bipolar_poly
  obtain ⟨d,_,sizeDegree⟩ := size.exists_degree
  obtain ⟨e,_,prepDegree⟩ := prepare_poly.exists_degree
  have raw := (ComputableInO.unary_two_pow.comp sizeDegree.inO).prod prepDegree.inO
  refine ⟨d+e,raw.mono_le ?_ ?_⟩
  · intro q
    let W := ((Q q).length+1)^(d+e)
    have pos : 0 < (Q q).length+1 := Nat.succ_pos _
    have hd : ((Q q).length+1)^d ≤ W := Nat.pow_le_pow_right pos (Nat.le_add_right _ _)
    have he : ((Q q).length+1)^e ≤ W := Nat.pow_le_pow_right pos (Nat.le_add_left _ _)
    have one : 1 ≤ W := Nat.one_le_pow _ _ pos
    change ((Q q).length+1)^d + (parameter q+1)*2^parameter q + ((Q q).length+1)^e ≤
      scale (parameter q)*W
    calc
      _ ≤ W + ((parameter q+1)*2^parameter q)*W + W :=
        Nat.add_le_add (Nat.add_le_add hd (by simpa using Nat.mul_le_mul_left ((parameter q+1)*2^parameter q) one)) he
      _ = _ := by unfold scale; ring
  · intro q
    let W := ((Q q).length+1)^(d+e)
    have pos : 0 < (Q q).length+1 := Nat.succ_pos _
    have hd : ((Q q).length+1)^d ≤ W := Nat.pow_le_pow_right pos (Nat.le_add_right _ _)
    have he : ((Q q).length+1)^e ≤ W := Nat.pow_le_pow_right pos (Nat.le_add_left _ _)
    have one : 1 ≤ W := Nat.one_le_pow _ _ pos
    change ((Q q).length+1)^d + 2^parameter q + ((Q q).length+1)^e ≤ scale (parameter q)*W
    calc
      _ ≤ W + ((parameter q+1)*2^parameter q)*W + W := by
        apply Nat.add_le_add (Nat.add_le_add hd ?_) he
        have first := Nat.le_mul_of_pos_left (2^parameter q) (Nat.succ_pos (parameter q))
        exact first.trans (by simpa using Nat.mul_le_mul_left ((parameter q+1)*2^parameter q) one)
      _ = _ := by unfold scale; ring

theorem adaptive_fpt : ∃ (a e : Nat), ComputableInO adaptive Q (encOption encBool)
    (fun q => (scale (parameter q) + ((a+1)*(scale (parameter q)+1))^e) * ((Q q).length+1)^e)
    (fun q => (scale (parameter q) + ((a+1)*(scale (parameter q)+1))^e) * ((Q q).length+1)^e) := by
  obtain ⟨d,pad⟩ := native_budgetedInput
  obtain ⟨a,len⟩ := pad.length_le_time
  obtain ⟨c,_,machine⟩ := checkPrepared_poly.exists_degree
  let E := c+d+d*c
  refine ⟨a,E,((machine.inO.comp pad).of_enc_eq (g := adaptive) (fun _ => rfl)).mono_le ?_ ?_⟩
  all_goals
    intro q
    let N := (Q q).length+1
    let S := scale (parameter q)
    let W := (UP (2^parameter q,prepare q)).length+1
    change S*N^d + W^c ≤ (S + ((a+1)*(S+1))^E)*N^E
    have pos : 0 < N := Nat.succ_pos _
    have unit : 1 ≤ N^d := Nat.one_le_pow _ _ pos
    have leWord : W ≤ (a+1)*(S+1)*N^d := by
      have h : W ≤ a*(S*N^d+1)+1 := Nat.add_le_add_right (len q) 1
      nlinarith
    have factorPos : 0 < (a+1)*(S+1) := by positivity
    have hdc : d*c ≤ E := by omega
    have hc : c ≤ E := by omega
    have hd : d ≤ E := by omega
    calc
      _ ≤ S*N^d + (((a+1)*(S+1))*N^d)^c :=
        Nat.add_le_add_left (Nat.pow_le_pow_left leWord c) _
      _ = S*N^d + ((a+1)*(S+1))^c*N^(d*c) := by rw [mul_pow,← pow_mul]
      _ ≤ S*N^E + ((a+1)*(S+1))^E*N^E := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos hd))
        (Nat.mul_le_mul (Nat.pow_le_pow_right factorPos hc) (Nat.pow_le_pow_right pos hdc))
      _ = _ := (Nat.add_mul S (((a+1)*(S+1))^E) (N^E)).symm

end CanonicalResidual.PinSummary.ExteriorScope.Polarity
