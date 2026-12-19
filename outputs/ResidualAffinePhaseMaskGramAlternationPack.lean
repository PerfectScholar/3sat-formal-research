import ResidualAffinePhaseMaskGramAlternationNative

/-! Turn every verified chain back into a signed table that agrees pointwise
with the source. On arbitrary integer tables a successful result is sound;
the completeness statement assumes a Boolean table. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open Cofactor (Assignment)

def signedEntry (p : Equations × Nat) : Entry :=
  (p.1,if p.2 % 2 = 0 then 1 else -1)

def signed (xs : Levels) (i : Nat := 0) : Table := (xs.zipIdx i).map signedEntry

theorem signed_length (xs : Levels) (i : Nat) : (signed xs i).length = xs.length := by
  simp [signed]

private theorem signed_cons (H : Equations) (tail : Levels) (i : Nat) :
    signed (H::tail) i = signedEntry (H,i) :: signed tail (i+1) := by
  simp [signed,List.zipIdx_cons]

theorem collect_value {ts : Table} {n : Nat} {P : Equations} {flip initial : Bool}
    {xs : Levels} (hit : collect ts n P flip initial = some xs) (i : Nat) (a : Assignment) :
    value a (signed xs i) =
      (if i % 2 = 0 then 1 else -1) * value a (region ts P flip) := by
  induction n generalizing P flip initial xs i with
  | zero =>
    cases h : Support.hull (region ts P flip) with
    | none =>
      have e : xs = [] := by simpa [collect,h,eq_comm] using hit
      subst xs
      rw [(Support.hull_none _).mp h a]
      simp [signed,value]
    | some H => simp [collect,h] at hit
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none =>
      have e : xs = [] := by simpa [collect,h,eq_comm] using hit
      subst xs
      rw [(Support.hull_none _).mp h a]
      simp [signed,value]
    | some H =>
      by_cases stall : (!initial && same H P) = true
      · simp [collect,h,stall] at hit
      · obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [collect,h,stall] using hit)
        rw [signed_cons]
        change value a ([signedEntry (H,i)] ++ signed tail (i+1)) = _
        rw [value_append,value_single,ih found,region_split h a]
        by_cases even : i % 2 = 0
        · have odd : (i+1) % 2 ≠ 0 := by omega
          simp [signedEntry,even,odd]
          omega
        · have next : (i+1) % 2 = 0 := by omega
          simp [signedEntry,even,next]
          omega

def pack (ts : Table) : Option Table := (recover ts).map fun xs => signed xs

theorem pack_value {ts out : Table} (hit : pack ts = some out) (a : Assignment) :
    value a out = value a ts := by
  obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have inside : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  have law := collect_value
    (show collect ts ((Support.names ts).length + 2) [] false true = some xs from found) 0 a
  simpa [region_on ts false inside] using law

private abbrev G := encSystem
private abbrev U := encUnary

private theorem signed_poly : ComputableInPolyTime (fun xs : Levels => signed xs)
    (encList G) encTable := by
  let i := snd G U
  let rem := unary_mod.comp (i.prod (const 2))
  let even := beq rem (const 0)
  have coef := even.ite (const (1 : Int) (encOut := encIntBin)) (const (-1 : Int))
  have row : ComputableInPolyTime signedEntry (encPair G U) encEntry := by
    exact ((fst G U).prod coef).of_enc_eq (fun x => by simp [signedEntry,Function.comp_apply])
  exact (map row).comp (zipIdx G)

theorem pack_poly : ComputableInPolyTime pack encTable (encOption encTable) :=
  optionMapWithInput (f := fun (_ : Table) xs => signed xs) recover_poly
    (signed_poly.comp (snd encTable (encList G)))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
