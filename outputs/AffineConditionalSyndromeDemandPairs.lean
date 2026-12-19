import AffineConditionalSyndromeEnvelopeReduction

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs

open Cslib Cslib.BitString

set_option maxHeartbeats 1250000

abbrev Query := Instance × (Nat × Nat) × (Bool × Bool)

def readPair (i j : Nat) (w : Bits) : Bits :=
  [w.getD i false,w.getD j false]

def project (i j : Nat) (bs : Blocks) : Blocks :=
  bs.map (List.map (readPair i j))

def wanted (q : Query) : Bits :=
  [q.2.2.1 + q.1.1.getD q.2.1.1 false,q.2.2.2 + q.1.1.getD q.2.1.2 false]

def possible (q : Query) : Bool :=
  (run 4 (wanted q) (project q.2.1.1 q.2.1.2 (MixedMatching.exceptional q.1))).getD false

private def readWord {m : Nat} (i j : Fin m) (x : Word m) : Word 2 :=
  Fin.cases (x i) (fun _ => x j)

private theorem projection_add {m : Nat} (i j : Fin m) (x y : Word m) :
    readWord i j (x+y) = readWord i j x + readWord i j y := by
  funext k
  fin_cases k <;> rfl

private theorem projection_read {m : Nat} (i j : Fin m) (w : Bits) :
    ofList 2 (readPair i.val j.val w) = readWord i j (ofList m w) := by
  funext k
  fin_cases k <;> rfl

theorem project_exact {m : Nat} (i j : Fin m) (bs : Blocks) (z : Word 2) :
    z ∈ choices 2 (project i.val j.val bs) ↔
      ∃ x ∈ choices m bs, readWord i j x = z := by
  induction bs generalizing z with
  | nil =>
    change z = 0 ↔ ∃ x, x = 0 ∧ readWord i j x = z
    have zero : readWord i j (0 : Word m) = 0 := by
      funext k
      fin_cases k <;> rfl
    simp [zero,eq_comm]
  | cons row rest ih =>
    constructor
    · rintro ⟨v,hv,p,hp,rfl⟩
      have used : v ∈ row.map (readPair i.val j.val) := hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
      obtain ⟨x,hx,rfl⟩ := (ih p).mp hp
      refine ⟨_,⟨w,hw,x,hx,rfl⟩,?_⟩
      rw [projection_add,projection_read]
    · rintro ⟨_,⟨w,hw,x,hx,rfl⟩,rfl⟩
      refine ⟨_,List.mem_map_of_mem hw,_,(ih _).mpr ⟨x,hx,rfl⟩,?_⟩
      rw [projection_add,projection_read]

private theorem two_total (t : Bits) (width : t.length = 2) (bs : Blocks) :
    ∃ bit, run 4 t bs = some bit := by
  apply run_within_cutBudget
  intro i hi
  have rank := cutRank_le (span t.length ([] ++ bs.take i).flatten) (span t.length (bs.drop i).flatten)
  rw [width] at rank ⊢
  exact Nat.pow_le_pow_right (by decide : 0 < 2) rank

private theorem parity_cancel (x y g : Bool) : x = g+y ↔ x+y=g := by
  cases x <;> cases y <;> cases g <;> decide

theorem possible_exact (q : Instance) (i j : Fin q.1.length) (u v : Bool) :
    possible (q,(i.val,j.val),(u,v)) = true ↔
      ∃ s ∈ choices q.1.length (MixedMatching.exceptional q),
        (s+ofList q.1.length q.1) i = u ∧ (s+ofList q.1.length q.1) j = v := by
  let p : Query := (q,(i.val,j.val),(u,v))
  have size : (wanted p).length = 2 := rfl
  obtain ⟨bit,done⟩ := two_total (wanted p) size
    (project i.val j.val (MixedMatching.exceptional q))
  change (run 4 (wanted p) _).getD false = true ↔ _
  rw [done,Option.getD_some,run_exact done]
  rw [size,project_exact i j]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  constructor
  · intro h
    have left := congrFun h (0 : Fin 2)
    have right := congrFun h (1 : Fin 2)
    exact ⟨(parity_cancel _ _ _).mp left,(parity_cancel _ _ _).mp right⟩
  · rintro ⟨left,right⟩
    funext k
    fin_cases k
    · exact (parity_cancel _ _ _).mpr left
    · exact (parity_cancel _ _ _).mpr right

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs
