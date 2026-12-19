import ResidualTernaryBoundaryLift

/-! Six supported corners force the missing corner when only one bit is hidden. -/
namespace CanonicalResidual.TernaryMixedRelation.Lift

open Cslib.Logic.PL
open TernaryMixedRelation (Point toggle combine)

private abbrev Lifted := Point × Bool

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

def readOne (a : Lifted) (i : Fin 4) : Bool :=
  if i = 0 then a.1.1 else if i = 1 then a.1.2.1 else if i = 2 then a.1.2.2 else a.2

private def sumThree (a b c : Lifted) : Lifted := (combine a.1 b.1 c.1,(a.2 ^^ b.2) ^^ c.2)

private def six (p : Point) (bits : Point × Point) : List Lifted :=
  [(toggle p 0,bits.1.1),(toggle p 1,bits.1.2.1),(toggle p 2,bits.1.2.2),
   (toggle (opposite p) 0,bits.2.1),(toggle (opposite p) 1,bits.2.2.1),
   (toggle (opposite p) 2,bits.2.2.2)]

private def axes : List (Fin 4) := [0,1,2,3]

private theorem axes_complete (i : Fin 4) : i ∈ axes := by
  fin_cases i <;> decide

private def agrees (a b : Lifted) (i j : Fin 4) : Bool :=
  readOne a i == readOne b i && readOne a j == readOne b j

private def forces (seen : List Lifted) (a : Lifted) : Bool :=
  (seen.any fun x => seen.any fun y => seen.any fun z => sumThree x y z == a) &&
    (axes.all fun i => axes.all fun j => seen.any fun b => agrees a b i j)

private theorem six_check : ∀ p : Point, ∀ bits : Point × Point,
    (forces (six p bits) (p,false) || forces (six p bits) (p,true)) = true := by
  decide +kernel

private theorem neighbors_seen (p : Point) (i : Fin 3) :
    avoids p (toggle p i) = true ∧ avoids p (toggle (opposite p) i) = true := by
  revert p i
  decide +kernel

private theorem holds_sumThree (e : AffineSystem (Fin 4)) {x y z : Lifted}
    (hx : e.Holds (readOne x)) (hy : e.Holds (readOne y)) (hz : e.Holds (readOne z)) :
    e.Holds (readOne (sumThree x y z)) := by
  intro r hr
  have read (i : Fin 4) :
      readOne (sumThree x y z) i = (readOne x i + readOne y i) + readOne z i := by
    fin_cases i <;> rfl
  have hx' := hx r hr
  have hy' := hy r hr
  have hz' := hz r hr
  change (r.vars.map (readOne x)).sum = r.rhs at hx'
  change (r.vars.map (readOne y)).sum = r.rhs at hy'
  change (r.vars.map (readOne z)).sum = r.rhs at hz'
  change (r.vars.map (readOne (sumThree x y z))).sum = r.rhs
  rw [funext read,List.sum_map_add,List.sum_map_add,hx',hy',hz']
  cases r.rhs <;> rfl

private theorem forced_model {e : AffineSystem (Fin 4)} {f : CNF (Fin 4)} {seen : List Lifted}
    {x : Lifted} (binary : ∀ c ∈ f,c.length ≤ 2)
    (models : ∀ s ∈ seen,e.Holds (readOne s) ∧ f.eval (readOne s) = true)
    (forced : forces seen x = true) : e.Holds (readOne x) ∧ f.eval (readOne x) = true := by
  obtain ⟨affine,allPairs⟩ := Bool.and_eq_true_iff.mp forced
  obtain ⟨a,ha,rest⟩ := List.any_eq_true.mp affine
  obtain ⟨b,hb,more⟩ := List.any_eq_true.mp rest
  obtain ⟨c,hc,equal⟩ := List.any_eq_true.mp more
  refine ⟨beq_iff_eq.mp equal ▸ holds_sumThree e (models a ha).1 (models b hb).1 (models c hc).1,?_⟩
  have pair (i j : Fin 4) : ∃ s ∈ seen,readOne x i = readOne s i ∧ readOne x j = readOne s j := by
    have used := List.all_eq_true.mp (List.all_eq_true.mp allPairs i (axes_complete i)) j (axes_complete j)
    obtain ⟨s,hs,same⟩ := List.any_eq_true.mp used
    obtain ⟨atI,atJ⟩ := Bool.and_eq_true_iff.mp same
    exact ⟨s,hs,beq_iff_eq.mp atI,beq_iff_eq.mp atJ⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have short := binary r hr
  have slots : ∃ i j : Fin 4, ∀ l ∈ r,l.1 = i ∨ l.1 = j := by
    rcases r with _ | ⟨a,_ | ⟨b,tail⟩⟩
    · exact ⟨0,0,by simp⟩
    · exact ⟨a.1,a.1,by simp⟩
    · have empty : tail = [] := by simpa using short
      subst tail
      exact ⟨a.1,b.1,by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro l (rfl | rfl) <;> simp⟩
  obtain ⟨i,j,located⟩ := slots
  obtain ⟨s,hs,atI,atJ⟩ := pair i j
  have eval : r.eval (readOne x) = r.eval (readOne s) := Clause.eval_congr (fun l hl => by
    rcases located l hl with here | here
    · rw [here]; exact atI
    · rw [here]; exact atJ)
  rw [eval]
  exact (CNF.eval_eq_true_iff ..).mp (models s hs).2 r hr

/-- One hidden bit cannot separate a corner from all six corners other than its antipode. -/
theorem one_bit_forces_corner (e : AffineSystem (Fin 4)) (f : CNF (Fin 4)) (p : Point)
    (binary : ∀ r ∈ f,r.length ≤ 2)
    (cover : ∀ q,avoids p q = true → ∃ b,e.Holds (readOne (q,b)) ∧ f.eval (readOne (q,b)) = true) :
    ∃ b,e.Holds (readOne (p,b)) ∧ f.eval (readOne (p,b)) = true := by
  obtain ⟨a₀,h₀⟩ := cover _ (neighbors_seen p 0).1
  obtain ⟨a₁,h₁⟩ := cover _ (neighbors_seen p 1).1
  obtain ⟨a₂,h₂⟩ := cover _ (neighbors_seen p 2).1
  obtain ⟨b₀,k₀⟩ := cover _ (neighbors_seen p 0).2
  obtain ⟨b₁,k₁⟩ := cover _ (neighbors_seen p 1).2
  obtain ⟨b₂,k₂⟩ := cover _ (neighbors_seen p 2).2
  let bits : Point × Point := ((a₀,a₁,a₂),(b₀,b₁,b₂))
  have models (s : Lifted) (inSix : s ∈ six p bits) : e.Holds (readOne s) ∧ f.eval (readOne s) = true := by
    simp only [six,List.mem_cons,List.not_mem_nil,or_false] at inSix
    rcases inSix with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact k₀
    · exact k₁
    · exact k₂
  rcases Bool.or_eq_true_iff.mp (six_check p bits) with zero | one
  · exact ⟨false,forced_model binary models zero⟩
  · exact ⟨true,forced_model binary models one⟩

theorem one_bit_obstruction (t : Table) (p : Point) (missing : t.contains p = false)
    (surrounds : ∀ q,avoids p q = true → t.contains q = true) :
    ¬ ∃ e : AffineSystem (Fin 4), ∃ f : CNF (Fin 4), (∀ r ∈ f,r.length ≤ 2) ∧
      (∀ q,t.contains q = true ↔ ∃ b,e.Holds (readOne (q,b)) ∧ f.eval (readOne (q,b)) = true) := by
  rintro ⟨e,f,width,exact'⟩
  have hit := one_bit_forces_corner e f p width (fun q yes => (exact' q).mp (surrounds q yes))
  exact Bool.false_ne_true (missing.symm.trans ((exact' p).mpr hit))

#print axioms one_bit_forces_corner
#print axioms one_bit_obstruction

end CanonicalResidual.TernaryMixedRelation.Lift
