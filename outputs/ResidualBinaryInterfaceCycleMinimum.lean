import ResidualBinaryInterfaceCycle

/-! Every incident row is necessary to exclude the false-false boundary phase. -/
namespace CanonicalResidual.BinaryInterface.OddCycle

open Cslib.Logic.PL

private def successor (k i : Nat) : Nat := if i = 2*k then 0 else i+1

private def guardName (k i : Nat) : Nat := if i = 2*k then 1 else 0

def row (k i : Nat) (s : Bool) : Clause Nat :=
  [(guardName k i,true),(name i,s),(name (successor k i),s)]

theorem row_in_body {k i : Nat} (limit : i ≤ 2*k) (s : Bool) : row k i s ∈ body k := by
  by_cases last : i = 2*k
  · subst i
    apply List.mem_append_right
    cases s <;> simp [row,guardName,successor,edge]
  · have earlier : i < 2*k := by omega
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr earlier,?_⟩
    cases s <;> simp [row,guardName,successor,last,edge]

theorem body_row_index {k : Nat} {r : Clause Nat} (used : r ∈ body k) :
    ∃ i ≤ 2*k, ∃ s, r = row k i s := by
  rcases List.mem_append.mp used with earlier | closing
  · obtain ⟨i,hi,seen⟩ := List.mem_flatMap.mp earlier
    have limit := List.mem_range.mp hi
    have notLast : i ≠ 2*k := by omega
    simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨i,limit.le,true,by simp [row,guardName,successor,notLast]⟩
    · exact ⟨i,limit.le,false,by simp [row,guardName,successor,notLast]⟩
  · simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at closing
    rcases closing with rfl | rfl
    · exact ⟨2*k,le_rfl,true,by simp [row,guardName,successor]⟩
    · exact ⟨2*k,le_rfl,false,by simp [row,guardName,successor]⟩

private def shade (cut i : Nat) : Bool := decide ((if cut < i then i-1 else i)%2 = 1)

private theorem adjacent_parity (n : Nat) : ¬ (n%2 = 1 ↔ (n+1)%2 = 1) := by omega

private theorem shades_agree {k cut i : Nat} (cutInside : cut ≤ 2*k) (iInside : i ≤ 2*k) :
    shade cut i = shade cut (successor k i) ↔ i = cut := by
  unfold shade successor
  rw [decide_eq_decide]
  by_cases last : i = 2*k
  · subst i
    by_cases closing : cut = 2*k
    · subst cut
      simp
    · have lt : cut < 2*k := by omega
      have prev : (2*k-1)+1 = 2*k := by omega
      have adj := adjacent_parity (2*k-1)
      rw [prev] at adj
      have even : (2*k)%2 ≠ 1 := by omega
      have odd : (2*k-1)%2 = 1 := by tauto
      simp [lt,odd,Ne.symm closing]
  · simp only [last,ite_false]
    by_cases equal : i = cut
    · subst cut
      simp
    · by_cases after : cut < i
      · have next : cut < i+1 := by omega
        have add : (i-1)+1 = i := by omega
        have adj := adjacent_parity (i-1)
        rw [add] at adj
        simpa [after,next,equal] using adj
      · have next : ¬ cut < i+1 := by omega
        simpa [after,next,equal] using adjacent_parity i

private def paint (reference missing x : Bool) : Bool := if x = reference then !missing else missing

private theorem paint_injective (reference missing : Bool) : Function.Injective (paint reference missing) := by
  intro x y
  cases reference <;> cases missing <;> cases x <;> cases y <;> decide

def omissionWitness (cut : Nat) (missing : Bool) (v : Nat) : Bool :=
  if v < 10 then decide (2 ≤ v)
  else paint (shade cut cut) missing (shade cut (v-10))

private theorem witness_at (cut : Nat) (missing : Bool) (i : Nat) :
    omissionWitness cut missing (name i) = paint (shade cut cut) missing (shade cut i) := by
  simp [omissionWitness,name,show ¬ 10+i < 10 by omega]

private theorem witness_guard (k cut i : Nat) (missing : Bool) :
    omissionWitness cut missing (guardName k i) = false := by
  unfold guardName
  split <;> rfl

private theorem row_eval (k i : Nat) (s : Bool) (a : Nat → Bool) :
    (row k i s).eval a = true ↔
      a (guardName k i) = true ∨ a (name i) = s ∨ a (name (successor k i)) = s := by
  simp [row,Clause.eval_cons]

theorem omission_eval {k cut i : Nat} (cutInside : cut ≤ 2*k) (iInside : i ≤ 2*k)
    (missing s : Bool) :
    (row k i s).eval (omissionWitness cut missing) = true ↔ i ≠ cut ∨ s ≠ missing := by
  rw [row_eval,witness_guard,witness_at,witness_at]
  by_cases equal : i = cut
  · subst i
    have same := (shades_agree cutInside cutInside).mpr rfl
    cases missing <;> cases s <;> simp [paint,← same]
  · have different : paint (shade cut cut) missing (shade cut i) ≠
        paint (shade cut cut) missing (shade cut (successor k i)) :=
      fun h => equal ((shades_agree cutInside iInside).mp (paint_injective _ _ h))
    simp only [Bool.false_eq_true,false_or,equal,ne_eq,not_false_eq_true,true_or,iff_true]
    generalize left : paint (shade cut cut) missing (shade cut i) = a at different ⊢
    generalize right : paint (shade cut cut) missing (shade cut (successor k i)) = b at different ⊢
    cases a <;> cases b <;> cases s <;> simp_all

theorem witness_frame (cut : Nat) (missing : Bool) : frame.eval (omissionWitness cut missing) = true := by
  have low : frame.vars.all (fun v => decide (v < 10)) = true := by decide
  have agree : ∀ v ∈ frame.vars, omissionWitness cut missing v = decide (2 ≤ v) :=
    fun v hv => by simp [omissionWitness,of_decide_eq_true (List.all_eq_true.mp low v hv)]
  exact (CNF.eval_congr agree).trans (by decide)

def excludesFalseFalse (f : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, a 0 = false → a 1 = false → f.eval a ≠ true

theorem full_excludes {k : Nat} (positive : 0 < k) : excludesFalseFalse (frame ++ body k) := by
  intro a zero one good
  have yes : (body k).eval a = true := by
    rw [CNF.eval_append,Bool.and_eq_true] at good
    exact good.2
  have phase := (body_exact positive a).mp ⟨a,fun _ _ => rfl,yes⟩
  simp [zero,one] at phase

theorem omission_extends {k : Nat} {g : CNF Nat} (subset : g ⊆ body k)
    {r : Clause Nat} (used : r ∈ body k) (absent : r ∉ g) :
    ∃ a : Nat → Bool, a 0 = false ∧ a 1 = false ∧ (frame ++ g : CNF Nat).eval a = true := by
  obtain ⟨cut,cutInside,missing,rfl⟩ := body_row_index used
  refine ⟨omissionWitness cut missing,rfl,rfl,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨witness_frame cut missing,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c present
  obtain ⟨i,iInside,s,rfl⟩ := body_row_index (subset present)
  apply (omission_eval cutInside iInside missing s).mpr
  by_cases eq : i = cut
  · right
    intro sign
    exact absent (by simpa [eq,sign] using present)
  · exact Or.inl eq

theorem needs_every_row {k : Nat} {g : CNF Nat} (subset : g ⊆ body k)
    (excludes : excludesFalseFalse (frame ++ g)) : body k ⊆ g := by
  intro r used
  by_contra absent
  obtain ⟨a,zero,one,model⟩ := omission_extends subset used absent
  exact excludes a zero one model

private theorem indexed_row_injective (k : Nat) :
    Function.Injective (fun p : Fin (2*k+1) × Bool => row k p.1.val p.2) := by
  intro p q eq
  have lit : (name p.1.val,p.2) = (name q.1.val,q.2) :=
    congrArg (fun r : Clause Nat => r.getD 1 (0,false)) eq
  have sameName : name p.1.val = name q.1.val := congrArg Prod.fst lit
  unfold name at sameName
  exact Prod.ext (Fin.ext (by omega)) (congrArg (fun l : Literal Nat => l.2) lit)

theorem minimum_incident_rows {k : Nat} {g : CNF Nat} (subset : g ⊆ body k)
    (excludes : excludesFalseFalse (frame ++ g)) : 4*k+2 ≤ g.length := by
  let rows := Finset.univ.image (fun p : Fin (2*k+1) × Bool => row k p.1.val p.2)
  have includes : rows ⊆ g.toFinset := by
    intro r hr
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
    have bound := p.1.isLt
    exact List.mem_toFinset.mpr (needs_every_row subset excludes (row_in_body (by omega) p.2))
  have size : rows.card = 4*k+2 := by
    unfold rows
    rw [Finset.card_image_of_injective _ (indexed_row_injective k),Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    omega
  rw [← size]
  exact (Finset.card_le_card includes).trans (List.toFinset_card_le g)

end CanonicalResidual.BinaryInterface.OddCycle

#print axioms CanonicalResidual.BinaryInterface.OddCycle.full_excludes
#print axioms CanonicalResidual.BinaryInterface.OddCycle.omission_extends
#print axioms CanonicalResidual.BinaryInterface.OddCycle.minimum_incident_rows
