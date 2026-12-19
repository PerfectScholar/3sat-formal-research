import ResidualAffineSignalExteriorSupportCliqueCoreEncodingNative

/-! On an exterior consisting only of opposite-choice denials, completing
each paired coordinate to exactly one choice preserves every positive hit.
The demanded rows can thus be written directly as signed clauses. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient

open Cslib Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open Lower (rail rail_coordinate)
open Encoding (denial board board_exact)
open CanonicalResidual.ConflictTransversal (Meets)

set_option maxRecDepth 7900
set_option maxHeartbeats 5400000

def keyOf (row : Clause Nat) : Nat := (row.headD (0,false)).1 / 2

def paired (row : Clause Nat) : Bool :=
  let expected := denial (keyOf row)
  (row == expected) || (row.reverse == expected)

def pairedKeys (q : Source) : Names := q.1.map keyOf

def signed (x : Nat) : Literal Nat := (x/2,x%2 == 1)

def signedRow (row : Names) : Clause Nat := (row.map signed).dedup

def tautology (row : Clause Nat) : Bool := row.any fun l => row.contains (l.1,!l.2)

def discharged (p : Names × Clause Nat) : Bool :=
  (p.2.any fun l => !p.1.contains l.1) || tautology p.2

def quotient (p : Names × Demands) : CNF Nat :=
  (p.2.map signedRow).filter fun row => !discharged (p.1,row)

def compile (q : Source) : Option (CNF Nat) :=
  if q.1.all paired then some (quotient (pairedKeys q,q.2)) else none

def lifted (ns : Names) (a : Nat → Bool) (x : Nat) : Bool :=
  if ns.contains (signed x).1 then (a (signed x).1 == (signed x).2) else true

def decoded (a : Nat → Bool) (i : Nat) : Bool := a (rail i true)

theorem signed_rail (i : Nat) (b : Bool) : signed (rail i b) = (i,b) := by
  unfold signed
  rw [rail_coordinate]
  cases b <;> simp [rail]

theorem rail_signed (x : Nat) : rail (signed x).1 (signed x).2 = x := by
  unfold signed rail
  by_cases odd : x%2 = 1
  · have digit : (x%2 == 1) = true := beq_iff_eq.mpr odd
    simp only [digit,ite_true]
    omega
  · have digit : (x%2 == 1) = false := Bool.eq_false_iff.mpr (fun yes => odd (beq_iff_eq.mp yes))
    simp only [digit,Bool.false_eq_true,ite_false,Nat.add_zero]
    omega

theorem paired_iff (r : Clause Nat) : paired r = true ↔ r = denial (keyOf r) ∨ r.reverse = denial (keyOf r) := by
  simp only [paired,Bool.or_eq_true,beq_iff_eq]

theorem board_models {q : Source} (ready : q.1.all paired = true) (a : Nat → Bool) :
    q.1.eval a = true ↔ (board (pairedKeys q)).eval a = true := by
  have oneRow (r : Clause Nat) (used : r ∈ q.1) : r.eval a = true ↔ (denial (keyOf r)).eval a = true := by
    rcases (paired_iff r).mp (List.all_eq_true.mp ready r used) with equal | reversed
    · rw [← equal]
    · rw [← reversed,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
      simp only [List.mem_reverse]
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [board,pairedKeys,List.map_map,List.forall_mem_map,Function.comp_def]
  exact ⟨fun h r used => (oneRow r used).mp (h r used),fun h r used => (oneRow r used).mpr (h r used)⟩

theorem lifted_board (ns : Names) (a : Nat → Bool) : (board ns).eval (lifted ns a) = true := by
  apply (board_exact _ _).mpr
  intro i used
  have inside := List.contains_iff_mem.mpr used
  simp only [lifted,signed_rail,inside,ite_true,beq_iff_eq]
  cases a i <;> decide

theorem lifted_decodes {ns : Names} (a : Nat → Bool) {i : Nat} (used : i ∈ ns) : decoded (lifted ns a) i = a i := by
  simp [decoded,lifted,signed_rail,used]

theorem completed_keeps {ns : Names} {a : Nat → Bool} (valid : (board ns).eval a = true) {x : Nat} (yes : a x = true) :
    lifted ns (decoded a) x = true := by
  by_cases inside : (signed x).1 ∈ ns
  · have eq := congrArg a (rail_signed x)
    cases how : (signed x).2 with
    | true =>
      rw [how] at eq
      have old : decoded a (signed x).1 = true := eq.trans yes
      simp [lifted,inside,how,old]
    | false =>
      rw [how] at eq
      have old : a (rail (signed x).1 false) = true := eq.trans yes
      have low : decoded a (signed x).1 = false :=
        Bool.eq_false_iff.mpr (fun high => (board_exact _ _).mp valid _ inside ⟨old,high⟩)
      simp [lifted,inside,how,low]
  · simp [lifted,inside]

theorem signedRow_mem {row : Names} {l : Literal Nat} : l ∈ signedRow row ↔ ∃ x ∈ row,signed x = l := by
  simp only [signedRow,List.mem_dedup,List.mem_map]

private theorem tautology_valid {row : Clause Nat} (always : tautology row = true) (a : Nat → Bool) : row.eval a = true := by
  obtain ⟨l,used,opposite⟩ := List.any_eq_true.mp always
  have present := List.contains_iff_mem.mp opposite
  cases sign : l.2 <;> cases bit : a l.1
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,bit.trans sign.symm⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(l.1,!l.2),present,by simp [bit,sign]⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(l.1,!l.2),present,by simp [bit,sign]⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,bit.trans sign.symm⟩

private theorem discharged_valid {ns row : Names} (removed : discharged (ns,signedRow row) = true) (a : Nat → Bool) :
    ∃ x ∈ row,lifted ns a x = true := by
  rcases Bool.or_eq_true_iff.mp removed with unbound | taut
  · obtain ⟨l,seen,off⟩ := List.any_eq_true.mp unbound
    obtain ⟨x,used,eq⟩ := signedRow_mem.mp seen
    have absent : l.1 ∉ ns := by simpa using off
    exact ⟨x,used,by simp [lifted,eq,absent]⟩
  · obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp (tautology_valid taut a)
    obtain ⟨x,used,eq⟩ := signedRow_mem.mp seen
    exact ⟨x,used,by simp [lifted,eq,yes]⟩

private theorem keptOwners {ns : Names} {row : Clause Nat} (kept : !discharged (ns,row) = true) (l : Literal Nat)
    (used : l ∈ row) : l.1 ∈ ns := by
  by_contra absent
  have off : ns.contains l.1 = false := Bool.eq_false_iff.mpr (fun h => absent (List.contains_iff_mem.mp h))
  have mark : row.any (fun v => !ns.contains v.1) = true := List.any_eq_true.mpr ⟨l,used,by rw [off]; rfl⟩
  have discarded : discharged (ns,row) = true := Bool.or_eq_true_iff.mpr (.inl mark)
  rw [discarded] at kept
  contradiction

theorem quotient_eval (ns : Names) (demands : Demands) (a : Nat → Bool) :
    (quotient (ns,demands)).eval a = true ↔ Meets (lifted ns a) demands := by
  constructor
  · intro valid row used
    by_cases erased : discharged (ns,signedRow row) = true
    · exact discharged_valid erased a
    · have kept : signedRow row ∈ quotient (ns,demands) := List.mem_filter.mpr
        ⟨List.mem_map_of_mem used,by simp [erased]⟩
      obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid _ kept)
      obtain ⟨x,source,eq⟩ := signedRow_mem.mp seen
      exact ⟨x,source,by simp [lifted,eq,yes]⟩
  · intro hits
    apply (CNF.eval_eq_true_iff ..).mpr
    intro clause used
    obtain ⟨mapped,kept⟩ := List.mem_filter.mp used
    obtain ⟨row,seen,rfl⟩ := List.mem_map.mp mapped
    obtain ⟨x,found,yes⟩ := hits row seen
    have member : signed x ∈ signedRow row := signedRow_mem.mpr ⟨x,found,rfl⟩
    have inside := keptOwners kept (signed x) member
    exact (Clause.eval_eq_true_iff ..).mpr ⟨signed x,member,by simpa [lifted,inside] using yes⟩

def Projects (q : Source) (a : Nat → Bool) : Prop :=
  ∃ raw : Nat → Bool,q.1.eval raw = true ∧ Meets raw q.2 ∧ ∀ i ∈ pairedKeys q,decoded raw i = a i

theorem quotient_vars (p : Names × Demands) : (quotient p).vars ⊆ p.1 := by
  intro x used
  obtain ⟨r,seen,sign,inRow⟩ := CNF.mem_vars.mp used
  obtain ⟨_,kept⟩ := List.mem_filter.mp seen
  exact keptOwners kept (x,sign) inRow

theorem compile_pointwise {q : Source} {f : CNF Nat} (ready : compile q = some f) (a : Nat → Bool) :
    f.eval a = true ↔ Projects q a := by
  unfold compile at ready
  split at ready
  · rename_i valid
    cases Option.some.inj ready
    constructor
    · intro hit
      exact ⟨lifted (pairedKeys q) a,(board_models valid _).mpr (lifted_board _ _),
        (quotient_eval _ _ _).mp hit,fun _ used => lifted_decodes a used⟩
    · rintro ⟨raw,model,hits,same⟩
      have complete : Meets (lifted (pairedKeys q) (decoded raw)) q.2 := by
        intro row seen
        obtain ⟨x,used,yes⟩ := hits row seen
        exact ⟨x,used,completed_keeps ((board_models valid _).mp model) yes⟩
      exact (CNF.eval_congr (fun x hx => same x (quotient_vars _ hx))).symm.trans ((quotient_eval _ _ _).mpr complete)
  · contradiction

theorem compile_sat {q : Source} {f : CNF Nat} (ready : compile q = some f) : f.Satisfiable ↔ realizes q := by
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨raw,model,hits,_⟩ := (compile_pointwise ready a).mp valid
    exact ⟨raw,model,hits⟩
  · rintro ⟨raw,model,hits⟩
    exact ⟨decoded raw,(compile_pointwise ready _).mpr ⟨raw,model,hits,fun _ _ => rfl⟩⟩

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.PolarQuotient
