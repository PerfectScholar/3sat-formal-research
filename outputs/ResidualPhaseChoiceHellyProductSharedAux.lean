import ResidualPhaseChoiceHellyProductRawChain

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.SharedAux

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (Gate equation)
open PhaseJoin
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open DemandRadius (Job)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def short (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def body (f : CNF Nat) : CNF Nat := f.filter short

def check (f : CNF Nat) : Bool := f.all fun r => short r || AffineCertificate.eligible f r

def highest (e : AffineEquation Nat) : Nat :=
  max (max (e.vars.getD 0 0) (e.vars.getD 1 0)) (e.vars.getD 2 0)

def hasPeer (sys : XORSAT.System) (e : AffineEquation Nat) : Bool :=
  sys.any fun r => r != e && r.vars.contains (highest e)

def canHide (j : Job) (e : AffineEquation Nat) : Bool :=
  !e.rhs && hasPeer j.1 e && !(j.2.distinctVars.contains (highest e))

def hidden (j : Job) : List Nat := ((j.1.filter (canHide j)).map highest).dedup

def extractJob (f : CNF Nat) : Job := (AffineCertificate.extract f,body f)

def run (f : CNF Nat) : Option Job :=
  if check f then
    let j := extractJob f
    some (AffineRows.project j.1 (hidden j),j.2)
  else none

private theorem original_row {r : Clause Nat} (width : r.length = 3) :
    r ∈ AffineCertificate.rows (AffineCertificate.gateAt r) := by
  rcases r with _ | ⟨⟨x,p⟩,_ | ⟨⟨y,q⟩,_ | ⟨⟨z,s⟩,rest⟩⟩⟩
  all_goals try (simp only [List.length_cons,List.length_nil] at width; omega)
  cases rest with
  | nil =>
    cases p <;> cases q <;> cases s <;>
      simp [AffineCertificate.rows,AffineCertificate.gateAt]
  | cons w tail => simp at width

theorem mixed_exact {f : CNF Nat} (ok : check f = true) (a : Nat → Bool) :
    (extractJob f).1.Holds a ∧ (body f).eval a = true ↔ f.eval a = true := by
  constructor
  · rintro ⟨sys,small⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have kind := Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
    rcases kind with thin | gate
    · exact (CNF.eval_eq_true_iff ..).mp small r (List.mem_filter.mpr ⟨hr,thin⟩)
    · have present : equation (AffineCertificate.gateAt r) ∈ (extractJob f).1 :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,gate⟩)
      have width := beq_iff_eq.mp (Bool.and_eq_true_iff.mp gate).1
      exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation ..).mpr (sys _ present))
        r (original_row width)
  · intro model
    exact ⟨AffineCertificate.extract_holds model,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1⟩

theorem mem_hidden {job : Job} {v : Nat} :
    v ∈ hidden job ↔ ∃ e ∈ job.1, e.rhs = false ∧ hasPeer job.1 e = true ∧
      highest e = v ∧ v ∉ job.2.vars := by
  simp only [hidden,List.mem_dedup,List.mem_map,List.mem_filter,canHide,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · rintro ⟨e,⟨he,⟨⟨rhs,peer⟩,free⟩⟩,rfl⟩
    exact ⟨e,he,rhs,peer,rfl,fun h => free (List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr h))⟩
  · rintro ⟨e,he,rhs,peer,rfl,free⟩
    exact ⟨e,⟨he,⟨⟨rhs,peer⟩,fun h => free (CNF.mem_distinctVars.mp (List.contains_iff_mem.mp h))⟩⟩,rfl⟩

theorem run_exact {f : CNF Nat} {job : Job} (hit : run f = some job) (a : Nat → Bool) :
    job.1.Holds a ∧ job.2.eval a = true ↔
      ∃ b, Cofactor.AgreesOutside (hidden (extractJob f)) b a ∧ f.eval b = true := by
  simp only [run] at hit
  split at hit
  · next ok =>
    have same := Option.some.inj hit
    subst job
    change (AffineRows.project (extractJob f).1 (hidden (extractJob f))).Holds a ∧
      (body f).eval a = true ↔ _
    rw [AffineRows.project_exact]
    have compare {b : Nat → Bool} (agree : Cofactor.AgreesOutside (hidden (extractJob f)) b a) :
        (body f).eval b = (body f).eval a :=
      CNF.eval_congr fun v hv => agree v (fun hiddenHere =>
        let ⟨_,_,_,_,_,absent⟩ := mem_hidden.mp hiddenHere
        absent hv)
    constructor
    · rintro ⟨⟨b,agree,sys⟩,small⟩
      exact ⟨b,agree,(mixed_exact ok b).mp ⟨sys,(compare agree).trans small⟩⟩
    · rintro ⟨b,agree,model⟩
      obtain ⟨sys,small⟩ := (mixed_exact ok b).mpr model
      exact ⟨⟨b,agree,sys⟩,(compare agree).symm.trans small⟩
  · contradiction

theorem run_satisfiable {f : CNF Nat} {job : Job} (hit : run f = some job) :
    (∃ a,job.1.Holds a ∧ job.2.eval a = true) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (run_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(run_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private theorem covers_permuted {f g : CNF Nat} (perm : f.Perm g) (r : Clause Nat) :
    AffineCertificate.covers f r = AffineCertificate.covers g r := by
  apply Bool.eq_iff_iff.mpr
  simp only [AffineCertificate.covers,List.any_eq_true,perm.mem_iff]

private theorem eligible_permuted {f g : CNF Nat} (perm : f.Perm g) (r : Clause Nat) :
    AffineCertificate.eligible f r = AffineCertificate.eligible g r := by
  unfold AffineCertificate.eligible
  rw [show AffineCertificate.covers f = AffineCertificate.covers g from funext (covers_permuted perm)]

theorem extract_permuted {f g : CNF Nat} (perm : f.Perm g) :
    (AffineCertificate.extract f).Perm (AffineCertificate.extract g) := by
  unfold AffineCertificate.extract
  rw [show AffineCertificate.eligible f = AffineCertificate.eligible g from funext (eligible_permuted perm)]
  exact (perm.filter _).map _

theorem check_permuted {f g : CNF Nat} (perm : f.Perm g) : check f = check g := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,perm.mem_iff,eligible_permuted perm]

private theorem peer_permuted {sys ts : XORSAT.System} (perm : sys.Perm ts) (e : AffineEquation Nat) :
    hasPeer sys e = hasPeer ts e := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasPeer,List.any_eq_true,perm.mem_iff]

private theorem body_permuted {f g : CNF Nat} (perm : f.Perm g) : (body f).Perm (body g) :=
  perm.filter _

private theorem vars_permuted {f g : CNF Nat} (perm : f.Perm g) (v : Nat) : v ∈ f.vars ↔ v ∈ g.vars := by
  simp only [CNF.mem_vars,perm.mem_iff]

theorem hidden_permuted {f g : CNF Nat} (perm : f.Perm g) (v : Nat) :
    v ∈ hidden (extractJob f) ↔ v ∈ hidden (extractJob g) := by
  have sys := extract_permuted perm
  have base := body_permuted perm
  simp only [mem_hidden,extractJob,sys.mem_iff,peer_permuted sys,vars_permuted base]

theorem run_permuted {f g : CNF Nat} (perm : f.Perm g) {left right : Job}
    (first : run f = some left) (second : run g = some right) (a : Nat → Bool) :
    left.1.Holds a ∧ left.2.eval a = true ↔ right.1.Holds a ∧ right.2.eval a = true := by
  rw [run_exact first,run_exact second]
  apply exists_congr
  intro b
  have eval : f.eval b = true ↔ g.eval b = true := by
    simp only [CNF.eval_eq_true_iff,perm.mem_iff]
  exact and_congr (by simp only [Cofactor.AgreesOutside,hidden_permuted perm]) eval

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.SharedAux

