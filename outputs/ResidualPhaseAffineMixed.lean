import ResidualPhaseAffineProjection
import ResidualPhaseSparseResolutionNative

/-! Share an affine conjunction with the existing grouped CNF relation. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)

abbrev State := Equations × Split

def Valid (s : State) (a : Nat → Bool) : Prop := s.1.Holds a ∧ eval s.2 a = true

def fromCNF (f : CNF Nat) : Split := ((f,[]),[([[]],[[]])])

@[simp] theorem fromCNF_eval (f : CNF Nat) (a : Nat → Bool) : eval (fromCNF f) a = f.eval a := by
  simp [fromCNF,eval,evalGroup]

def common (s : Split) : CNF Nat := s.1.1 ++ s.1.2

def unit (r : Clause Nat) : Eqn :=
  let l := r.headD (0,false)
  ⟨[l.1],l.2⟩

theorem unit_exact {r : Clause Nat} (one : r.length = 1) (a : Nat → Bool) :
    (unit r).Holds a ↔ r.eval a = true := by
  obtain ⟨⟨v,b⟩,rfl⟩ := List.length_eq_one_iff.mp one
  cases b <;> cases h : a v <;> simp [unit,AffineEquation.Holds,Literal.eval,h,Bool.zero_eq_false]

private theorem row_in_gate {r : Clause Nat} (three : r.length = 3) :
    r ∈ AffineCertificate.rows (AffineCertificate.gateAt r) := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,rs⟩⟩⟩ <;> simp at three
  subst rs
  rcases a with ⟨x,p⟩
  rcases b with ⟨y,q⟩
  rcases c with ⟨z,r⟩
  cases p <;> cases q <;> cases r <;> simp [AffineCertificate.rows,AffineCertificate.gateAt,Bool.xor]

def isUnit (r : Clause Nat) : Bool := r.length == 1

def equations (f : CNF Nat) : Equations :=
  AffineCertificate.extract f ++ (f.filter isUnit).map unit

def keep (f : CNF Nat) (r : Clause Nat) : Bool := !(isUnit r || AffineCertificate.eligible f r)

private theorem encoded_formula (f : CNF Nat) (a : Nat → Bool) :
    (equations f).Holds a ∧ CNF.eval a (f.filter (keep f)) = true ↔ f.eval a = true := by
  constructor
  · rintro ⟨affine,rest⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases small : isUnit r with
    | true =>
      have e : unit r ∈ equations f := List.mem_append_right _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,small⟩,rfl⟩)
      exact (unit_exact (beq_iff_eq.mp small) a).mp (affine _ e)
    | false =>
      cases gate : AffineCertificate.eligible f r with
      | false =>
        have kept : r ∈ f.filter (keep f) := List.mem_filter.mpr ⟨hr,by simp [keep,small,gate]⟩
        exact (CNF.eval_eq_true_iff ..).mp rest r kept
      | true =>
        have width : r.length = 3 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp gate).1
        have e : AffineCertificate.equation (AffineCertificate.gateAt r) ∈ equations f :=
          List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,gate⟩,rfl⟩)
        have g := (AffineCertificate.rows_equation a _).mpr (affine _ e)
        exact (CNF.eval_eq_true_iff ..).mp g r (row_in_gate width)
  · intro model
    refine ⟨fun e he => ?_, (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)⟩
    rcases List.mem_append.mp he with gate | bound
    · exact AffineCertificate.extract_holds model e gate
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp bound
      obtain ⟨old,single⟩ := List.mem_filter.mp hr
      exact (unit_exact (beq_iff_eq.mp single) a).mpr ((CNF.eval_eq_true_iff ..).mp model r old)

def detach (s : Split) : State :=
  let f := common s
  (equations f,((s.1.1.filter (keep f),s.1.2.filter (keep f)),s.2))

theorem detach_exact (s : Split) (a : Nat → Bool) : Valid (detach s) a ↔ eval s a = true := by
  have h := encoded_formula (common s) a
  simp only [common,List.filter_append,CNF.eval_append,Bool.and_eq_true] at h
  simp only [Valid,detach,eval,Bool.and_eq_true,common]
  tauto

def blocks (s : Split) : List Nat := Sparse.leftNames s ++ (Sparse.rightRows s).vars

def ready (q : State × List Nat) : Bool := q.2.all fun v => !(blocks q.1.2).contains v

theorem ready_iff {q : State × List Nat} : ready q = true ↔ ∀ v ∈ q.2, v ∉ blocks q.1.2 := by
  simp only [ready,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

private theorem any_agrees {α : Type} {l : List α} {p q : α → Bool} (same : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x,h,hp⟩ => ⟨x,h,(same x h).symm ▸ hp⟩,fun ⟨x,h,hq⟩ => ⟨x,h,same x h ▸ hq⟩⟩

private theorem residual_agrees {s : Split} {hidden : List Nat} {a b : Nat → Bool}
    (free : ∀ v ∈ hidden, v ∉ blocks s) (same : Cofactor.AgreesOutside hidden a b) : eval s a = eval s b := by
  have uses (v : Nat) (hit : v ∈ blocks s) : a v = b v := same v (fun blocked => free v blocked hit)
  have left (v : Nat) (hit : v ∈ Sparse.leftNames s) : a v = b v := uses v (List.mem_append_left _ hit)
  have right (v : Nat) (hit : v ∈ (Sparse.rightRows s).vars) : a v = b v := uses v (List.mem_append_right _ hit)
  have baseL : s.1.1.eval a = s.1.1.eval b := CNF.eval_congr (fun v hv => left v (Sparse.mem_leftNames.mpr (.inl hv)))
  have inRight (v : Nat) (source : v ∈ s.1.2.vars ∨ ∃ g ∈ s.2, ∃ f ∈ g.2, v ∈ f.vars) :
      v ∈ (Sparse.rightRows s).vars := by
    by_contra no
    obtain ⟨hdr,groups⟩ := (Sparse.rightFree_iff.mpr no : RightFree s v)
    rcases source with used | ⟨g,hg,f,hf,h⟩
    · exact hdr used
    · exact groups g hg f hf h
  have baseR : s.1.2.eval a = s.1.2.eval b := CNF.eval_congr (fun v hv => right v (inRight v (.inl hv)))
  have groups : s.2.any (fun g => evalGroup g a) = s.2.any (fun g => evalGroup g b) := by
    apply any_agrees
    intro g hg
    have l : g.1.any (·.eval a) = g.1.any (·.eval b) := by
      apply any_agrees
      intro f hf
      exact CNF.eval_congr (fun v hv => left v (Sparse.mem_leftNames.mpr (.inr ⟨g,hg,f,hf,hv⟩)))
    have r : g.2.any (·.eval a) = g.2.any (·.eval b) := by
      apply any_agrees
      intro f hf
      exact CNF.eval_congr (fun v hv => right v (inRight v (.inr ⟨g,hg,f,hf,hv⟩)))
    simp only [evalGroup,l,r]
  simp only [eval,baseL,baseR,groups]

def project (q : State × List Nat) : Option State :=
  if ready q then some (AffineRows.project q.1.1 q.2,q.1.2) else none

theorem project_exact {q : State × List Nat} {out : State} (found : project q = some out) (a : Nat → Bool) :
    Valid out a ↔ ∃ b, Cofactor.AgreesOutside q.2 b a ∧ Valid q.1 b := by
  by_cases pass : ready q = true
  · have shape : (AffineRows.project q.1.1 q.2,q.1.2) = out := by simpa only [project,pass,ite_true,Option.some.injEq] using found
    rw [← shape]
    change (AffineRows.project q.1.1 q.2).Holds a ∧ eval q.1.2 a = true ↔ _
    rw [AffineRows.project_exact]
    constructor
    · rintro ⟨⟨b,agrees,affine⟩,residual⟩
      exact ⟨b,agrees,affine,(residual_agrees (ready_iff.mp pass) agrees).trans residual⟩
    · rintro ⟨b,agrees,affine,residual⟩
      exact ⟨⟨b,agrees,affine⟩,(residual_agrees (ready_iff.mp pass) agrees).symm.trans residual⟩
  · simp only [project,ite_eq_right pass] at found
    contradiction

def transform (q : Split × List Nat) : Option State := project (detach q.1,q.2)

theorem transform_exact {q : Split × List Nat} {out : State} (found : transform q = some out) (a : Nat → Bool) :
    Valid out a ↔ ∃ b, Cofactor.AgreesOutside q.2 b a ∧ eval q.1 b = true := by
  simpa only [detach_exact] using project_exact found a

def join (s : State) (more : Equations) : State := (s.1 ++ more,s.2)

theorem join_exact (s : State) (more : Equations) (a : Nat → Bool) :
    Valid (join s more) a ↔ Valid s a ∧ more.Holds a := by
  simp only [join,Valid,AffineSystem.Holds,List.forall_mem_append]
  tauto

theorem project_join_visible {s out : State} {hidden : List Nat} {more : Equations}
    (found : project (s,hidden) = some out)
    (visibleOnly : ∀ e ∈ more, ∀ v ∈ e.vars, v ∉ hidden) :
    ∃ together, project (join s more,hidden) = some together ∧
      ∀ a : Nat → Bool, Valid together a ↔ Valid (join out more) a := by
  have good : ready (s,hidden) = true := by
    by_contra no
    simp only [project,ite_eq_right no] at found
    contradiction
  let together : State := (AffineRows.project (s.1 ++ more) hidden,s.2)
  have pass : project (join s more,hidden) = some together := by
    have guard : ready (join s more,hidden) = true := good
    simp only [project,ite_eq_left guard]
    rfl
  refine ⟨together,pass,fun a => ?_⟩
  rw [project_exact pass,join_exact,project_exact found]
  have keeps (b : Nat → Bool) (same : Cofactor.AgreesOutside hidden b a) : more.Holds b ↔ more.Holds a := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => same v (visibleOnly e he v hv))]
  constructor
  · rintro ⟨b,same,model⟩
    obtain ⟨base,extra⟩ := (join_exact s more b).mp model
    exact ⟨⟨b,same,base⟩,(keeps b same).mp extra⟩
  · rintro ⟨⟨b,same,base⟩,extra⟩
    exact ⟨b,same,(join_exact s more b).mpr ⟨base,(keeps b same).mpr extra⟩⟩

end CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.detach_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.project_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.project_join_visible
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.transform_exact
