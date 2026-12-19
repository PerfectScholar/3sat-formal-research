import ResidualCrossingProjection
import ResidualResolution
import CslibFrontier.Logics.Propositional.CNF.Restrict

/-! Exact two-name projection, keeping untouched clauses out of the distributed disjunction. -/
namespace CanonicalResidual.PairProjection

open Cslib.Logic.PL

abbrev Input := CNF Nat × (Nat × Nat)

abbrev disjoin (f g : CNF Nat) : CNF Nat := CrossingProjection.resolve (f,g)

theorem disjoin_eval (f g : CNF Nat) (a : Nat → Bool) :
    (disjoin f g).eval a = true ↔ f.eval a = true ∨ g.eval a = true :=
  CrossingProjection.eval_resolve (f,g) a

theorem disjoin_length (f g : CNF Nat) : (disjoin f g).length = f.length * g.length := by
  induction f with
  | nil => simp [disjoin,CrossingProjection.resolve]
  | cons r rs ih =>
    change (g.map (r ++ ·) ++ disjoin rs g).length = (rs.length+1)*g.length
    simp [ih,Nat.add_mul,Nat.add_comm]

def touches (p : Nat × Nat) (r : Clause Nat) : Bool := r.any fun l => l.1 == p.1 || l.1 == p.2

def localRows (p : Input) : CNF Nat := p.1.filter (touches p.2)

def outsideRows (p : Input) : CNF Nat := p.1.filter (fun r => !touches p.2 r)

def phase (p : Input) (x y : Bool) : CNF Nat :=
  CNF.restrict (CNF.restrict (localRows p) p.2.1 x) p.2.2 y

def localProjection (p : Input) : CNF Nat :=
  disjoin (disjoin (phase p false false) (phase p false true))
    (disjoin (phase p true false) (phase p true true))

def project (p : Input) : CNF Nat := outsideRows p ++ localProjection p

theorem project_frame (outer inner : CNF Nat) (ends : Nat × Nat)
    (avoids : ∀ r ∈ outer, touches ends r = false) :
    project (outer ++ inner,ends) = outer ++ project (inner,ends) := by
  have dropped : outer.filter (touches ends) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [avoids r hr])
  have kept : outer.filter (fun r => !touches ends r) = outer :=
    List.filter_eq_self.mpr (fun r hr => by simp [avoids r hr])
  have none : localRows (outer ++ inner,ends) = localRows (inner,ends) := by
    simp only [localRows,List.filter_append,dropped,List.nil_append]
  have localPhase (a b : Bool) : phase (outer ++ inner,ends) a b = phase (inner,ends) a b := by
    simp only [phase,none]
  have outside : outsideRows (outer ++ inner,ends) = outer ++ outsideRows (inner,ends) := by
    simp only [outsideRows,List.filter_append,kept]
  simp only [project,outside,localProjection,localPhase,List.append_assoc]

private theorem phase_eval (p : Input) (x y : Bool) (a : Nat → Bool) :
    (phase p x y).eval a = (localRows p).eval (Function.update (Function.update a p.2.2 y) p.2.1 x) := by
  simp only [phase,CNF.eval_restrict]

theorem localProjection_eval (p : Input) (a : Nat → Bool) :
    (localProjection p).eval a = true ↔ ∃ x y : Bool, (phase p x y).eval a = true := by
  simp only [localProjection,disjoin_eval]
  constructor
  · rintro ((ff | ft) | (tf | tt))
    · exact ⟨false,false,ff⟩
    · exact ⟨false,true,ft⟩
    · exact ⟨true,false,tf⟩
    · exact ⟨true,true,tt⟩
  · rintro ⟨x,y,h⟩
    cases x <;> cases y
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private theorem outside_eval_same (p : Input) (a b : Nat → Bool)
    (agrees : ∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) :
    (outsideRows p).eval a = (outsideRows p).eval b := by
  have same (r : Clause Nat) (hr : r ∈ outsideRows p) : r.eval a = r.eval b := by
    have outside := (List.mem_filter.mp hr).2
    have literal (l : Literal Nat) (hl : l ∈ r) : b l.1 = a l.1 := by
      apply agrees
      · intro hit
        have touched : touches p.2 r = true := List.any_eq_true.mpr ⟨l,hl,by simp [hit]⟩
        simp [touched] at outside
      · intro hit
        have touched : touches p.2 r = true := List.any_eq_true.mpr ⟨l,hl,by simp [hit]⟩
        simp [touched] at outside
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    exact exists_congr fun l => and_congr_right fun hl => by rw [literal l hl]
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  exact forall_congr' fun r => forall_congr' fun hr => by rw [same r hr]

theorem eval_filter_split (f : CNF Nat) (test : Clause Nat → Bool) (a : Nat → Bool) :
    f.eval a = true ↔ CNF.eval a (f.filter test) = true ∧ CNF.eval a (f.filter (fun r => !test r)) = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · exact fun h => ⟨fun r hr => h r (List.mem_filter.mp hr).1,fun r hr => h r (List.mem_filter.mp hr).1⟩
  · rintro ⟨inside,out⟩ r hr
    cases h : test r
    · exact out r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
    · exact inside r (List.mem_filter.mpr ⟨hr,h⟩)

private theorem formula_eval (p : Input) (a : Nat → Bool) :
    p.1.eval a = true ↔ (outsideRows p).eval a = true ∧ (localRows p).eval a = true :=
  (eval_filter_split p.1 (touches p.2) a).trans and_comm

theorem project_exact (p : Input) (a : Nat → Bool) :
    (project p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  rw [project,CNF.eval_append,Bool.and_eq_true,localProjection_eval]
  constructor
  · rintro ⟨out,x,y,inside⟩
    let b := Function.update (Function.update a p.2.2 y) p.2.1 x
    have agrees : ∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v := by
      intro v left right
      simp [b,Function.update_of_ne left,Function.update_of_ne right]
    refine ⟨b,agrees,(formula_eval p b).mpr ⟨(outside_eval_same p a b agrees) ▸ out,?_⟩⟩
    simpa only [phase_eval] using inside
  · rintro ⟨b,agrees,good⟩
    obtain ⟨out,inside⟩ := (formula_eval p b).mp good
    have overwrite : Function.update (Function.update a p.2.2 (b p.2.2)) p.2.1 (b p.2.1) = b := by
      funext v
      by_cases left : v = p.2.1
      · subst v
        simp
      by_cases right : v = p.2.2
      · subst v
        simp [Function.update_of_ne left]
      simp [Function.update_of_ne left,Function.update_of_ne right,agrees v left right]
    exact ⟨(outside_eval_same p a b agrees).symm ▸ out,b p.2.1,b p.2.2,
      by simpa only [phase_eval,overwrite] using inside⟩

theorem project_sat (p : Input) : (project p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (project_exact p a).mp model
    exact ⟨b,good⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(project_exact p b).mpr ⟨b,fun _ _ _ => rfl,model⟩⟩

private theorem restrict_length (f : CNF Nat) (v : Nat) (b : Bool) : (f.restrict v b).length ≤ f.length := by
  simpa only [CNF.restrict,List.length_map] using List.length_filter_le (fun r : Clause Nat => decide ((v,b) ∉ r)) f

theorem project_length (p : Input) : (project p).length ≤ (outsideRows p).length + (localRows p).length^4 := by
  have cap (a b : Bool) : (phase p a b).length ≤ (localRows p).length :=
    (restrict_length _ _ _).trans (restrict_length _ _ _)
  simp only [project,List.length_append,localProjection,disjoin_length]
  apply Nat.add_le_add_left
  calc
    _ ≤ ((localRows p).length * (localRows p).length) *
        ((localRows p).length * (localRows p).length) := Nat.mul_le_mul
      (Nat.mul_le_mul (cap _ _) (cap _ _)) (Nat.mul_le_mul (cap _ _) (cap _ _))
    _ = _ := by ring

end CanonicalResidual.PairProjection

#print axioms CanonicalResidual.PairProjection.project_exact
#print axioms CanonicalResidual.PairProjection.project_length
