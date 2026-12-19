import ResidualNAEQuadraticCliqueTripleBoundary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Iteration (evalInteger)
open PairBoundary.Summary (eval_parity)

set_option maxHeartbeats 2700000

abbrev Profile := Int × Int × Int × Int

def read (m : Profile) (s : State) : Int :=
  match s with
  | (false,false) => m.1
  | (false,true) => m.2.1
  | (true,false) => m.2.2.1
  | (true,true) => m.2.2.2

def UniformParity (m : Profile) : Prop :=
  m.1 % 2 = m.2.1 % 2 ∧ m.1 % 2 = m.2.2.1 % 2 ∧ m.1 % 2 = m.2.2.2 % 2

def numerators (m : Profile) : Profile :=
  let (u,v,w,z) := m
  (u+v+w+z,u+v-w-z,u-v+w-z,u-v-w+z)

def values (coeffs : Profile) : Profile :=
  let (c,x,y,z) := coeffs
  (c+x+y+z,c+x-y-z,c-x+y-z,c-x-y+z)

def integral (m : Profile) : Bool := (numerators m).1 % 4 == 0

def scale (m : Profile) : Int := if integral m then 1 else 2

def coefficients (m : Profile) : Profile :=
  let (c,x,y,z) := numerators m
  let d : Int := if integral m then 4 else 2
  (c/d,x/d,y/d,z/d)

theorem coefficients_values (m : Profile) (h : UniformParity m) :
    values (coefficients m) = (scale m*m.1,scale m*m.2.1,scale m*m.2.2.1,scale m*m.2.2.2) := by
  obtain ⟨u,v,w,z⟩ := m
  obtain ⟨h₁,h₂,h₃⟩ := h
  change u % 2 = v % 2 at h₁
  change u % 2 = w % 2 at h₂
  change u % 2 = z % 2 at h₃
  by_cases exact : (u+v+w+z) % 4 = 0 <;>
    simp only [values,coefficients,scale,integral,numerators,beq_iff_eq,exact,ite_true,ite_false,
      Prod.mk.injEq,one_mul] <;> omega

theorem integral_iff (m : Profile) (h : UniformParity m) :
    (∃ coeffs, values coeffs = m) ↔ integral m = true := by
  constructor
  · rintro ⟨⟨c,x,y,z⟩,rfl⟩
    simp only [integral,values,numerators,beq_iff_eq]
    omega
  · intro legal
    exact ⟨coefficients m,by simpa only [scale,legal,ite_true,one_mul,Prod.eta] using coefficients_values m h⟩

def emit (p : Ports) (m : Profile) : Energy :=
  let (c,x,y,z) := coefficients m
  (c,[((p.1,p.2.1),x),((p.1,p.2.2),y),((p.2.1,p.2.2),z)])

theorem emit_score (p : Ports) (m : Profile) (h : UniformParity m) (a : Nat → Bool) :
    PairBoundary.Summary.score (emit p m) a = scale m * read m (relative p a) := by
  have identity (x y z : Bool) (f : Profile) :
      f.1 + (intSpin (x == y) f.2.1 + (intSpin (x == z) f.2.2.1 + intSpin (y == z) f.2.2.2)) =
      read (values f) (x ^^ y,x ^^ z) := by
    obtain ⟨a,b,c,d⟩ := f
    cases x <;> cases y <;> cases z <;> simp [values,read,intSpin] <;> ring
  have score : PairBoundary.Summary.score (emit p m) a = read (values (coefficients m)) (relative p a) := by
    let f := coefficients m
    change f.1 + (intSpin (a p.1 == a p.2.1) f.2.1 +
      (intSpin (a p.1 == a p.2.2) f.2.2.1 + (intSpin (a p.2.1 == a p.2.2) f.2.2.2 + 0))) =
        read (values f) (a p.1 ^^ a p.2.1,a p.1 ^^ a p.2.2)
    rw [add_zero]
    exact identity (a p.1) (a p.2.1) (a p.2.2) f
  rw [score,coefficients_values m h]
  rcases relative p a with ⟨_ | _,_ | _⟩ <;> rfl

def pairOptions (x : Option α) (y : Option β) : Option (α × β) := x.bind fun a => y.map (a,·)

theorem pair_read {x : Option α} {y : Option β} {p : α × β} (h : pairOptions x y = some p) :
    x = some p.1 ∧ y = some p.2 := by
  cases x <;> cases y <;> simp_all [pairOptions,Prod.ext_iff]

def profile (clauses : Nat) (p : Ports) (xs : List Coupling) : Option Profile :=
  pairOptions (localCost clauses p (false,false) xs)
    (pairOptions (localCost clauses p (false,true) xs)
      (pairOptions (localCost clauses p (true,false) xs) (localCost clauses p (true,true) xs)))

theorem profile_exact {clauses : Nat} {p : Ports} (ordered : Ordered p) {xs : List Coupling} {m : Profile}
    (h : profile clauses p xs = some m) (s : State) : IsConditionalMinimum p s xs (read m s) := by
  obtain ⟨a,r⟩ := pair_read h
  obtain ⟨b,r⟩ := pair_read r
  obtain ⟨c,d⟩ := pair_read r
  rcases s with ⟨_ | _,_ | _⟩
  · exact local_cost_exact ordered a
  · exact local_cost_exact ordered b
  · exact local_cost_exact ordered c
  · exact local_cost_exact ordered d

theorem profile_parity {clauses : Nat} {p : Ports} (ordered : Ordered p) {xs : List Coupling} {m : Profile}
    (h : profile clauses p xs = some m) : UniformParity m := by
  obtain ⟨a,_,ha⟩ := (profile_exact ordered h (false,false)).1
  have same (s : State) : m.1 % 2 = read m s % 2 := by
    obtain ⟨b,_,hb⟩ := (profile_exact ordered h s).1
    have parity := eval_parity xs a b
    rw [ha,hb] at parity
    exact parity
  exact ⟨same (false,true),same (true,false),same (true,true)⟩

def sumProfiles (ms : List Profile) : Profile :=
  ((ms.map Prod.fst).sum,(ms.map (fun v => v.2.1)).sum,
    (ms.map (fun v => v.2.2.1)).sum,(ms.map (fun v => v.2.2.2)).sum)

theorem sum_read (ms : List Profile) (s : State) : read (sumProfiles ms) s = (ms.map (fun m => read m s)).sum := by
  rcases s with ⟨_ | _,_ | _⟩ <;> rfl

theorem sum_parity {ms : List Profile} (h : ∀ m ∈ ms, UniformParity m) : UniformParity (sumProfiles ms) := by
  induction ms with
  | nil => simp [UniformParity,sumProfiles]
  | cons m ms ih =>
    have head := h m List.mem_cons_self
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [UniformParity,sumProfiles,List.map_cons,List.sum_cons] at head tail ⊢
    omega

#print axioms coefficients_values
#print axioms integral_iff
#print axioms emit_score
#print axioms profile_exact
#print axioms profile_parity

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
