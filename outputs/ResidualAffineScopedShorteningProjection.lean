import ResidualAffineScopedShortening
import ResidualAffineWidthTwo

/-! For an affine triple with full two-coordinate projections, a missing corner determines parity. -/
namespace CanonicalResidual.AffineScopedShortening

open Cslib.Logic.PL Cslib.Complexity

abbrev Cube := Bool × Bool × Bool

def mix (p q r : Cube) : Cube :=
  (p.1+q.1+r.1,p.2.1+q.2.1+r.2.1,p.2.2+q.2.2+r.2.2)

def shift (m p : Cube) : Cube := (m.1+p.1,m.2.1+p.2.1,m.2.2+p.2.2)

def parity (p : Cube) : Bool := p.1+p.2.1+p.2.2

def Closed (p : Cube → Prop) : Prop :=
  ∀ a b c, p a → p b → p c → p (mix a b c)

def FullPairs (p : Cube → Prop) : Prop :=
  (∀ x y, ∃ z, p (x,y,z)) ∧ (∀ x z, ∃ y, p (x,y,z)) ∧ (∀ y z, ∃ x, p (x,y,z))

private theorem add_twice (m p : Bool) : m+(m+p) = p := by cases m <;> cases p <;> rfl

private theorem shift_twice (m p : Cube) : shift m (shift m p) = p := by
  rcases m with ⟨a,b,c⟩
  rcases p with ⟨u,v,w⟩
  simp [shift,add_twice]

private theorem shift_mix (m p q r : Cube) :
    mix (shift m p) (shift m q) (shift m r) = shift m (mix p q r) := by
  have law (m p q r : Bool) : (m+p)+(m+q)+(m+r) = m+(p+q+r) := by
    cases m <;> cases p <;> cases q <;> cases r <;> rfl
  rcases m with ⟨a,b,c⟩
  rcases p with ⟨u,v,w⟩
  rcases q with ⟨x,y,z⟩
  rcases r with ⟨r,s,t⟩
  simp only [shift,mix,law]

private theorem parity_shift (m p : Cube) : parity (shift m p) = parity m + parity p := by
  unfold parity shift
  dsimp only
  abel

private theorem opposite_zero {p : Cube → Prop} (closed : Closed p) (full : FullPairs p)
    (absent : ¬p (false,false,false)) (t : Cube) : p t ↔ parity t = true := by
  have x : p (true,false,false) := by
    obtain ⟨bit,ok⟩ := full.2.2 false false
    cases bit
    · exact (absent ok).elim
    · exact ok
  have y : p (false,true,false) := by
    obtain ⟨bit,ok⟩ := full.2.1 false false
    cases bit
    · exact (absent ok).elim
    · exact ok
  have z : p (false,false,true) := by
    obtain ⟨bit,ok⟩ := full.1 false false
    cases bit
    · exact (absent ok).elim
    · exact ok
  have all : p (true,true,true) := closed _ _ _ x y z
  have noXY : ¬ p (true,true,false) := fun h => absent (closed _ _ _ x y h)
  have noXZ : ¬ p (true,false,true) := fun h => absent (closed _ _ _ x z h)
  have noYZ : ¬ p (false,true,true) := fun h => absent (closed _ _ _ y z h)
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [parity,absent,x,y,z,all,noXY,noXZ,noYZ,Bool.add_eq_xor]

theorem missing_corner_parity {p : Cube → Prop} (closed : Closed p) (full : FullPairs p)
    (m : Cube) (absent : ¬p m) (t : Cube) : p t ↔ parity t ≠ parity m := by
  let translated : Cube → Prop := fun x => p (shift m x)
  have translates : Closed translated := by
    intro a b c ha hb hc
    change p (shift m (mix a b c))
    rw [← shift_mix]
    exact closed _ _ _ ha hb hc
  have full' : FullPairs translated := by
    refine ⟨?_,?_,?_⟩
    · intro a b
      obtain ⟨c,h⟩ := full.1 (m.1+a) (m.2.1+b)
      exact ⟨m.2.2+c,by simpa only [translated,shift,add_twice] using h⟩
    · intro a c
      obtain ⟨b,h⟩ := full.2.1 (m.1+a) (m.2.2+c)
      exact ⟨m.2.1+b,by simpa only [translated,shift,add_twice] using h⟩
    · intro b c
      obtain ⟨a,h⟩ := full.2.2 (m.2.1+b) (m.2.2+c)
      exact ⟨m.1+a,by simpa only [translated,shift,add_twice] using h⟩
  have noZero : ¬translated (false,false,false) := by
    have same : shift m (false,false,false) = m := by
      rcases m with ⟨a,b,c⟩
      simp only [shift,show (false : Bool) = 0 from rfl,add_zero]
    simpa only [translated,same] using absent
  have law := opposite_zero translates full' noZero (shift m t)
  change p (shift m (shift m t)) ↔ parity (shift m t) = true at law
  rw [shift_twice,parity_shift] at law
  cases h₁ : parity m <;> cases h₂ : parity t <;> simp_all [Bool.add_eq_xor]

def faces (k : XORSAT.System) (x y z : Nat) (t : Cube) : Prop :=
  ∃ a : Nat → Bool, k.Holds a ∧ (a x,a y,a z) = t

theorem faces_closed (k : XORSAT.System) (x y z : Nat) : Closed (faces k x y z) := by
  rintro p q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
  exact ⟨_,PhaseJoin.AffineWidthTwo.mix3 ha hb hc,rfl⟩

private theorem witness_against {f : CNF Nat} (quiet : ComponentCutAffineQuotient.report f = (true,[]))
    {e : ParityReach.Edge} (used : e ∈ ComponentCutAffineQuotient.candidates f) :
    ∃ a, (AffineCertificate.extract f).Holds a ∧ ¬ (ComponentCutAffineQuotient.equation e).Holds a := by
  by_contra! no
  have impossible := (ComponentCutAffineQuotient.report_iff f e).mpr ⟨used,no⟩
  rw [quiet] at impossible
  exact List.not_mem_nil impossible

private theorem bit_opposite (a b : Bool) (ne : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bit_available {f : CNF Nat} (quiet : ComponentCutAffineQuotient.report f = (true,[]))
    {v : Nat} (used : v ∈ f.vars) (value : Bool) :
    ∃ a, (AffineCertificate.extract f).Holds a ∧ a v = value := by
  have offered : (v,v,!value) ∈ ComponentCutAffineQuotient.candidates f :=
    ComponentCutAffineQuotient.candidate_mem.mpr ⟨used,used,le_rfl⟩
  obtain ⟨a,model,no⟩ := witness_against quiet offered
  have other : a v ≠ !value := by
    simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds] using no
  exact ⟨a,model,by simpa using bit_opposite _ _ other⟩

private theorem parity_available {f : CNF Nat} (quiet : ComponentCutAffineQuotient.report f = (true,[]))
    {x y : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) (apart : x ≠ y) (value : Bool) :
    ∃ a, (AffineCertificate.extract f).Holds a ∧ a x + a y = value := by
  by_cases order : x ≤ y
  · have offered : (x,y,!value) ∈ ComponentCutAffineQuotient.candidates f :=
      ComponentCutAffineQuotient.candidate_mem.mpr ⟨hx,hy,order⟩
    obtain ⟨a,model,no⟩ := witness_against quiet offered
    have other : a x + a y ≠ !value := by
      simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds,apart] using no
    exact ⟨a,model,by simpa using bit_opposite _ _ other⟩
  · have offered : (y,x,!value) ∈ ComponentCutAffineQuotient.candidates f :=
      ComponentCutAffineQuotient.candidate_mem.mpr ⟨hy,hx,by omega⟩
    obtain ⟨a,model,no⟩ := witness_against quiet offered
    have other : a x + a y ≠ !value := by
      simpa [ComponentCutAffineQuotient.equation,AffineEquation.Holds,apart.symm,add_comm] using no
    exact ⟨a,model,by simpa using bit_opposite _ _ other⟩

theorem pair_full_of_quiet {f : CNF Nat} (quiet : ComponentCutAffineQuotient.report f = (true,[]))
    {x y : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) (apart : x ≠ y) (u v : Bool) :
    ∃ a, (AffineCertificate.extract f).Holds a ∧ a x = u ∧ a y = v := by
  by_contra absent
  obtain ⟨a,ha,ax⟩ := bit_available quiet hx u
  obtain ⟨b,hb,by'⟩ := bit_available quiet hy v
  have ay : a y = !v := bit_opposite _ _ (fun y => absent ⟨a,ha,ax,y⟩)
  have bx : b x = !u := bit_opposite _ _ (fun x => absent ⟨b,hb,x,by'⟩)
  obtain ⟨c,hc,same⟩ := parity_available quiet hx hy apart (u+v)
  have cx : c x = !u := by
    apply bit_opposite
    intro x
    rw [x] at same
    have y : c y = v := add_left_cancel same
    exact absent ⟨c,hc,x,y⟩
  have cy : c y = !v := by
    rw [cx] at same
    cases u <;> cases v <;> cases h : c y <;> simp_all [Bool.add_eq_xor]
  apply absent
  refine ⟨fun i => a i+b i+c i,PhaseJoin.AffineWidthTwo.mix3 ha hb hc,?_,?_⟩
  · change a x + b x + c x = u
    rw [ax,bx,cx]
    cases u <;> rfl
  · change a y + b y + c y = v
    rw [ay,by',cy]
    cases v <;> rfl

theorem face_full_of_quiet {f : CNF Nat} (quiet : ComponentCutAffineQuotient.report f = (true,[]))
    {x y z : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) (hz : z ∈ f.vars)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    FullPairs (faces (AffineCertificate.extract f) x y z) := by
  refine ⟨?_,?_,?_⟩
  · intro u v
    obtain ⟨a,model,h₁,h₂⟩ := pair_full_of_quiet quiet hx hy xy u v
    exact ⟨a z,a,model,by rw [h₁,h₂]⟩
  · intro u w
    obtain ⟨a,model,h₁,h₂⟩ := pair_full_of_quiet quiet hx hz xz u w
    exact ⟨a y,a,model,by rw [h₁,h₂]⟩
  · intro v w
    obtain ⟨a,model,h₁,h₂⟩ := pair_full_of_quiet quiet hy hz yz v w
    exact ⟨a x,a,model,by rw [h₁,h₂]⟩

theorem clause_shortening_iff {f : CNF Nat} (quiet : ComponentCutAffineQuotient.report f = (true,[]))
    (x y z : Literal Nat) (hx : x.1 ∈ f.vars) (hy : y.1 ∈ f.vars) (hz : z.1 ∈ f.vars)
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1) :
    (∀ a, (AffineCertificate.extract f).Holds a → Clause.eval a [x,y,z] = Clause.eval a [x,y]) ↔
      ∀ a, (AffineCertificate.extract f).Holds a → a x.1+a y.1+a z.1 = denial x y z := by
  let k := AffineCertificate.extract f
  refine ⟨fun agrees a ha => ?_,fun parity' a model => even_row a x y z (parity' a model)⟩
  let missing : Cube := (!x.2,!y.2,z.2)
  have absent : ¬ faces k x.1 y.1 z.1 missing := by
    rintro ⟨b,model,reads⟩
    have bad := agrees b model
    obtain ⟨xbit,tail⟩ := Prod.mk.inj reads
    obtain ⟨ybit,zbit⟩ := Prod.mk.inj tail
    simp [Clause.eval_cons,Literal.eval,xbit,ybit,zbit] at bad
  have forced := (missing_corner_parity (faces_closed k _ _ _)
    (face_full_of_quiet quiet hx hy hz xy xz yz) missing absent (a x.1,a y.1,a z.1)).mp ⟨a,ha,rfl⟩
  have missingParity : parity missing = !(denial x y z) := by
    unfold missing parity denial
    cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl
  change a x.1+a y.1+a z.1 ≠ parity missing at forced
  rw [missingParity] at forced
  simpa using bit_opposite _ _ forced

end CanonicalResidual.AffineScopedShortening
