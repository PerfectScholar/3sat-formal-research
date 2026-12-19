import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyProjectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach

open Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 2000000

abbrev Point := Int×Int
abbrev Column := Nat×Point
abbrev Columns := List Column

def plus (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def minus (p q : Point) : Point := (p.1-q.1,p.2-q.2)
def contribution (b : Bool) (p : Point) : Point := if b then p else (-p.1,-p.2)

def read (a : Nat→Bool) : Columns→Point
  | []=>(0,0)
  | p::ps=>plus (contribution (a p.1) p.2) (read a ps)

def massFirst (cs : Columns) : Nat := (cs.map fun c=>c.2.1.natAbs).sum
def massSecond (cs : Columns) : Nat := (cs.map fun c=>c.2.2.natAbs).sum
def names (cs : Columns) : List Nat := cs.map Prod.fst
def Valid (cap : Nat) (cs : Columns) : Prop := (names cs).Nodup ∧ massFirst cs≤cap ∧ massSecond cs≤cap

def box (cap : Nat) : List Point := (TallyProject.box cap).flatMap fun x=>(TallyProject.box cap).map fun y=>(x,y)
def accepted (old : List Point) (p z : Point) : Bool := old.contains (minus z p) || old.contains (plus z p)
def step (box old : List Point) (c : Column) : List Point := box.filter (accepted old c.2)
def reach (cap : Nat) (cs : Columns) : List Point := cs.reverse.foldl (step (box cap)) [(0,0)]

theorem reach_cons (cap : Nat) (c : Column) (cs : Columns) : reach cap (c::cs)=step (box cap) (reach cap cs) c := by
  simp [reach,List.foldl_append]

theorem box_exact (cap : Nat) (p : Point) : p∈box cap↔|p.1|≤(cap:Int) ∧ |p.2|≤(cap:Int) := by
  constructor
  · intro hit
    obtain ⟨x,xm,hm⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,ym,eq⟩ := List.mem_map.mp hm
    rw [←eq]
    exact ⟨(TallyProject.box_exact cap _).mp xm,(TallyProject.box_exact cap _).mp ym⟩
  · rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨p.1,(TallyProject.box_exact cap _).mpr x,
      List.mem_map.mpr ⟨p.2,(TallyProject.box_exact cap _).mpr y,Prod.eta p⟩⟩

theorem read_agree (a b : Nat→Bool) (cs : Columns) (same : ∀ x∈names cs,a x=b x) : read a cs=read b cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head := same c.1 (by simp [names])
    have tail (x : Nat) (xm : x∈names cs) : a x=b x := same x (List.mem_cons_of_mem _ xm)
    simp [read,head,ih tail]

theorem read_bound (a : Nat→Bool) (cs : Columns) :
    |(read a cs).1|≤(massFirst cs:Int) ∧ |(read a cs).2|≤(massSecond cs:Int) := by
  induction cs with
  | nil => simp [read,massFirst,massSecond]
  | cons c cs ih =>
    constructor
    · change |(contribution (a c.1) c.2).1+(read a cs).1|≤(c.2.1.natAbs+massFirst cs:Nat)
      rw [Int.natCast_add]
      apply (abs_add_le _ _).trans
      apply add_le_add _ ih.1
      cases a c.1 <;> simp [contribution]
    · change |(contribution (a c.1) c.2).2+(read a cs).2|≤(c.2.2.natAbs+massSecond cs:Nat)
      rw [Int.natCast_add]
      apply (abs_add_le _ _).trans
      apply add_le_add _ ih.2
      cases a c.1 <;> simp [contribution]

theorem extend (c : Column) (cs : Columns) (fresh : c.1∉names cs) (a : Nat→Bool) (b : Bool) :
    ∃ out : Nat→Bool,read out (c::cs)=plus (contribution b c.2) (read a cs) := by
  let out := Function.update a c.1 b
  have tail : read out cs=read a cs := by
    apply read_agree
    intro x xm
    have ne : x≠c.1 := fun eq=>fresh (eq ▸ xm)
    exact Function.update_of_ne ne _ _
  refine ⟨out,?_⟩
  change plus (contribution (out c.1) c.2) (read out cs)=_
  simp only [out,Function.update_self,tail]

/-- A single reachable state records the two tally coordinates of one common assignment.
    The two private marginals cannot be combined independently. -/
theorem reach_exact (cap : Nat) (cs : Columns) (valid : Valid cap cs) (z : Point) :
    z∈reach cap cs↔∃ a : Nat→Bool,read a cs=z := by
  induction cs generalizing z with
  | nil => simp [reach,read,eq_comm]
  | cons c cs ih =>
    have fresh := (List.nodup_cons.mp valid.1).1
    have nd := (List.nodup_cons.mp valid.1).2
    have masses : c.2.1.natAbs+massFirst cs≤cap ∧ c.2.2.natAbs+massSecond cs≤cap := valid.2
    have tailValid : Valid cap cs := ⟨nd,by omega,by omega⟩
    rw [reach_cons,step]
    constructor
    · intro hit
      obtain ⟨_,ok⟩ := List.mem_filter.mp hit
      have sides : minus z c.2∈reach cap cs ∨ plus z c.2∈reach cap cs := by
        simpa [accepted] using ok
      rcases sides with pos|neg
      · obtain ⟨a,ha⟩ := (ih tailValid _).mp pos
        obtain ⟨b,hb⟩ := extend c cs fresh a true
        refine ⟨b,?_⟩
        rw [hb,ha]
        apply Prod.ext <;> simp [contribution,plus,minus]
      · obtain ⟨a,ha⟩ := (ih tailValid _).mp neg
        obtain ⟨b,hb⟩ := extend c cs fresh a false
        refine ⟨b,?_⟩
        rw [hb,ha]
        apply Prod.ext <;> simp [contribution,plus]
    · rintro ⟨a,rfl⟩
      have live := (ih tailValid _).mpr ⟨a,rfl⟩
      have bounds := read_bound a (c::cs)
      have b1 : |(read a (c::cs)).1|≤(cap:Int) := bounds.1.trans (by exact_mod_cast valid.2.1)
      have b2 : |(read a (c::cs)).2|≤(cap:Int) := bounds.2.trans (by exact_mod_cast valid.2.2)
      refine List.mem_filter.mpr ⟨(box_exact cap _).mpr ⟨b1,b2⟩,?_⟩
      unfold accepted
      cases h : a c.1
      · have eq : plus (read a (c::cs)) c.2=read a cs := by
          apply Prod.ext <;> simp [read,h,contribution,plus]
        exact Bool.or_eq_true_iff.mpr (Or.inr (by rw [eq]; exact List.contains_iff_mem.mpr live))
      · have eq : minus (read a (c::cs)) c.2=read a cs := by
          apply Prod.ext <;> simp [read,h,contribution,plus,minus]
        exact Bool.or_eq_true_iff.mpr (Or.inl (by rw [eq]; exact List.contains_iff_mem.mpr live))

theorem box_length (cap : Nat) : (box cap).length=(2*cap+1)^2 := by
  unfold box TallyProject.box
  simp [List.length_flatMap,pow_two,Function.comp_def]

theorem reach_length (cap : Nat) (cs : Columns) : (reach cap cs).length≤(2*cap+1)^2 := by
  cases cs with
  | nil => simp [reach,pow_two]
  | cons c cs => rw [reach_cons,step,←box_length]; exact List.length_filter_le _ _

#print axioms read_bound
#print axioms reach_exact
#print axioms reach_length

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach
