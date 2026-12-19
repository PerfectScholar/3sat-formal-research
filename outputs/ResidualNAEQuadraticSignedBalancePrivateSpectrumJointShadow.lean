import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedJointNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointShadow

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 2000000

abbrev Tags := Bool×Bool
abbrev Form := Bool×Bool

def feasible (cap : Nat) (r q : TallyRow) : List JointReach.Point :=
  (JointReach.reach cap (JointReach.align r.1 q.1)).filter fun z=>r.2.contains z.1 && q.2.contains z.2

def bitImage (r q : TallyRow) (z : JointReach.Point) : Tags :=
  (TallyAffine.residue r.1 true z.1,TallyAffine.residue q.1 true z.2)

def image (cap : Nat) (r q : TallyRow) : List Tags := ((feasible cap r q).map (bitImage r q)).dedup

def tags (r q : TallyRow) (a : Nat→Bool) : Tags := (TallyShadow.tag r.1 a,TallyShadow.tag q.1 a)

theorem bit_exact (v : Vector) (a : Nat→Bool) :
    TallyAffine.residue v true (Gram.read a v)=TallyShadow.tag v a := by
  apply Bool.eq_iff_iff.mpr
  rw [TallyAffine.residue_exact,TallyShadow.tag_exact]

theorem image_exact (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q) (b : Tags) :
    b∈image cap r q↔∃ a : Nat→Bool,Direction.Holds a r ∧ Direction.Holds a q ∧ tags r q a=b := by
  constructor
  · intro hit
    obtain ⟨z,zm,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hit)
    have ⟨live,works⟩ := List.mem_filter.mp zm
    obtain ⟨a,reads⟩ := (JointReach.aligned_reachable cap r.1 q.1 rv.2 qv.2 z).mp live
    have one := congrArg Prod.fst reads
    have two := congrArg Prod.snd reads
    change Gram.read a r.1=z.1 at one
    change Gram.read a q.1=z.2 at two
    obtain ⟨hr,hq⟩ := Bool.and_eq_true_iff.mp works
    refine ⟨a,?_,?_,?_⟩
    · unfold Direction.Holds
      rw [one]; exact List.contains_iff_mem.mp hr
    · unfold Direction.Holds
      rw [two]; exact List.contains_iff_mem.mp hq
    · rw [←eq]
      unfold tags bitImage
      rw [←one,←two,bit_exact,bit_exact]
  · rintro ⟨a,hr,hq,rfl⟩
    let z := (Gram.read a r.1,Gram.read a q.1)
    have live := (JointReach.aligned_reachable cap r.1 q.1 rv.2 qv.2 z).mpr ⟨a,rfl⟩
    have works : z∈feasible cap r q := List.mem_filter.mpr ⟨live,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr hr,List.contains_iff_mem.mpr hq⟩⟩
    apply List.mem_dedup.mpr
    refine List.mem_map.mpr ⟨z,works,?_⟩
    unfold bitImage tags z
    rw [bit_exact,bit_exact]

def linearForm (f : Form) (b : Tags) : Bool := (f.1 && b.1) ^^ (f.2 && b.2)

def formCore (r q : TallyRow) (f : Form) : Vertices :=
  (if f.1 then TallyAffine.parityCore r.1 else [])++(if f.2 then TallyAffine.parityCore q.1 else [])

def formEquation (r q : TallyRow) (f : Form) (b : Bool) : Eqn :=
  WidePortObstruction.ParityRow.Bank.equation (formCore r q f,b)

theorem odd_append (p q : Vertices) (a : Nat→Bool) :
    AffineProjection.odd ((p++q).countP (Literal.eval a))=
      (AffineProjection.odd (p.countP (Literal.eval a)) ^^ AffineProjection.odd (q.countP (Literal.eval a))) := by
  rw [List.countP_append]
  generalize p.countP (Literal.eval a)=n
  generalize q.countP (Literal.eval a)=m
  unfold AffineProjection.odd
  have nCases : n%2=0∨n%2=1 := by omega
  have mCases : m%2=0∨m%2=1 := by omega
  rcases nCases with hn|hn <;> rcases mCases with hm|hm <;>
    simp [hn,hm] <;> omega

theorem form_exact (r q : TallyRow) (f : Form) (b : Bool) (a : Nat→Bool) :
    (formEquation r q f b).Holds a↔linearForm f (tags r q a)=b := by
  unfold formEquation
  rw [WidePortObstruction.ParityRow.Bank.equation_exact,←WidePortObstruction.ParityRow.Bank.odd_target,
    formCore,odd_append]
  rcases f with ⟨f,g⟩
  cases f <;> cases g <;> simp [linearForm,tags,TallyShadow.tag,AffineProjection.odd]

def possible (xs : List Tags) (f : Form) (b : Bool) : Bool := xs.any fun z=>linearForm f z==b

def formShadow (r q : TallyRow) (xs : List Tags) (f : Form) : Equations :=
  (if possible xs f false then [] else [formEquation r q f true])++
  (if possible xs f true then [] else [formEquation r q f false])

theorem form_shadow_exact (r q : TallyRow) (xs : List Tags) (f : Form) (a : Nat→Bool) :
    (formShadow r q xs f).Holds a↔possible xs f (linearForm f (tags r q a))=true := by
  cases b : linearForm f (tags r q a) <;> cases p : possible xs f false <;> cases q' : possible xs f true <;>
    simp [formShadow,p,q',AffineSystem.Holds,form_exact,b]

def forms : List Form := [(true,false),(false,true),(true,true)]

def pairShadow (cap : Nat) (r q : TallyRow) : Equations :=
  forms.flatMap (formShadow r q (image cap r q))

theorem pair_shadow_exact (cap : Nat) (r q : TallyRow) (a : Nat→Bool) :
    (pairShadow cap r q).Holds a↔∀ f∈forms,possible (image cap r q) f (linearForm f (tags r q a))=true := by
  constructor
  · intro h f fm
    exact (form_shadow_exact r q _ f a).mp (fun e em=>h e (List.mem_flatMap.mpr ⟨f,fm,em⟩))
  · intro h e em
    obtain ⟨f,fm,hit⟩ := List.mem_flatMap.mp em
    exact (form_shadow_exact r q _ f a).mpr (h f fm) e hit

theorem pair_shadow_sound (cap : Nat) (r q : TallyRow) (rv : TallyProject.Valid cap r) (qv : TallyProject.Valid cap q)
    (a : Nat→Bool) (hr : Direction.Holds a r) (hq : Direction.Holds a q) : (pairShadow cap r q).Holds a := by
  have bm := (image_exact cap r q rv qv (tags r q a)).mpr ⟨a,hr,hq,rfl⟩
  apply (pair_shadow_exact cap r q a).mpr
  intro f _
  exact List.any_eq_true.mpr ⟨tags r q a,bm,by simp⟩

theorem pair_members (rs : TallyRows) (p : TallyRow×TallyRow) (pm : p∈CliqueBalance.pairs rs) : p.1∈rs ∧ p.2∈rs := by
  induction rs with
  | nil => simp [CliqueBalance.pairs,CliqueBalance.tails] at pm
  | cons r rs ih =>
    rw [CliqueBalance.pairs_cons] at pm
    rcases List.mem_append.mp pm with first|later
    · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp first
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ qm⟩
    · have both := ih later
      exact ⟨List.mem_cons_of_mem _ both.1,List.mem_cons_of_mem _ both.2⟩

def shadow (cap : Nat) (s : TallyState) : Equations :=
  TallyShadow.shadow cap s++(CliqueBalance.pairs s.2).flatMap (fun p=>pairShadow cap p.1 p.2)

theorem shadow_exact (cap : Nat) (s : TallyState) (a : Nat→Bool) :
    (shadow cap s).Holds a↔(TallyShadow.shadow cap s).Holds a ∧
      ∀ p∈CliqueBalance.pairs s.2,∀ f∈forms,possible (image cap p.1 p.2) f (linearForm f (tags p.1 p.2 a))=true := by
  constructor
  · intro h
    refine ⟨fun e em=>h e (List.mem_append_left _ em),?_⟩
    intro p pm
    exact (pair_shadow_exact cap p.1 p.2 a).mp (fun e em=>h e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,pm,em⟩)))
  · rintro ⟨linear,pairs⟩ e em
    rcases List.mem_append.mp em with left|right
    · exact linear e left
    · obtain ⟨p,pm,hit⟩ := List.mem_flatMap.mp right
      exact (pair_shadow_exact cap p.1 p.2 a).mpr (pairs p pm) e hit

theorem shadow_sound (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) (fit : Direction.Models s a) :
    (shadow cap s).Holds a := by
  apply (shadow_exact cap s a).mpr
  refine ⟨TallyShadow.shadow_sound cap s valid a fit,?_⟩
  intro p pm
  have both := pair_members s.2 p pm
  exact (pair_shadow_exact cap p.1 p.2 a).mp (pair_shadow_sound cap p.1 p.2 (valid p.1 both.1) (valid p.2 both.2) a (fit.2 p.1 both.1) (fit.2 p.2 both.2))

def prune (cap : Nat) (s : TallyState) : TallyState :=
  let g := shadow cap s
  (g,(TallyShadow.kept cap g s.2).map (TallyShadow.shrink cap g))

theorem prune_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models (prune cap s) a↔Direction.Models s a := by
  let g := shadow cap s
  constructor
  · intro fit
    have linear : g.Holds a := fit.1
    refine ⟨(TallyShadow.shadow_exact cap s a).mp ((shadow_exact cap s a).mp linear).1 |>.1,?_⟩
    intro r rm
    by_cases full : TallyShadow.universal cap g r=true
    · exact TallyShadow.universal_sound cap g r (valid r rm) a linear full
    · have present : r∈TallyShadow.kept cap g s.2 := List.mem_filter.mpr ⟨rm,by simp [full]⟩
      exact (TallyShadow.shrink_exact cap g r (valid r rm) a linear).mp (fit.2 _ (List.mem_map_of_mem present))
  · intro fit
    have linear := shadow_sound cap s valid a fit
    refine ⟨linear,?_⟩
    intro q qm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
    exact (TallyShadow.shrink_exact cap g r (valid r (List.mem_filter.mp rm).1) a linear).mpr (fit.2 r (List.mem_filter.mp rm).1)

def solve (cap : Nat) (s : TallyState) : Option Bool := TallyAffine.decideAffine (prune cap s)

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  (TallyAffine.decide_affine_exact _ b hit).trans (exists_congr (prune_exact cap s valid))

#print axioms image_exact
#print axioms form_exact
#print axioms pair_shadow_exact
#print axioms shadow_exact
#print axioms prune_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointShadow
