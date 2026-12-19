import ResidualHornSharedAffineSolve
import ResidualAffineEmptyThreeEncoding

/-! An exact three-literal row becomes a private odd-parity triple and three
Horn binary implications to its source literals. All local traces are exact
in their respective languages, while their simultaneous satisfiability
preserves the source formula. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open SharedClosure (Blocks boardModel shared eligible eligible_exact Trace)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (twist twist_holds)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Entry := Clause Nat × Nat

def visible (l : Literal Nat) : Literal Nat := (2*l.1,l.2)

def slot (i j : Nat) : Nat := 6*i+2*j+1

def band (i : Nat) : List Nat := [slot i 0,slot i 1,slot i 2]

def odd (i : Nat) : Mixed := ([⟨band i,true⟩],[])

def link (u : Nat) (l : Literal Nat) : Mixed := ([],[[(u,false),visible l]])

def ties (r : Clause Nat) (i : Nat) : Blocks :=
  [link (slot i 0) (r.getD 0 (0,false)),link (slot i 1) (r.getD 1 (0,false)),
   link (slot i 2) (r.getD 2 (0,false))]

def packet (p : Entry) : Blocks := odd p.2 :: ties p.1 p.2

def encode (f : CNF Nat) : Blocks := f.zipIdx.flatMap packet

theorem encode_length (f : CNF Nat) : (encode f).length = 4*f.length := by
  have count (ps : List Entry) : (ps.flatMap packet).length = 4*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [packet,ties,ih,Nat.mul_succ,Nat.add_comm]; omega
  simpa [encode] using count f.zipIdx

theorem packet_cases {p : Entry} {b : Mixed} :
    b ∈ packet p ↔ b = odd p.2 ∨ ∃ j < 3,b = link (slot p.2 j) (p.1.getD j (0,false)) := by
  simp only [packet,ties,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h | h | h | h)
    · exact .inl h
    · exact .inr ⟨0,by decide,h⟩
    · exact .inr ⟨1,by decide,h⟩
    · exact .inr ⟨2,by decide,h⟩
  · rintro (h | ⟨j,small,h⟩)
    · exact .inl h
    · have poss : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases poss with rfl | rfl | rfl
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))

theorem band_nodup (i : Nat) : (band i).Nodup := by simp [band,slot]

theorem bands_disjoint {i k : Nat} (different : i ≠ k) : List.Disjoint (band i) (band k) := by
  intro v ha hb
  simp only [band,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h <;> simp only [slot] at h <;> omega

theorem slot_ne_master (i j n : Nat) : slot i j ≠ 2*n := by dsimp [slot]; omega

theorem odd_exact (i : Nat) (a : Assignment) :
    MixedHolds (odd i) a ↔ (a (slot i 0) ^^ (a (slot i 1) ^^ a (slot i 2))) = true := by
  change (AffineSystem.Holds [⟨band i,true⟩] a ∧ true = true) ↔ _
  simp [AffineSystem.Holds,AffineEquation.Holds,band,Bool.add_eq_xor]

theorem link_exact (u : Nat) (l : Literal Nat) (a : Assignment) :
    MixedHolds (link u l) a ↔ (a u = true → (visible l).eval a = true) := by
  change (AffineSystem.Holds [] a ∧ CNF.eval a [[(u,false),visible l]] = true) ↔ _
  cases h : a u <;> simp [h,AffineSystem.Holds,CNF.eval_cons,Clause.eval_cons,Literal.eval]

def project (a : Assignment) (v : Nat) : Bool := a (2*v)

theorem visible_eval (l : Literal Nat) (a : Assignment) : (visible l).eval a = l.eval (project a) := rfl

def pick (j : Nat) (x y z : Bool) : Bool :=
  if j = 0 then x else if j = 1 then !x && y else !x && !y && z

private theorem pick_parity (x y z : Bool) :
    (pick 0 x y z ^^ (pick 1 x y z ^^ pick 2 x y z)) = (x || (y || z)) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem pick_live (x y z : Bool) :
    (pick 0 x y z = true → x = true) ∧ (pick 1 x y z = true → y = true) ∧
      (pick 2 x y z = true → z = true) := by
  cases x <;> cases y <;> cases z <;> decide

def extend (f : CNF Nat) (a : Assignment) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v/2) else
    let r := f[v/6]?.getD []
    pick ((v%6)/2) ((r.getD 0 (0,false)).eval a) ((r.getD 1 (0,false)).eval a) ((r.getD 2 (0,false)).eval a)

theorem extend_master (f : CNF Nat) (a : Assignment) (v : Nat) : extend f a (2*v) = a v := by
  have even : (2*v) % 2 = 0 := by omega
  have half : (2*v) / 2 = v := by omega
  simp [extend,even,half]

theorem extend_slot {f : CNF Nat} {r : Clause Nat} {i j : Nat}
    (used : (r,i) ∈ f.zipIdx) (small : j < 3) (a : Assignment) :
    extend f a (slot i j) = pick j ((r.getD 0 (0,false)).eval a)
      ((r.getD 1 (0,false)).eval a) ((r.getD 2 (0,false)).eval a) := by
  have got := List.mk_mem_zipIdx_iff_getElem?.mp used
  have odd : slot i j % 2 ≠ 0 := by dsimp [slot]; omega
  have part : slot i j / 6 = i := by dsimp [slot]; omega
  have pos : (slot i j % 6) / 2 = j := by dsimp [slot]; omega
  simp [extend,odd,part,pos,got]

private theorem reads_clause (r : Clause Nat) (width : r.length = 3) (a : Assignment) :
    r.eval a = ((r.getD 0 (0,false)).eval a ||
      ((r.getD 1 (0,false)).eval a || (r.getD 2 (0,false)).eval a)) := by
  rcases r with _ | ⟨l, _ | ⟨m, _ | ⟨n, _ | ⟨e,t⟩⟩⟩⟩ <;> simp_all [Clause.eval_cons]

theorem projects_models {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {a : Assignment}
    (model : boardModel (encode f) a) : f.eval (project a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,used⟩ := List.mem_iff_getElem?.mp hr
  have selected : (r,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr used
  have inside {b : Mixed} (hb : b ∈ packet (r,i)) : MixedHolds b a :=
    model b (List.mem_flatMap.mpr ⟨(r,i),selected,hb⟩)
  have oddness := (odd_exact i a).mp (inside (packet_cases.mpr (.inl rfl)))
  have linkRead (j : Nat) (small : j < 3) (on : a (slot i j) = true) :
      (r.getD j (0,false)).eval (project a) = true := by
    rw [← visible_eval]
    exact (link_exact ..).mp (inside (packet_cases.mpr (.inr ⟨j,small,rfl⟩))) on
  rw [reads_clause r (width r hr)]
  simp only [Bool.or_eq_true]
  cases h0 : a (slot i 0)
  · cases h1 : a (slot i 1)
    · have h2 : a (slot i 2) = true := by simpa [h0,h1] using oddness
      exact .inr (.inr (linkRead 2 (by decide) h2))
    · exact .inr (.inl (linkRead 1 (by decide) h1))
  · exact .inl (linkRead 0 (by decide) h0)

theorem extends_models {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) {a : Assignment}
    (model : f.eval a = true) : boardModel (encode f) (extend f a) := by
  intro b hb
  obtain ⟨⟨r,i⟩,used,inPacket⟩ := List.mem_flatMap.mp hb
  have hr := List.fst_mem_of_mem_zipIdx used
  have h := (CNF.eval_eq_true_iff ..).mp model r hr
  rcases packet_cases.mp inPacket with rfl | ⟨j,small,rfl⟩
  · rw [odd_exact,extend_slot used (by decide),extend_slot used (by decide),extend_slot used (by decide),pick_parity]
    exact (reads_clause r (width r hr) a) ▸ h
  · apply (link_exact ..).mpr
    rw [extend_slot used small,visible_eval]
    have projected : project (extend f a) = a := funext (extend_master f a)
    rw [projected]
    have poss : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases poss with rfl | rfl | rfl
    · exact (pick_live ..).1
    · exact (pick_live ..).2.1
    · exact (pick_live ..).2.2

theorem encode_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    (∃ a, boardModel (encode f) a) ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => ⟨project a,projects_models width ha⟩,
    fun ⟨a,ha⟩ => ⟨extend f a,extends_models width ha⟩⟩

theorem odd_shape (i : Nat) : eligible 1 (odd i) = true :=
  (eligible_exact ..).mpr ⟨by simp [odd],fun _ h => nomatch h⟩

theorem link_shape (u : Nat) (l : Literal Nat) : eligible 1 (link u l) = true := by
  apply (eligible_exact ..).mpr
  refine ⟨by simp [link],?_⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  rcases l with ⟨v,k⟩
  cases k <;> simp [Clause.IsHorn,visible]

theorem encode_shape (f : CNF Nat) : ∀ b ∈ encode f,eligible 1 b = true := by
  intro b hb
  obtain ⟨⟨r,i⟩,_,hit⟩ := List.mem_flatMap.mp hb
  rcases packet_cases.mp hit with rfl | ⟨j,_,rfl⟩
  · exact odd_shape i
  · exact link_shape ..

theorem encode_affine_disjoint {f : CNF Nat} {b c : Mixed} (hb : b ∈ encode f) (hc : c ∈ encode f)
    (different : b ≠ c) : List.Disjoint (XORSAT.labels b.1) (XORSAT.labels c.1) := by
  have kind {q : Mixed} (used : q ∈ encode f) : q.1 = [] ∨ ∃ i,q = odd i := by
    obtain ⟨⟨r,i⟩,_,here⟩ := List.mem_flatMap.mp used
    rcases packet_cases.mp here with rfl | ⟨j,_,rfl⟩
    · exact .inr ⟨i,rfl⟩
    · exact .inl rfl
  have onBand {i v : Nat} (used : v ∈ XORSAT.labels (odd i).1) : v ∈ band i := by
    obtain ⟨e,he,seen⟩ := XORSAT.mem_labels.mp used
    obtain rfl := List.mem_singleton.mp he
    exact seen
  intro v hv hw
  rcases kind hb with empty | ⟨i,rfl⟩
  · simp [empty,XORSAT.labels] at hv
  rcases kind hc with empty | ⟨j,rfl⟩
  · simp [empty,XORSAT.labels] at hw
  have ne : i ≠ j := fun h => different (congrArg odd h)
  exact bands_disjoint ne (onBand hv) (onBand hw)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedJoinHardness
