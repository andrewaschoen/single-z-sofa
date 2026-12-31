module

public import Mathlib
public import AmbidextrousSofa.Theorems.Optimality
public import AmbidextrousSofa.Measure.StripBounds
public import AmbidextrousSofa.Measure.RigidInvariance
public import AmbidextrousSofa.Reference.Value

@[expose] public section

/-!
Single-Z moving sofa proof. Intended for vltanh/lean4-ambidextrous-sofa
at 0f24fe48b4cadf02a442420e677b45a036136dbf. No modification of the dependency.
-/
set_option autoImplicit false

-- Anchor
section

/-!
The least-angle argument of The Ambidextrous Moving Sofa, §2.
The time space can be any nonempty compact connected space, e.g. the unit interval.
No monotonicity or finiteness assumption on the visits to either hallway.
-/
open Set

namespace SingleZ

variable {X : Type*} [TopologicalSpace X]

/-- The two pieces of a nontrivial closed cover of a connected space meet. -/
theorem overlap [PreconnectedSpace X] {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (cover : A ∪ B = univ) (a : A.Nonempty) (b : B.Nonempty) : (A ∩ B).Nonempty := by
  have H := isPreconnected_closed_iff.mp (isPreconnected_univ (α := X)) A B ha hb
    cover.symm.subset (by simpa only [univ_inter] using a) (by simpa only [univ_inter] using b)
  simpa only [univ_inter] using H

/-- Every level below the minimum on the overlap is attained on the appropriate side.
Use the truncated closed cover instead of choosing first/last zero times. -/
theorem cover_levels [PreconnectedSpace X] {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (cover : A ∪ B = univ) {p m : X} (hp : p ∈ A) (hm : m ∈ A)
    {f : X → ℝ} (hf : Continuous f) (hmin : ∀ x ∈ A ∩ B, f m ≤ f x) :
    Icc (f p) (f m) ⊆ f '' A := by
  rintro r ⟨hpr, hrm⟩
  rcases hrm.eq_or_lt with h | h
  · exact ⟨m, hm, h.symm⟩
  have hu : IsClosed (A ∩ {x | f x ≤ r}) := ha.inter (isClosed_le hf continuous_const)
  have hv : IsClosed (B ∪ {x | r ≤ f x}) := hb.union (isClosed_le continuous_const hf)
  have huv : (A ∩ {x | f x ≤ r}) ∪ (B ∪ {x | r ≤ f x}) = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases le_total (f x) r with hxr | hrx
    · rcases cover.symm.subset (mem_univ x) with hx | hx
      · exact Or.inl ⟨hx, hxr⟩
      · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hrx)
  obtain ⟨x, ⟨hx, hxr⟩, hxB | hrx⟩ := overlap hu hv huv ⟨p, hp, hpr⟩ ⟨m, Or.inr h.le⟩
  · exact (h.not_ge ((hmin x ⟨hx,hxB⟩).trans hxr)).elim
  · exact ⟨x, hx, le_antisymm hxr hrx⟩

theorem least_overlap [CompactSpace X] [PreconnectedSpace X]
    {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (cover : A ∪ B = univ)
    {p q : X} (hp : p ∈ A) (hq : q ∈ B) {f : X → ℝ} (hf : Continuous f) :
    ∃ m ∈ A ∩ B, (∀ t ∈ A ∩ B, f m ≤ f t) ∧
      Icc (f p) (f m) ⊆ f '' A ∧ Icc (f q) (f m) ⊆ f '' B := by
  obtain ⟨m, hm, hmin⟩ := (ha.inter hb).isCompact.exists_isMinOn
    (overlap ha hb cover ⟨p,hp⟩ ⟨q,hq⟩) hf.continuousOn
  have low : ∀ x ∈ A ∩ B, f m ≤ f x := fun x hx => hmin hx
  exact ⟨m, hm, low, cover_levels ha hb cover hp hm.1 hf low,
    cover_levels hb ha ((union_comm B A).trans cover) hq hm.2 hf
      (fun x hx => low x ⟨hx.2,hx.1⟩)⟩

end SingleZ

end

-- NegScore
section

/-!
Change variables only in the second score. The body need not be centered.
In particular there is no assertion that reflecting a single cap preserves
the meaning of its outgoing wall.
-/
open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

theorem negInterval (l r : ℝ) :
    Neg.neg ⁻¹' Icc (-r) (-l) = Icc l r := by
  ext x
  simp only [mem_preimage, mem_Icc, neg_le_neg_iff, and_comm]

theorem negMiddle (l r : ℝ) :
    Neg.neg ⁻¹' middleHalfInterval (-r) (-l) = middleHalfInterval l r := by
  unfold middleHalfInterval
  convert negInterval (l + (r-l)/4) (r - (r-l)/4) using 3 <;> ring

theorem integrable_neg {l r : ℝ} {d : ℝ → ℝ} (hd : IntegrableOn d (Icc (-r) (-l))) :
    IntegrableOn (d ∘ Neg.neg) (Icc l r) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Icc (a := -r) (b := -l))
  rw [negInterval] at h
  exact (h.integrable_comp hd.aestronglyMeasurable).2 hd

theorem negScore (l r : ℝ) (d n : ℝ → ℝ) :
    spatialScore (Icc l r) (middleHalfInterval l r) (d ∘ Neg.neg) (n ∘ Neg.neg) =
    spatialScore (Icc (-r) (-l)) (middleHalfInterval (-r) (-l)) d n := by
  have e : ∀ (g : ℝ → ℝ) (s : Set ℝ), (∫ x in Neg.neg ⁻¹' s, g (-x)) = ∫ y in s, g y :=
    (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
  unfold spatialScore
  rw [← e (fun x => 1 - d x) (Icc (-r) (-l) \ middleHalfInterval (-r) (-l)),
    ← e n (middleHalfInterval (-r) (-l)), preimage_sdiff, negInterval, negMiddle]
  rfl

end SingleZ
end
end

-- Corridor
section

/-! Coordinate model of one continuous passage in a truncated Z. -/
open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

def corridor (d : ℝ) : Set Plane := {p | -1 ≤ p.1 ∧ p.1 ≤ d+1 ∧
  (p.2 < 0 → d ≤ p.1) ∧ (1 < p.2 → p.1 ≤ 0)}

def entry : Set Plane := {p | -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2}
def exitArm (d : ℝ) : Set Plane := {p | d ≤ p.1 ∧ p.1 ≤ d+1 ∧ p.2 ≤ 1}

def half (p : Plane) : Plane := (-p.1, 1-p.2)

@[simp] theorem half_half (p : Plane) : half (half p) = p := by simp [half]

theorem half_rigid : half = rigidMap Real.pi (0,1) := by
  funext p
  ext <;> simp [half, rigidMap, rotate]
  ring

theorem cont_half : Continuous half := by rw [half_rigid]; exact continuous_rigidMap _ _

theorem area_half (S : Set Plane) : volume.real (half '' S) = volume.real S := by
  rw [half_rigid, volumeReal_image_rigidMap]

theorem strip_half {S : Set Plane} (h : S ⊆ unitStrip) : half '' S ⊆ unitStrip := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨sub_nonneg.mpr (h hp).2, sub_le_self _ (h hp).1⟩

def distSq (p q : Plane) := (p.1-q.1)^2 + (p.2-q.2)^2

theorem distSq_rigid (a : ℝ) (v p q : Plane) :
    distSq (rigidMap a v p) (rigidMap a v q) = distSq p q := by
  simp only [distSq, rigidMap, rotate, Prod.fst_add, Prod.snd_add]
  linear_combination ((p.1-q.1)^2 + (p.2-q.2)^2) * Real.sin_sq_add_cos_sq a

def short (S : Set Plane) (d : ℝ) := ∀ p ∈ S, ∀ q ∈ S, distSq p q ≤ d^2

variable {X : Type*} [TopologicalSpace X]

structure Motion (X : Type*) [TopologicalSpace X] where
  angle : X → ℝ
  shift : X → Plane
  ca : Continuous angle
  cs : Continuous shift

def Motion.atTime (g : Motion X) (t : X) := rigidMap (g.angle t) (g.shift t)

theorem Motion.cont (g : Motion X) (p : Plane) : Continuous fun t => g.atTime t p := by
  have := g.ca
  have := g.cs
  unfold atTime rigidMap rotate
  fun_prop

structure PassageZ (S : Set Plane) (d : ℝ) (g : Motion X) (a b : X) : Prop where
  pos : 0 < d
  inside : ∀ t, ∀ p ∈ S, g.atTime t p ∈ corridor d
  start : ∀ p ∈ S, g.atTime a p ∈ entry
  finish : ∀ p ∈ S, g.atTime b p ∈ exitArm d

variable {S : Set Plane} {d : ℝ} {g : Motion X} {a b : X}
def leftTimes (g : Motion X) (S : Set Plane) : Set X :=
  {t | ∀ p ∈ S, 0 ≤ (g.atTime t p).2}
def rightTimes (g : Motion X) (S : Set Plane) : Set X :=
  {t | ∀ p ∈ S, (g.atTime t p).2 ≤ 1}

theorem left_closed : IsClosed (leftTimes g S) := by
  rw [show leftTimes g S = ⋂ p ∈ S, {t | 0 ≤ (g.atTime t p).2} by ext; simp [leftTimes]]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le continuous_const (g.cont p).snd

theorem right_closed : IsClosed (rightTimes g S) := by
  rw [show rightTimes g S = ⋂ p ∈ S, {t | (g.atTime t p).2 ≤ 1} by ext; simp [rightTimes]]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (g.cont p).snd continuous_const

/-- Separation includes equality with the diameter. -/
theorem PassageZ.cover (h : PassageZ S d g a b) (hs : short S d) :
    leftTimes g S ∪ rightTimes g S = univ := by
  refine eq_univ_of_forall fun t => ?_
  by_contra hn
  simp only [mem_union, leftTimes, rightTimes, mem_ofPred_eq] at hn
  push Not at hn
  obtain ⟨⟨p,hp,hp'⟩, q,hq,hq'⟩ := hn
  have h1 := (h.inside t p hp).2.2.1 hp'
  have h2 := (h.inside t q hq).2.2.2 hq'
  have hdist : distSq (g.atTime t p) (g.atTime t q) ≤ d^2 := by
    rw [Motion.atTime, distSq_rigid]
    exact hs p hp q hq
  unfold distSq at hdist
  have hx : d^2 ≤ ((g.atTime t p).1 - (g.atTime t q).1)^2 :=
    pow_le_pow_left₀ h.pos.le (by linarith) 2
  have hy : 0 < ((g.atTime t p).2 - (g.atTime t q).2)^2 := sq_pos_of_ne_zero (by linarith)
  linarith

theorem PassageZ.anchor [CompactSpace X] [PreconnectedSpace X]
    (h : PassageZ S d g a b) (sep : leftTimes g S ∪ rightTimes g S = univ) :
    ∃ m ∈ leftTimes g S ∩ rightTimes g S,
      (∀ t ∈ leftTimes g S ∩ rightTimes g S, g.angle m ≤ g.angle t) ∧
      Icc (g.angle a) (g.angle m) ⊆ g.angle '' leftTimes g S ∧
      Icc (g.angle b) (g.angle m) ⊆ g.angle '' rightTimes g S :=
  least_overlap left_closed right_closed sep (fun p hp => (h.start p hp).2.2)
    (fun p hp => (h.finish p hp).2.2) g.ca

end SingleZ
end
end

-- Charts
section

/-! The two angle charts. A half-turn is orientation preserving. -/
open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

def Fits (S : Set Plane) (r : ℝ) :=
  ∃ v : Plane, ∀ p ∈ S, rigidMap (-r) v p ∈ lowerHall

def EndFits (S : Set Plane) (r : ℝ) :=
  ∃ v : Plane, ∀ p ∈ S, rigidMap (-r) v p ∈ lowerOutgoingArm

variable {S : Set Plane} {d r : ℝ} {p : Plane}

theorem fitsFrame (h : Fits S r) :
    ∃ a b, S ⊆ frameHall (unitNormal r) (companionNormal r) a b := by
  obtain ⟨v,hv⟩ := h
  exact ⟨-v.1,-v.2, fun p hp => (rigidMap_mem_lowerHall_iff _ _ _).mp (hv p hp)⟩

theorem endStrip (h : EndFits S r) :
    ∃ a, ∀ p ∈ S, a ≤ coordDot p (unitNormal r) ∧ coordDot p (unitNormal r) ≤ a+1 := by
  obtain ⟨v,hv⟩ := h
  refine ⟨-v.1, fun p hp => ?_⟩
  obtain ⟨hl,hu,-⟩ := hv p hp
  simp only [rigidMap, rotate, Real.cos_neg, Real.sin_neg, Prod.fst_add, coordDot, unitNormal]
    at hl hu ⊢
  constructor <;> linarith

theorem hall_left (hp : p ∈ corridor d) (h : 0 ≤ p.2) : half p ∈ lowerHall := by
  rcases le_or_gt p.2 1 with h1 | h1
  · exact Or.inl ⟨by change -p.1 ≤ 1; linarith [hp.1], sub_nonneg.mpr h1, sub_le_self _ h⟩
  · exact Or.inr ⟨neg_nonneg.mpr (hp.2.2.2 h1), by change -p.1 ≤ 1; linarith [hp.1],
      sub_le_self _ h⟩

theorem hall_right (hp : p ∈ corridor d) (h : p.2 ≤ 1) : p - (d,0) ∈ lowerHall := by
  have hx : p.1 - d ≤ 1 := by linarith [hp.2.1]
  rcases le_or_gt 0 p.2 with h1 | h1
  · exact Or.inl ⟨hx, by simpa using h1, by simpa using h⟩
  · exact Or.inr ⟨sub_nonneg.mpr (hp.2.2.1 h1), hx, by simpa using h⟩

theorem half_conjugate (a : ℝ) (v p : Plane) :
    rigidMap a (half v - rotate a (0,1)) (half p) = half (rigidMap a v p) := by
  apply Prod.ext <;> simp [rigidMap, rotate, half] <;> ring

variable {X : Type*} [TopologicalSpace X] {g : Motion X} {a b m t : X}

def Motion.ang (g : Motion X) (m t : X) := g.angle m - g.angle t
def Motion.del (g : Motion X) (m t : X) :=
  g.shift t - rotate (-(g.ang m t)) (g.shift m)
def Motion.base (g : Motion X) (S : Set Plane) (m : X) := g.atTime m '' S

theorem Motion.recover (g : Motion X) (m t : X) (p : Plane) :
    rigidMap (-(g.ang m t)) (g.del m t) (g.atTime m p) = g.atTime t p := by
  simp only [Motion.atTime, Motion.del, rigidMap, rotate_add_vector, rotate_rotate,
    ang, neg_sub, sub_add_cancel]
  abel

theorem Motion.toRight (g : Motion X) (m t : X) (p : Plane) (d : ℝ) :
    rigidMap (-(g.ang m t)) (g.del m t - (d,0)) (g.atTime m p) = g.atTime t p - (d,0) := by
  rw [← g.recover m t p]
  unfold rigidMap
  abel

theorem PassageZ.left (h : PassageZ S d g a b) (m : X) (ht : t ∈ leftTimes g S) :
    Fits (half '' g.base S m) (g.ang m t) := by
  refine ⟨half (g.del m t) - rotate (-(g.ang m t)) (0,1), ?_⟩
  rintro _ ⟨_, ⟨p,hp,rfl⟩, rfl⟩
  rw [half_conjugate, Motion.recover]
  exact hall_left (h.inside t p hp) (ht p hp)

theorem PassageZ.right (h : PassageZ S d g a b) (m : X) (ht : t ∈ rightTimes g S) :
    Fits (g.base S m) (g.ang m t) := by
  refine ⟨g.del m t - (d,0), ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rw [g.toRight]
  exact hall_right (h.inside t p hp) (ht p hp)

theorem PassageZ.leftEnd (h : PassageZ S d g a b) (m : X) :
    EndFits (half '' g.base S m) (g.ang m a) := by
  refine ⟨half (g.del m a) - rotate (-(g.ang m a)) (0,1), ?_⟩
  rintro _ ⟨_, ⟨p,hp,rfl⟩, rfl⟩
  rw [half_conjugate, Motion.recover]
  obtain ⟨x,y,z⟩ := h.start p hp
  exact ⟨neg_nonneg.mpr y, by change -(g.atTime a p).1 ≤ 1; linarith, sub_le_self _ z⟩

theorem PassageZ.rightEnd (h : PassageZ S d g a b) (m : X) :
    EndFits (g.base S m) (g.ang m b) := by
  refine ⟨g.del m b - (d,0), ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rw [g.toRight]
  obtain ⟨x,y,z⟩ := h.finish p hp
  exact ⟨sub_nonneg.mpr x, by change (g.atTime b p).1 - d ≤ 1; linarith, by simpa using z⟩

end SingleZ
end
end

-- Reach
section

open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

variable {S : Set Plane} {r : ℝ}

theorem no_wrong (hs : S ⊆ unitStrip) (hv : √2 < volume.real S)
    (hf : Fits S (-(Real.pi/4))) : False := by
  obtain ⟨x,y,h⟩ := fitsFrame hf
  exact hv.not_ge (volumeReal_le_sqrt_two_of_wrongWay_frameHall hs h)

theorem end_reach (hs : S ⊆ unitStrip) (hv : √2 < volume.real S)
    (hf : EndFits S r) (hr : -(Real.pi/4) < r) : Real.pi/4 < r := by
  obtain ⟨x,hx⟩ := endStrip hf
  exact lt_of_not_ge fun h => hv.not_ge
    (volumeReal_le_sqrt_two_of_unitStrip_and_smallAngleStrip hs ⟨hr.le,h⟩ hx)

/-- Truncation retains the actual outgoing wall for a partial turn and uses the
original strip for a full one. -/
theorem angular_of_levels (hk : IsCompact S) (hn : S.Nonempty) (hs : S ⊆ unitStrip)
    (hr : Real.pi/4 < r) (hend : EndFits S r) (levels : ∀ t ∈ Ioo 0 r, Fits S t) :
    ∃ α, Real.pi/4 < α ∧ AngularConstraints S (upperHullCap S) α := by
  let L := Real.pi/2
  have hp : Real.pi/4 < min L r := lt_min (by unfold L; linarith [Real.pi_pos]) hr
  refine ⟨min L r, hp, ?_⟩
  suffices h : AngularConstraints S (actualHull S) (min L r) from
    h.upperCap (isCompact_actualHull hk) (actualHull_nonempty hn)
      (fun _ hx => (actualHull_subset_unitStrip hs hx).1)
  refine ⟨by linarith [Real.pi_pos], min_le_left _ _, ?_, ?_⟩
  · intro t ht
    obtain ⟨x,y,h⟩ := fitsFrame (levels t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩)
    exact subset_hullCanonicalHall_of_subset_frameHall hk hn h
  · intro p hx
    rw [support_actualHull hk hn]
    rcases le_total L r with h | h
    · rw [min_eq_left h]
      have htop : support S (0,1) ≤ 1 :=
        support_le_of_forall hn fun q hq => by simpa [coordDot] using (hs hq).2
      simp only [L, unitNormal, Real.cos_pi_div_two, Real.sin_pi_div_two,
        coordDot, mul_zero, mul_one, zero_add]
      linarith [(hs hx).1]
    · rw [min_eq_right h]
      obtain ⟨x,hx'⟩ := endStrip hend
      have := support_le_of_forall hn (fun q hq => (hx' q hq).2)
      linarith [(hx' p hx).1]

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  {g : Motion X} {a b m : X} {d : ℝ}

theorem PassageZ.all_angles (h : PassageZ S d g a b)
    (sep : leftTimes g S ∪ rightTimes g S = univ)
    (hs : g.base S m ⊆ unitStrip) (hv : √2 < volume.real (g.base S m)) (t : X) :
    -(Real.pi/4) < g.ang m t := by
  by_contra! hneg
  have hf : Continuous (g.ang m) := continuous_const.sub g.ca
  have hz : g.ang m m = 0 := sub_self _
  obtain ⟨u,_,hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ m)
    hf.continuousOn (show -(Real.pi/4) ∈ Icc (g.ang m t) (g.ang m m) from
      ⟨hneg, by linarith [Real.pi_pos]⟩)
  rcases sep.symm.subset (mem_univ u) with hl | hr
  · exact no_wrong (strip_half hs) (by rwa [area_half]) (hu ▸ h.left m hl)
  · exact no_wrong hs hv (hu ▸ h.right m hr)

omit [PreconnectedSpace X] in
theorem get_fits {E : Set X} {j : X} (hl : Icc (g.angle j) (g.angle m) ⊆ g.angle '' E)
    (hp : ∀ {u}, u ∈ E → Fits S (g.ang m u)) :
    ∀ t ∈ Ioo 0 (g.ang m j), Fits S t := by
  intro t ht
  have hu := ht.2
  unfold Motion.ang at hu
  obtain ⟨u,he,heq⟩ := hl (show g.angle m-t ∈ Icc (g.angle j) (g.angle m)
    from ⟨by linarith,by linarith [ht.1]⟩)
  have hx : g.ang m u = t := by unfold Motion.ang; linarith
  exact hx ▸ hp he

/-- No imposed symmetry, no time monotonicity. All data refer to the same placement. -/
theorem PassageZ.reduce [CompactSpace X] (h : PassageZ S d g a b)
    (sep : leftTimes g S ∪ rightTimes g S = univ)
    (hk : IsCompact S) (hc : IsConnected S) (hv : √2 < volume.real S) :
    ∃ (m : X) (α γ : ℝ), let T := g.base S m
      IsCompact T ∧ IsConnected T ∧ T ⊆ unitStrip ∧ volume.real T = volume.real S ∧
      Real.pi/4 < α ∧ Real.pi/4 < γ ∧
      AngularConstraints T (upperHullCap T) α ∧
      AngularConstraints (half '' T) (upperHullCap (half '' T)) γ := by
  obtain ⟨m,hm,-,la,lb⟩ := h.anchor sep
  have hs : g.base S m ⊆ unitStrip := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hm.1 p hp, hm.2 p hp⟩
  have tk : IsCompact (g.base S m) := hk.image (continuous_rigidMap _ _)
  have tc : IsConnected (g.base S m) := hc.image _ (continuous_rigidMap _ _).continuousOn
  have tv : volume.real (g.base S m) = volume.real S := volumeReal_image_rigidMap _ _ _
  have ht : √2 < volume.real (g.base S m) := tv.symm ▸ hv
  have ha := h.all_angles sep hs ht
  obtain ⟨α,hα,hu⟩ := angular_of_levels tk tc.nonempty hs
    (end_reach hs ht (h.rightEnd m) (ha b)) (h.rightEnd m) (get_fits lb (h.right m))
  obtain ⟨γ,hγ,hw⟩ := angular_of_levels (tk.image cont_half) (tc.nonempty.image half)
    (strip_half hs) (end_reach (strip_half hs) (by rwa [area_half]) (h.leftEnd m) (ha a))
    (h.leftEnd m) (get_fits la (h.left m))
  exact ⟨m,α,γ,tk,tc,hs,tv,hα,hγ,hu,hw⟩

end SingleZ
end
end

-- Assembly
section

/-! The signed-fiber assembly for an actual connected body and its half-turn.
Uses Vu-Le's partition identity. The second score keeps its own terminal wall. -/
open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

variable {S : Set Plane} {α γ : ℝ}

theorem endpoints {U : Set Plane} (hU : IsCompact U) (hc : IsConnected U)
    (hs : U ⊆ unitStrip) :
    horizontalLeft (upperHullCap U) = horizontalLeft U ∧
    horizontalRight (upperHullCap U) = horizontalRight U := by
  simp only [horizontalLeft, horizontalRight,
    (hullCaps_horizontalProjection_eq_original hU hc hs).1, and_self]

theorem half_endpoints (hS : IsCompact S) (hc : IsConnected S) :
    horizontalLeft (half '' S) = -horizontalRight S ∧
    horizontalRight (half '' S) = -horizontalLeft S := by
  have hk := hS.image cont_half
  have hc' := hc.image _ cont_half.continuousOn
  apply (Icc_eq_Icc_iff (horizontalLeft_le_horizontalRight hc'.nonempty hk)).mp
  rw [← horizontalProjection_eq_Icc_of_isConnected hk hc']
  have he : horizontalProjection (half '' S) = Neg.neg ⁻¹' horizontalProjection S := by
    ext x
    constructor
    · rintro ⟨_, ⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,(neg_neg p.1).symm⟩
    · rintro ⟨p,hp,hpx⟩
      exact ⟨half p,mem_image_of_mem _ hp,by simp [half,hpx]⟩
  rw [he, horizontalProjection_eq_Icc_of_isConnected hS hc]
  ext x
  simp only [mem_preimage, mem_Icc, neg_le, le_neg, and_comm]

def zEnvelope (S : Set Plane) (α γ : ℝ) :=
  fourWallEnvelope (Icc (horizontalLeft S) (horizontalRight S))
    (roofDeficit (upperHullCap S)) (roofDeficit (upperHullCap (half '' S)) ∘ Neg.neg)
    (partialBarrier (upperHullCap S) α) (partialBarrier (upperHullCap (half '' S)) γ ∘ Neg.neg)

def zLoss (S : Set Plane) (α γ : ℝ) :=
  integratedPartitionDefect (Icc (horizontalLeft S) (horizontalRight S))
    (middleHalfInterval (horizontalLeft S) (horizontalRight S))
    (roofDeficit (upperHullCap S)) (roofDeficit (upperHullCap (half '' S)) ∘ Neg.neg)
    (partialBarrier (upperHullCap S) α) (partialBarrier (upperHullCap (half '' S)) γ ∘ Neg.neg)

theorem contained (hS : IsCompact S) (hc : IsConnected S) (hs : S ⊆ unitStrip)
    (hU : AngularConstraints S (upperHullCap S) α)
    (hV : AngularConstraints (half '' S) (upperHullCap (half '' S)) γ) :
    S ⊆ zEnvelope S α γ := by
  intro p hp
  have hq := mem_image_of_mem half hp
  have hr := (originalPoint_roof_bounds hS hs hp).2
  have hr' := (originalPoint_roof_bounds (hS.image cont_half) (strip_half hs) hq).2
  have hn := hV.partialBarrier_le (strip_half hs) hq
  simp only [half] at hr' hn
  refine ⟨(horizontalProjection_eq_Icc_of_isConnected hS hc).subset
    (mem_image_of_mem Prod.fst hp), ?_, hU.partialBarrier_le hs hp, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, roofDeficit] <;> linarith

theorem zDeficit (C : ℝ) (hS : IsCompact S) (hc : IsConnected S) (hs : S ⊆ unitStrip)
    (hU : AngularConstraints S (upperHullCap S) α)
    (hV : AngularConstraints (half '' S) (upperHullCap (half '' S)) γ) :
    C - volume.real S =
      (C/2 - capScore (upperHullCap S) α) +
      (C/2 - capScore (upperHullCap (half '' S)) γ) +
      zLoss S α γ + volume.real (zEnvelope S α γ \ S) := by
  have hk := hS.image cont_half
  have hc' := hc.image _ cont_half.continuousOn
  have hu := isDownwardCap_upperHullCap hc.nonempty hS hs
  have hv := isDownwardCap_upperHullCap hc'.nonempty hk (strip_half hs)
  have hlr := horizontalLeft_le_horizontalRight hc.nonempty hS
  have hsub := contained hS hc hs hU hV
  have hp := (horizontalProjection_eq_Icc_of_isConnected hS hc).symm.subset
  have h := actualBody_four_term_deficit_identity C hsub hS.measurableSet
    measurableSet_Icc (measurableSet_middleHalfInterval _ _) (middleHalfInterval_subset hlr)
    measure_Icc_lt_top.ne (middleHalfInterval_measure_balance hlr)
    hu.measurable_roofDeficit (hv.measurable_roofDeficit.comp measurable_neg)
    (measurable_partialBarrier hu.isCompact hU.angle_pos hU.angle_le)
    ((measurable_partialBarrier hv.isCompact hV.angle_pos hV.angle_le).comp measurable_neg)
    (hu.integrableOn_roofDeficit_Icc _ _) (integrable_neg (hv.integrableOn_roofDeficit_Icc _ _))
    (integrableOn_partialBarrier_Icc hu.isCompact hU.angle_pos hU.angle_le _ _)
    (integrable_neg (integrableOn_partialBarrier_Icc hv.isCompact hV.angle_pos hV.angle_le _ _))
    ((ae_restrict_mem measurableSet_Icc).mono
      (signedFiberLength_nonneg_on_of_subset_projection hsub hp))
  obtain ⟨a,b⟩ := endpoints hS hc hs
  obtain ⟨c,e⟩ := endpoints hk hc' (strip_half hs)
  obtain ⟨u,v⟩ := half_endpoints hS hc
  rw [capScore, capScore, a,b,c,e,u,v]
  rw [negScore] at h
  exact h

theorem two_scores (hS : IsCompact S) (hc : IsConnected S) (hs : S ⊆ unitStrip)
    (hU : AngularConstraints S (upperHullCap S) α)
    (hV : AngularConstraints (half '' S) (upperHullCap (half '' S)) γ) :
    volume.real S ≤ capScore (upperHullCap S) α +
      capScore (upperHullCap (half '' S)) γ := by
  have hz : 0 ≤ zLoss S α γ := integratedPartitionDefect_nonneg _ _ _ _ _ _
  have hn : 0 ≤ volume.real (zEnvelope S α γ \ S) := measureReal_nonneg
  linarith [zDeficit 0 hS hc hs hU hV]

end SingleZ
end
end

-- Upper
section

open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

/-- A small competitor cannot attain the candidate. -/
theorem small : √2 < M := by
  have h2 : (√2 : ℝ)^2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : 7/5 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hcos : 7/10 < Real.cos beta := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi beta_pos.le
      (show Real.pi/4 ≤ Real.pi by linarith [Real.pi_pos]) beta_lt_pi_div_four.le
    rw [Real.cos_pi_div_four] at h
    linarith
  have hsin : Real.sin beta = Y * Real.cos beta := by
    have hc : 0 < Real.cos beta := by linarith
    exact (div_eq_iff hc.ne').mp (Real.tan_eq_sin_div_cos beta ▸ tan_beta)
  have hb : 1/5 < beta := by
    nlinarith [Real.sin_le beta_pos.le, mul_pos (sub_pos.mpr two_sevenths_lt_Y) (sub_pos.mpr hcos),
      two_sevenths_lt_Y]
  unfold M
  nlinarith [two_sevenths_lt_Y, Real.sqrt_nonneg 2]

/-- The sole external input to the sharp upper bound.
Matches IsDownwardCap.capScore_le_half_M in Analysis.SharpCapBound. -/
def SharpCaps : Prop := ∀ {U : Set Plane}, IsDownwardCap U → ∀ {α : ℝ},
  α ∈ Icc (Real.pi/4) (Real.pi/2) → capScore U α ≤ M/2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
  {g : Motion X} {a b : X} {d : ℝ} {S : Set Plane}

/-- A proof independent of any sharp external inequality. -/
theorem PassageZ.score_reduction (h : PassageZ S d g a b)
    (sep : leftTimes g S ∪ rightTimes g S = univ)
    (hk : IsCompact S) (hc : IsConnected S) (hv : √2 < volume.real S) :
    ∃ (m : X) (α γ : ℝ), let T := g.base S m
      IsDownwardCap (upperHullCap T) ∧ IsDownwardCap (upperHullCap (half '' T)) ∧
      α ∈ Icc (Real.pi/4) (Real.pi/2) ∧ γ ∈ Icc (Real.pi/4) (Real.pi/2) ∧
      volume.real S ≤ capScore (upperHullCap T) α + capScore (upperHullCap (half '' T)) γ := by
  obtain ⟨m,α,γ,tk,tc,ts,tv,ha,hb,hu,hw⟩ := h.reduce sep hk hc hv
  exact ⟨m,α,γ,isDownwardCap_upperHullCap tc.nonempty tk ts,
    isDownwardCap_upperHullCap (tc.nonempty.image half) (tk.image cont_half) (strip_half ts),
    ⟨ha.le,hu.angle_le⟩,⟨hb.le,hw.angle_le⟩,tv ▸ two_scores tk tc ts hu hw⟩

theorem PassageZ.upper (sharp : SharpCaps) (h : PassageZ S d g a b)
    (sep : leftTimes g S ∪ rightTimes g S = univ)
    (hk : IsCompact S) (hc : IsConnected S) : volume.real S ≤ M := by
  rcases le_or_gt (volume.real S) √2 with hsmall | hlarge
  · exact hsmall.trans small.le
  obtain ⟨_,_,_,hu,hw,ha,hb,hbound⟩ := h.score_reduction sep hk hc hlarge
  exact hbound.trans ((add_le_add (sharp hu ha) (sharp hw hb)).trans_eq (add_halves M))

theorem PassageZ.upper_of_short (sharp : SharpCaps) (h : PassageZ S d g a b)
    (hd : short S d) (hk : IsCompact S) (hc : IsConnected S) : volume.real S ≤ M :=
  h.upper sharp (h.cover hd) hk hc

/-- Each score is individually controlled by the actual area deficit.
No information about the order of contacts is used. -/
theorem PassageZ.score_stability (sharp : SharpCaps) (h : PassageZ S d g a b)
    (sep : leftTimes g S ∪ rightTimes g S = univ)
    (hk : IsCompact S) (hc : IsConnected S) (hv : √2 < volume.real S) :
    ∃ (m : X) (α γ : ℝ), let T := g.base S m
      IsDownwardCap (upperHullCap T) ∧ IsDownwardCap (upperHullCap (half '' T)) ∧
      α ∈ Icc (Real.pi/4) (Real.pi/2) ∧ γ ∈ Icc (Real.pi/4) (Real.pi/2) ∧
      M/2 - capScore (upperHullCap T) α ∈ Icc 0 (M-volume.real S) ∧
      M/2 - capScore (upperHullCap (half '' T)) γ ∈ Icc 0 (M-volume.real S) := by
  obtain ⟨m,α,γ,hu,hw,ha,hb,hbnd⟩ := h.score_reduction sep hk hc hv
  have h1 := sharp hu ha
  have h2 := sharp hw hb
  exact ⟨m,α,γ,hu,hw,ha,hb,⟨sub_nonneg.mpr h1,by linarith⟩,
    ⟨sub_nonneg.mpr h2,by linarith⟩⟩

end SingleZ
end
end

-- Splice
section

/-! Join a single lower-hall turn to its reverse conjugated by a half-turn.
All equalities are pointwise in the original labels. -/
open Set AmbidextrousSofa
noncomputable section
namespace SingleZ

abbrev Time := Icc (0:ℝ) 3
def beginTime : Time := ⟨0,by norm_num⟩
def endTime : Time := ⟨3,by norm_num⟩
def revT (t : Time) : ℝ := max (1-t.val) 0
def fwdT (t : Time) : ℝ := max (t.val-2) 0
def midT (t : Time) : ℝ := min (max (t.val-1) 0) 1

theorem rev_in (t : Time) : revT t ∈ motionInterval :=
  ⟨le_max_right _ _,max_le (by linarith [t.property.1]) zero_le_one⟩
theorem fwd_in (t : Time) : fwdT t ∈ motionInterval :=
  ⟨le_max_right _ _,max_le (by linarith [t.property.2]) zero_le_one⟩
theorem mid_in (t : Time) : midT t ∈ motionInterval :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

/-- Half-turn around (w/2,1/2) in body coordinates. -/
def flipBody (w : ℝ) (p : Plane) : Plane := (w-p.1,1-p.2)
def SymmetricAt (S : Set Plane) (w : ℝ) := ∀ p ∈ S, flipBody w p ∈ S

theorem conj (w r : ℝ) (v p : Plane) :
    rigidMap r (half v - rotate r (w,1)) p = half (rigidMap r v (flipBody w p)) := by
  apply Prod.ext <;> simp [rigidMap, half, rotate, flipBody] <;> ring

/-- A single clipped formula, no discontinuous choice between branches. -/
def join (P : RigidMotionPath) (w d : ℝ) : Motion Time where
  angle t := P.angle (revT t) + P.angle (fwdT t)
  shift t := half (P.shift (revT t)) - rotate (P.angle (revT t)) (w,1) +
    ((d+w)*midT t,0) + P.shift (fwdT t)
  ca := (P.continuous_angle.comp_continuous (by unfold revT; fun_prop) rev_in).add
    (P.continuous_angle.comp_continuous (by unfold fwdT; fun_prop) fwd_in)
  cs := by
    have hr : Continuous revT := by unfold revT; fun_prop
    have hf : Continuous fwdT := by unfold fwdT; fun_prop
    have hm : Continuous midT := by unfold midT; fun_prop
    have ha := P.continuous_angle.comp_continuous hr rev_in
    have h1 := P.continuous_shift.comp_continuous hr rev_in
    have h2 := P.continuous_shift.comp_continuous hf fwd_in
    have hrot : Continuous (fun t => rotate (P.angle (revT t)) (w,1)) := by
      change Continuous (fun t => rotate ((P.angle ∘ revT) t) (w,1))
      unfold rotate
      fun_prop
    exact (((cont_half.comp h1).sub hrot).add
      ((continuous_const.mul hm).prodMk continuous_const)).add h2

variable {P : RigidMotionPath} {w d : ℝ} {t : Time}

structure StartsAtId (P : RigidMotionPath) : Prop where
  angle : P.angle 0 = 0
  shift : P.shift 0 = 0

theorem first_piece (h : StartsAtId P) (ht : t.val ≤ 1) (p : Plane) :
    (join P w d).atTime t p = half (P.placement (revT t) (flipBody w p)) := by
  have hf : fwdT t = 0 := max_eq_right (by linarith)
  have hm : midT t = 0 := by
    unfold midT
    rw [max_eq_right (by linarith), min_eq_left zero_le_one]
  simp only [Motion.atTime, join, hf, hm, h.angle, h.shift, add_zero, mul_zero,
    Prod.mk_zero_zero, conj, RigidMotionPath.placement]

theorem middle_piece (h : StartsAtId P) (h1 : 1 ≤ t.val) (h2 : t.val ≤ 2) (p : Plane) :
    (join P w d).atTime t p = p + ((d+w)*midT t-w,0) := by
  have hr : revT t = 0 := max_eq_right (by linarith)
  have hf : fwdT t = 0 := max_eq_right (by linarith)
  apply Prod.ext <;> simp [Motion.atTime, join, hr, hf, h.angle, h.shift, rigidMap, half]
  ring

theorem last_piece (h : StartsAtId P) (ht : 2 ≤ t.val) (p : Plane) :
    (join P w d).atTime t p = P.placement (fwdT t) p + (d,0) := by
  have hr : revT t = 0 := max_eq_right (by linarith)
  have hm : midT t = 1 := min_eq_right ((show 1 ≤ t.val-1 by linarith).trans (le_max_left _ _))
  apply Prod.ext <;>
    simp [Motion.atTime, join, hr, hm, h.angle, h.shift, rigidMap, half,
      RigidMotionPath.placement]
  ring

end SingleZ
end
end

-- Lower
section

open Set AmbidextrousSofa
noncomputable section
namespace SingleZ

variable {P : RigidMotionPath} {w d : ℝ} {S : Set Plane} {p : Plane}

theorem place_identity (h : StartsAtId P) (p : Plane) : P.placement 0 p = p := by
  simp [RigidMotionPath.placement,h.angle,h.shift]

/-- The far wall of the truncated corridor imposes one extra inequality. -/
theorem left_in (hp : p ∈ lowerHall) (hx : -d-1 ≤ p.1) : half p ∈ corridor d := by
  simp only [lowerHall, incomingArm, lowerOutgoingArm, mem_union, mem_ofPred_eq] at hp
  simp only [corridor, half, mem_ofPred_eq]
  rcases hp with ⟨hu,hl,ht⟩ | ⟨hl,hu,ht⟩ <;> refine ⟨?_,?_,fun _ => ?_,fun _ => ?_⟩ <;> linarith

theorem right_in (hp : p ∈ lowerHall) (hx : -d-1 ≤ p.1) : p+(d,0) ∈ corridor d := by
  simp only [lowerHall, incomingArm, lowerOutgoingArm, mem_union, mem_ofPred_eq] at hp
  simp only [corridor, Prod.fst_add, Prod.snd_add, mem_ofPred_eq]
  rcases hp with ⟨hu,hl,ht⟩ | ⟨hl,hu,ht⟩ <;> refine ⟨?_,?_,fun _ => ?_,fun _ => ?_⟩ <;> linarith

theorem join_passage (hs : SymmetricAt S w) (hi : StartsAtId P)
    (hp : Passage S lowerHall incomingArm lowerOutgoingArm P)
    (hd : 0 < d) (hw : 0 ≤ d+w)
    (hx : ∀ t ∈ motionInterval, ∀ p ∈ S, -d-1 ≤ (P.placement t p).1) :
    PassageZ S d (join P w d) beginTime endTime := by
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro t p h
    rcases le_total t.val 1 with h1 | h1
    · rw [first_piece hi h1]
      exact left_in (hp.inside _ (rev_in t) (mem_image_of_mem _ (hs p h)))
        (hx _ (rev_in t) _ (hs p h))
    rcases le_total t.val 2 with h2 | h2
    · rw [middle_piece hi h1 h2]
      have ha := hp.start (mem_image_of_mem _ h)
      have hb := hp.start (mem_image_of_mem _ (hs p h))
      rw [place_identity hi] at ha hb
      have hl : w-p.1 ≤ 1 := hb.1
      have hu := ha.1
      have hl' := mul_nonneg hw (mid_in t).1
      have hu' := mul_le_of_le_one_right hw (mid_in t).2
      simp only [corridor, Prod.fst_add, Prod.snd_add, mem_ofPred_eq]
      exact ⟨by linarith, by linarith, fun _ => by linarith [ha.2.1],
        fun _ => by linarith [ha.2.2]⟩
    · rw [last_piece hi h2]
      exact right_in (hp.inside _ (fwd_in t) (mem_image_of_mem _ h)) (hx _ (fwd_in t) p h)
  · intro p h
    rw [first_piece hi (show beginTime.val ≤ 1 by norm_num [beginTime]),
      show revT beginTime = 1 by norm_num [revT,beginTime]]
    obtain ⟨l,r,u⟩ := hp.finish (mem_image_of_mem _ (hs p h))
    simp only [entry, half, mem_ofPred_eq]
    exact ⟨neg_le_neg r,neg_nonpos.mpr l,sub_nonneg.mpr u⟩
  · intro p h
    rw [last_piece hi (show 2 ≤ endTime.val by norm_num [endTime]),
      show fwdT endTime = 1 by norm_num [fwdT,endTime]]
    obtain ⟨l,r,u⟩ := hp.finish (mem_image_of_mem _ h)
    simp only [exitArm, Prod.fst_add, Prod.snd_add, mem_ofPred_eq]
    exact ⟨by linarith,by linarith,by linarith⟩

def Passes (S : Set Plane) : Prop :=
  ∃ D : ℝ, ∀ d ≥ D, ∃ g : Motion Time, PassageZ S d g beginTime endTime

theorem cont_left_coord (P : RigidMotionPath) (S : Set Plane) :
    ContinuousOn (fun z : ℝ × Plane => (P.placement z.1 z.2).1) (motionInterval ×ˢ S) := by
  have ha := P.continuous_angle.comp
    (continuous_fst.continuousOn (s := motionInterval ×ˢ S)) (fun _ h => h.1)
  have hv := P.continuous_shift.comp
    (continuous_fst.continuousOn (s := motionInterval ×ˢ S)) (fun _ h => h.1)
  exact (((Real.continuous_cos.comp_continuousOn ha).mul continuous_snd.fst.continuousOn).sub
    ((Real.continuous_sin.comp_continuousOn ha).mul continuous_snd.snd.continuousOn)).add hv.fst

theorem left_bound (P : RigidMotionPath) (hk : IsCompact S) :
    ∃ L : ℝ, ∀ t ∈ motionInterval, ∀ p ∈ S, L ≤ (P.placement t p).1 := by
  have ht : IsCompact motionInterval := isCompact_Icc
  obtain ⟨L,hL⟩ := (ht.prod hk).bddBelow_image (cont_left_coord P S)
  exact ⟨L, fun t h p h' => hL ⟨(t,p), ⟨h,h'⟩,rfl⟩⟩

theorem join_all_large (hk : IsCompact S) (hs : SymmetricAt S w) (hi : StartsAtId P)
    (hp : Passage S lowerHall incomingArm lowerOutgoingArm P) : Passes S := by
  obtain ⟨L,hL⟩ := left_bound P hk
  refine ⟨max 1 (max (-w) (-L)), fun d hd => ⟨join P w d, ?_⟩⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hd
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  refine join_passage hs hi hp (by linarith) (by linarith) ?_
  intro t h p h'
  exact le_trans (by linarith : -d-1 ≤ L) (hL t h p h')

end SingleZ
end
end

-- Maximum
section

open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

/-- Exact optimization domain. Endpoints of the same *one* motion, parameterized
on [0,3]. D can depend on the body but not on the spacing d. -/
def areas : Set ℝ := {A | ∃ S : Set Plane, IsCompact S ∧ IsConnected S ∧
  Passes S ∧ volume.real S = A}

theorem large_enough {S : Set Plane} (hk : IsCompact S) (D : ℝ) :
    ∃ d ≥ D, short S d := by
  have h : Continuous (fun z : Plane × Plane => distSq z.1 z.2) := by
    unfold distSq
    fun_prop
  obtain ⟨u,hu⟩ := (hk.prod hk).bddAbove_image h.continuousOn
  let d := max D (max 1 u)
  have hd : max 1 u ≤ d := le_max_right _ _
  obtain ⟨h1,h2⟩ := max_le_iff.mp hd
  refine ⟨d, le_max_left _ _, fun p hp q hq => ?_⟩
  have h3 : distSq p q ≤ u := hu ⟨(p,q),⟨hp,hq⟩,rfl⟩
  nlinarith

theorem upper_all (sharp : SharpCaps) {A : ℝ} (ha : A ∈ areas) : A ≤ M := by
  obtain ⟨S,hk,hc,⟨D,hD⟩,rfl⟩ := ha
  obtain ⟨d,hd,hshort⟩ := large_enough hk D
  obtain ⟨g,hg⟩ := hD d hd
  let _ : PreconnectedSpace Time := Subtype.preconnectedSpace isPreconnected_Icc
  exact hg.upper_of_short sharp hshort hk hc

/-- Reference geometry needed for equality in value. -/
structure Witness (S : Set Plane) (w : ℝ) (P : RigidMotionPath) : Prop where
  compact : IsCompact S
  connected : IsConnected S
  symm : SymmetricAt S w
  starts : StartsAtId P
  passage : Passage S lowerHall incomingArm lowerOutgoingArm P
  area : volume.real S = M

theorem maximum_of_witness (sharp : SharpCaps) {S : Set Plane} {w : ℝ} {P : RigidMotionPath}
    (hw : Witness S w P) : IsGreatest areas (1 + 4 * Y ^ 2 + Real.arctan Y) :=
  ⟨⟨S,hw.compact,hw.connected,join_all_large hw.compact hw.symm hw.starts hw.passage,
    hw.area⟩,fun _ ha => upper_all sharp ha⟩

/-- Direct adapter for a hull with a symmetric niche. -/
theorem symmetry_of_niche {K S : Set Plane} {N : ℝ → ℝ} {k : ℝ}
    (body : ∀ p, p ∈ S ↔ p ∈ K ∧ N p.1 ≤ p.2 ∧ N p.1 ≤ 1-p.2)
    (mirror : ∀ p : Plane, (2*k-p.1,p.2) ∈ K ↔ p ∈ K)
    (niche : ∀ x, N (2*k-x) = N x)
    (refl : ∀ p, reflect p ∈ S ↔ p ∈ S) : SymmetricAt S (2*k) := by
  intro p hp
  apply (refl (2*k-p.1,p.2)).mpr
  obtain ⟨h1,h2,h3⟩ := (body p).mp hp
  refine (body _).mpr ⟨(mirror p).mpr h1,?_,?_⟩
  · simpa only [niche] using h2
  · simpa only [niche] using h3

end SingleZ
end
end

-- Rigidity
section

/-! Only AFTER both angular ranges have been forced to be full do we
turn the second constraint into the same-start convention. -/
open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

theorem swap_hall {p : Plane} (hp : p ∈ lowerHall) : p.swap ∈ lowerHall := by
  rcases hp with h | h
  · exact Or.inr ⟨h.2.1,h.2.2,h.1⟩
  · exact Or.inl ⟨h.2.2,h.1,h.2.1⟩

theorem swap_point (r : ℝ) (v p : Plane) :
    rigidMap (-r) v.swap (reflect p) =
      (rigidMap (-(Real.pi/2-r)) v (half p)).swap := by
  apply Prod.ext <;> simp [rigidMap, rotate, reflect, half, -neg_sub, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub]

variable {S : Set Plane}

theorem full_mirror (hk : IsCompact S) (hc : IsConnected S) (hs : S ⊆ unitStrip)
    (ha : AngularConstraints (half '' S) (upperHullCap (half '' S)) (Real.pi/2)) :
    AngularConstraints (reflect '' S) (reflectedHullCap S) (Real.pi/2) := by
  have hk' := hk.image continuous_reflect
  have hn := hc.nonempty.image reflect
  have hs' := image_reflect_subset_unitStrip hs
  suffices h : AngularConstraints (reflect '' S) (actualHull (reflect '' S)) (Real.pi/2) by
    have u := h.upperCap (isCompact_actualHull hk') (actualHull_nonempty hn)
      (fun _ hx => (actualHull_subset_unitStrip hs' hx).1)
    rw [actualHull_reflect] at u
    exact u
  refine ⟨ha.angle_pos,le_rfl,?_,?_⟩
  · intro r hr
    let s := Real.pi/2-r
    have hsr : s ∈ Ioo 0 (Real.pi/2) := ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
    let V := upperHullCap (half '' S)
    let v : Plane := (1 - support V (unitNormal s),1 - support V (companionNormal s))
    have hf : Fits (reflect '' S) r := by
      refine ⟨v.swap, ?_⟩
      rintro _ ⟨p,hp,rfl⟩
      rw [swap_point]
      apply swap_hall
      change rigidMap (-s) v (half p) ∈ lowerHall
      rw [show rigidMap (-s) v (half p) = canonicalPlacement V s (half p)
        from (canonicalPlacement_eq_rigidMap _ _ _).symm]
      exact (canonicalPlacement_mem_lowerHall_iff _ _ _).mpr
        (ha.inside s hsr (mem_image_of_mem _ hp))
    obtain ⟨x,y,h⟩ := fitsFrame hf
    exact subset_hullCanonicalHall_of_subset_frameHall hk' hn h
  · intro p hp
    have ht : support (reflect '' S) (0,1) ≤ 1 :=
      support_le_of_forall hn fun q hq => by simpa [coordDot] using (hs' hq).2
    simp only [support_actualHull hk' hn, unitNormal, Real.cos_pi_div_two, Real.sin_pi_div_two,
      coordDot, mul_zero, mul_one, zero_add]
    linarith [(hs' hp).1]

def SharpAngles : Prop := ∀ {U : Set Plane}, IsDownwardCap U → ∀ {α : ℝ},
  α ∈ Icc (Real.pi/4) (Real.pi/2) → capScore U α = M/2 → α = Real.pi/2

/-- The common-coordinate recovery result for two full angular constraints.
This is a reusable input, distinct from imposing two independent passages on S. -/
def FullRecovery (R : Set Plane) : Prop := ∀ {T : Set Plane},
  IsCompact T → IsConnected T → T ⊆ unitStrip →
  AngularConstraints T (upperHullCap T) (Real.pi/2) →
  AngularConstraints (reflect '' T) (reflectedHullCap T) (Real.pi/2) →
  volume.real T = M → ∃ b : ℝ, T = (fun p => p+(b,0)) '' R

theorem unbase {R : Set Plane} {θ b : ℝ} {v : Plane}
    (h : rigidMap θ v '' S = (fun p => p+(b,0)) '' R) :
    ∃ φ u, S = rigidMap φ u '' R := by
  refine ⟨-θ, rotate (-θ) ((b,0)-v), ?_⟩
  have inv : ∀ p, rotate (-θ) (rigidMap θ v p - v) = p := by
    intro p
    simp [rigidMap, rotate_rotate]
  calc S = (fun p => rotate (-θ) (p-v)) '' (rigidMap θ v '' S) := by
              simp only [image_image, inv, image_id']
       _ = rigidMap (-θ) (rotate (-θ) ((b,0)-v)) '' R := by
              rw [h,image_image]
              exact image_congr fun p _ => by
                simp only [rigidMap,rotate_add_vector,rotate_sub_vector]; abel

theorem rigidity (sharp : SharpCaps) (ang : SharpAngles)
    {R : Set Plane} (recovery : FullRecovery R)
    (hk : IsCompact S) (hc : IsConnected S) (hp : Passes S) (hv : volume.real S = M) :
    ∃ θ v, S = rigidMap θ v '' R := by
  obtain ⟨D,hD⟩ := hp
  obtain ⟨d,hd,hshort⟩ := large_enough hk D
  obtain ⟨g,hg⟩ := hD d hd
  let _ : PreconnectedSpace Time := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m,α,γ,tk,tc,ts,tv,ha,hb,hu,hw⟩ :=
    hg.reduce (hg.cover hshort) hk hc (by rw [hv]; exact small)
  have hbound := two_scores tk tc ts hu hw
  have u := isDownwardCap_upperHullCap tc.nonempty tk ts
  have v := isDownwardCap_upperHullCap (tc.nonempty.image half) (tk.image cont_half) (strip_half ts)
  have a : α ∈ Icc (Real.pi/4) (Real.pi/2) := ⟨ha.le,hu.angle_le⟩
  have b : γ ∈ Icc (Real.pi/4) (Real.pi/2) := ⟨hb.le,hw.angle_le⟩
  have ua := sharp u a
  have vb := sharp v b
  have hM := tv.trans hv
  have ea := ang u a (by linarith only [hM,hbound,ua,vb])
  have eb := ang v b (by linarith only [hM,hbound,ua,vb])
  rw [ea] at hu
  rw [eb] at hw
  obtain ⟨_,h⟩ := recovery tk tc ts hu (full_mirror tk tc ts hw) hM
  exact unbase h

end SingleZ
end
end

-- Adapter
section

/-! Exact interface to the cited statements, with no embedded proof obligations
outside this declaration's explicit hypotheses. -/
open Set MeasureTheory AmbidextrousSofa
noncomputable section
namespace SingleZ

theorem makeWitness {S K : Set Plane} {k : ℝ} {P : RigidMotionPath} {N : ℝ → ℝ}
    (body : ∀ p, p ∈ S ↔ p ∈ K ∧ N p.1 ≤ p.2 ∧ N p.1 ≤ 1-p.2)
    (mirror : ∀ p : Plane, (2*k-p.1,p.2) ∈ K ↔ p ∈ K)
    (niche : ∀ x, N (2*k-x) = N x)
    (refl : ∀ p, reflect p ∈ S ↔ p ∈ S)
    (hk : IsCompact S) (hc : IsConnected S)
    (ang : ∀ t, P.angle t = -(Real.pi/2*t))
    (start : ∀ p, P.placement 0 p = p)
    (pass : Passage S lowerHall incomingArm lowerOutgoingArm P)
    (area : volume.real S = M) : Witness S (2*k) P := by
  refine ⟨hk,hc,symmetry_of_niche body mirror niche refl,⟨?_,?_⟩,pass,area⟩
  · simp [ang]
  · simpa [RigidMotionPath.placement,rigidMap,ang] using start 0

theorem anglesFrom {V : Set Plane}
    (classification : ∀ {U : Set Plane}, IsDownwardCap U → ∀ {α : ℝ},
      α ∈ Icc (Real.pi/4) (Real.pi/2) → (capScore U α = M/2 ↔ α = Real.pi/2 ∧
        ∃ b : ℝ, U = (fun p => p+(b,0)) '' V)) : SharpAngles :=
  by
    intro U hu α ha he
    exact ((classification hu ha).mp he).1

theorem recoveryFrom {V R K : Set Plane}
    (classify : ∀ {T : Set Plane}, IsCompact T → IsConnected T → T ⊆ unitStrip →
      ∀ {α γ : ℝ}, Real.pi/4 < α → Real.pi/4 < γ →
      AngularConstraints T (upperHullCap T) α →
      AngularConstraints (reflect '' T) (reflectedHullCap T) γ →
      volume.real T = M →
      (α = Real.pi/2 ∧ ∃ a : ℝ, upperHullCap T = (fun p => p+(a,0)) '' V) ∧
      γ = Real.pi/2 ∧ ∃ b : ℝ, reflectedHullCap T = (fun p => p+(b,0)) '' V)
    (recover : ∀ {T : Set Plane}, IsCompact T → T ⊆ unitStrip →
      AngularConstraints T (upperHullCap T) (Real.pi/2) →
      AngularConstraints (reflect '' T) (reflectedHullCap T) (Real.pi/2) →
      (∃ a : ℝ, upperHullCap T = (fun p => p+(a,0)) '' V) →
      (∃ b : ℝ, reflectedHullCap T = (fun p => p+(b,0)) '' V) →
      volume.real T = M →
      ∃ b : ℝ, actualHull T = (fun p => p+(b,0)) '' K ∧ T = (fun p => p+(b,0)) '' R) :
    FullRecovery R := by
  intro T hk hc hs hu hv ht
  have h : Real.pi/4 < Real.pi/2 := by linarith [Real.pi_pos]
  obtain ⟨⟨_,u⟩,_,v⟩ := classify hk hc hs h h hu hv ht
  obtain ⟨b,_,hb⟩ := recover hk hs hu hv u v ht
  exact ⟨b,hb⟩

end SingleZ
end
end

open Set MeasureTheory AmbidextrousSofa AmbidextrousSofa.Reference
namespace SingleZ

theorem single_Z :
    IsGreatest areas (1 + 4 * Y ^ 2 + Real.arctan Y) ∧ Passes referenceSofa ∧
    volume.real referenceSofa = M ∧
    ∀ {S : Set Plane}, IsCompact S → IsConnected S → Passes S → volume.real S = M →
      ∃ θ v, S = rigidMap θ v '' referenceSofa := by
  have sharp : SharpCaps := @IsDownwardCap.capScore_le_half_M
  have hw : Witness referenceSofa (2*k) lowerReferencePath :=
    makeWitness (K := referenceHull) (N := referenceNiche) (fun _ => Iff.rfl)
      mirror_mem_referenceHull referenceNiche_mirror reflect_mem_referenceSofa
      isCompact_referenceSofa isConnected_referenceSofa (fun _ => rfl)
      lowerReferencePath_start referenceSofa_lowerPassage volumeReal_referenceSofa
  have ha : SharpAngles := anglesFrom (V := referenceCap) (@IsDownwardCap.capScore_eq_half_M_iff)
  have hr : FullRecovery referenceSofa := recoveryFrom (V := referenceCap) (K := referenceHull) (R := referenceSofa)
    (@actual_caps_eq_reference_of_volumeReal_eq) (@eq_referenceSofa_translate_of_actual_caps)
  refine ⟨maximum_of_witness sharp hw, join_all_large hw.compact hw.symm hw.starts hw.passage,
    hw.area, ?_⟩
  intro S hk hc hp hv
  exact rigidity sharp ha hr hk hc hp hv

end SingleZ


/- Append to the pinned SingleZ.lean. Fixed d, single passage. The alternative
   diameter hypothesis is required only at simultaneous visits. -/
open Set MeasureTheory AmbidextrousSofa AmbidextrousSofa.Reference
namespace SingleZ

theorem of_cover {S : Set Plane} {d : ℝ} {g : Motion Time}
    (h : PassageZ S d g beginTime endTime)
    (hk : IsCompact S) (hc : IsConnected S)
    (sep : leftTimes g S ∪ rightTimes g S = univ) :
    volume.real S ≤ M ∧ (volume.real S = M → ∃ θ v, S = rigidMap θ v '' referenceSofa) := by
  let _ : PreconnectedSpace Time := Subtype.preconnectedSpace isPreconnected_Icc
  have sharp : SharpCaps := @IsDownwardCap.capScore_le_half_M
  have ang : SharpAngles := anglesFrom (V := referenceCap) (@IsDownwardCap.capScore_eq_half_M_iff)
  have recovery : FullRecovery referenceSofa :=
    recoveryFrom (V := referenceCap) (K := referenceHull) (R := referenceSofa)
      (@actual_caps_eq_reference_of_volumeReal_eq) (@eq_referenceSofa_translate_of_actual_caps)
  refine ⟨h.upper sharp sep hk hc, ?_⟩
  intro hv
  obtain ⟨m,α,γ,tk,tc,ts,tv,ha,hb,hu,hw⟩ :=
    h.reduce sep hk hc (by rw [hv]; exact small)
  have hbound := two_scores tk tc ts hu hw
  have u := isDownwardCap_upperHullCap tc.nonempty tk ts
  have v := isDownwardCap_upperHullCap (tc.nonempty.image half) (tk.image cont_half) (strip_half ts)
  have a : α ∈ Icc (Real.pi/4) (Real.pi/2) := ⟨ha.le,hu.angle_le⟩
  have b : γ ∈ Icc (Real.pi/4) (Real.pi/2) := ⟨hb.le,hw.angle_le⟩
  have ua := sharp u a
  have vb := sharp v b
  have hM := tv.trans hv
  have ea := ang u a (by linarith only [hM,hbound,ua,vb])
  have eb := ang v b (by linarith only [hM,hbound,ua,vb])
  rw [ea] at hu
  rw [eb] at hw
  obtain ⟨_,heq⟩ := recovery tk tc ts hu (full_mirror tk tc ts hw) hM
  exact unbase heq

theorem fixed_gap {S : Set Plane} {d : ℝ} {g : Motion Time}
    (h : PassageZ S d g beginTime endTime)
    (hk : IsCompact S) (hc : IsConnected S)
    (hd : ∀ p ∈ S, ∀ q ∈ S, distSq p q ≤ d^2 + 1) :
    volume.real S ≤ M ∧ (volume.real S = M → ∃ θ v, S = rigidMap θ v '' referenceSofa) := by
  let _ : PreconnectedSpace Time := Subtype.preconnectedSpace isPreconnected_Icc
  have sep : leftTimes g S ∪ rightTimes g S = univ := by
    refine eq_univ_of_forall fun t => ?_
    by_contra hn
    simp only [mem_union, leftTimes, rightTimes, mem_ofPred_eq] at hn
    push Not at hn
    obtain ⟨⟨p,hp,hp'⟩, q,hq,hq'⟩ := hn
    have h1 := (h.inside t p hp).2.2.1 hp'
    have h2 := (h.inside t q hq).2.2.2 hq'
    have hdist : distSq (g.atTime t p) (g.atTime t q) ≤ d^2 + 1 := by
      rw [Motion.atTime, distSq_rigid]
      exact hd p hp q hq
    unfold distSq at hdist
    have hx : d^2 ≤ ((g.atTime t p).1 - (g.atTime t q).1)^2 :=
      pow_le_pow_left₀ h.pos.le (by linarith) 2
    have hy : 1 < ((g.atTime t p).2 - (g.atTime t q).2)^2 := by
      nlinarith [sq_nonneg ((g.atTime t p).2 - (g.atTime t q).2 + 1)]
    linarith
  exact of_cover h hk hc sep

end SingleZ


/- Corollary for an explicit gap, independent of the diameter of the competitor.
   This file is appended to SingleZ and FixedGap. -/
open Set MeasureTheory AmbidextrousSofa AmbidextrousSofa.Reference Real
noncomputable section
namespace SingleZ

def threshold : ℝ := √(11 + 8 * √2)

lemma threshold_sq : threshold ^ 2 = 11 + 8 * √2 :=
  Real.sq_sqrt (by positivity)

lemma threshold_large : 3 + √2 < threshold := by
  have ht : 0 ≤ threshold := Real.sqrt_nonneg _
  have hs : 0 < √(2:ℝ) := by positivity
  nlinarith [threshold_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma tilt_x {c s x y : ℝ} (unit : s^2 + c^2 = 1) (hc : √2 / 2 ≤ |c|)
    (w : |c*x + s*y| ≤ 1) : |x| ≤ √2 + |y| := by
  have hc2 : 1/2 ≤ |c|^2 := by
    have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ √(2:ℝ) / 2) hc 2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs : |s| ≤ |c| := by
    rw [sq_abs] at hc2
    nlinarith [sq_abs s, sq_abs c, abs_nonneg s, abs_nonneg c]
  have h₁ : 1 ≤ |c| * √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg 2)]
  apply le_of_mul_le_mul_left _ (show 0 < |c| by linarith [show 0 < √(2:ℝ) by positivity])
  rw [mul_add, ← abs_mul]
  calc
    |c*x| = |(c*x + s*y) - s*y| := by rw [add_sub_cancel_right]
    _ ≤ |c*x + s*y| + |s*y| := abs_sub _ _
    _ ≤ |c| * √2 + |c| * |y| := by
      rw [abs_mul s y]
      exact add_le_add (w.trans h₁) (mul_le_mul_of_nonneg_right hs (abs_nonneg _))

lemma span_hall {U : Set Plane} (hc : IsPreconnected U) (hu : U ⊆ lowerHall)
    (hw : ∀ p ∈ U, ∀ q ∈ U, |p.1-q.1| ≤ √2 + |p.2-q.2|) :
    ∀ p ∈ U, ∀ q ∈ U, |p.1-q.1| ≤ 2 + √2 := by
  have hi : ∀ p ∈ U, p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ (0 ≤ p.1 ∨ 0 ≤ p.2) := by
    intro p hp
    rcases hu hp with h|h
    · exact ⟨h.1,h.2.2,Or.inr h.2.1⟩
    · exact ⟨h.2.1,h.2.2,Or.inl h.1⟩
  intro p hp q hq
  have P := hi p hp
  have Q := hi q hq
  by_cases h : ∀ p ∈ U, 0 ≤ p.2
  · have hy : |p.2-q.2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [h p hp, h q hq])
    linarith [hw p hp q hq]
  by_cases g : ∀ p ∈ U, 0 ≤ p.1
  · exact abs_le.mpr (by constructor <;> linarith [g p hp, g q hq, Real.sqrt_nonneg 2])
  push Not at h g
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := g
  obtain ⟨r,hr,hrx,hry⟩ := isPreconnected_closed_iff.mp hc
    {p : Plane | 0 ≤ p.1} {p : Plane | 0 ≤ p.2}
    (isClosed_le continuous_const continuous_fst) (isClosed_le continuous_const continuous_snd)
    (fun z hz => (hi z hz).2.2)
    ⟨a,ha,(hi a ha).2.2.resolve_right (not_le.mpr ha')⟩
    ⟨b,hb,(hi b hb).2.2.resolve_left (not_le.mpr hb')⟩
  change 0 ≤ r.1 at hrx
  change 0 ≤ r.2 at hry
  have lo : ∀ u ∈ U, -1 - √2 ≤ u.1 := by
    intro u hu'
    rcases (hi u hu').2.2 with h|h
    · linarith [Real.sqrt_nonneg 2]
    have dy : |u.2-r.2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hi u hu', hi r hr])
    linarith [(abs_le.mp (hw u hu' r hr)).1]
  exact abs_le.mpr (by constructor <;> linarith [lo p hp, lo q hq])

lemma hall_bound {U : Set Plane} (hc : IsPreconnected U) (hu : U ⊆ lowerHall)
    (hw : ∀ p ∈ U, ∀ q ∈ U, |p.1-q.1| ≤ √2 + |p.2-q.2| ∧ |p.2-q.2| ≤ √2 + |p.1-q.1|) :
    ∀ p ∈ U, ∀ q ∈ U, distSq p q ≤ threshold^2 + 1 := by
  have hx := span_hall hc hu (fun p hp q hq => (hw p hp q hq).1)
  have hy : ∀ p ∈ U, ∀ q ∈ U, |p.2-q.2| ≤ 2 + √2 := by
    intro p hp q hq
    refine span_hall (hc.image Prod.swap continuous_swap.continuousOn) ?_ ?_
      _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    · rintro _ ⟨u,h,rfl⟩
      exact swap_hall (hu h)
    · rintro _ ⟨u,h,rfl⟩ _ ⟨v,h',rfl⟩
      exact (hw u h v h').2
  intro p hp q hq
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx p hp q hq) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hy p hp q hq) 2
  rw [sq_abs] at h1 h2
  unfold distSq
  nlinarith [threshold_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

variable {S : Set Plane} {d : ℝ} {g : Motion Time}

lemma PassageZ.frame_width (h : PassageZ S d g beginTime endTime) (t : Time) :
    ∀ p ∈ g.base S t, ∀ q ∈ g.base S t,
    |cos (-(g.ang t beginTime))*(p.1-q.1) - sin (-(g.ang t beginTime))*(p.2-q.2)| ≤ 1 := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  have b : |(g.atTime beginTime p).1 - (g.atTime beginTime q).1| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [(h.start p hp).1,(h.start p hp).2.1,
      (h.start q hq).1,(h.start q hq).2.1])
  rw [← g.recover t beginTime p, ← g.recover t beginTime q] at b
  simp only [rigidMap, rotate, Prod.fst_add] at b
  convert b using 2
  ring

lemma PassageZ.not_both (h : PassageZ S d g beginTime endTime)
    (D : threshold ≤ d) (hc : IsConnected S) (t : Time)
    (ht : √2 / 2 ≤ |cos (-(g.ang t beginTime))|) : t ∈ leftTimes g S ∪ rightTimes g S := by
  by_contra hn
  simp only [mem_union, leftTimes, rightTimes, mem_ofPred_eq] at hn
  push Not at hn
  obtain ⟨⟨p,hp,hp'⟩, q,hq,hq'⟩ := hn
  have h1 := (h.inside t p hp).2.2.1 hp'
  have h2 := (h.inside t q hq).2.2.2 hq'
  have d3 : 3 + √2 < d := lt_of_lt_of_le threshold_large D
  have get : ∀ x : ℝ, 0 < x → x < d → ∃ u ∈ g.base S t, u.1 = x ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 := by
    intro x hx hx'
    obtain ⟨r,hr,hr'⟩ := hc.isPreconnected.intermediate_value hq hp
      (continuous_rigidMap (g.angle t) (g.shift t)).fst.continuousOn
      (show x ∈ Icc (g.atTime t q).1 (g.atTime t p).1 from ⟨by linarith,by linarith⟩)
    change (g.atTime t r).1 = x at hr'
    refine ⟨_, ⟨r,hr,rfl⟩, hr', ?_, ?_⟩
    · by_contra! he
      linarith [(h.inside t r hr).2.2.1 he]
    · by_contra! he
      linarith [(h.inside t r hr).2.2.2 he]
  obtain ⟨u,hu,hux,huy,hu'⟩ := get 1 (by norm_num) (by linarith [Real.sqrt_nonneg 2])
  obtain ⟨v,hv,hvx,hvy,hv'⟩ := get (d-1) (by linarith [Real.sqrt_nonneg 2]) (by linarith)
  have w := h.frame_width t v hv u hu
  rw [sub_eq_add_neg, ← neg_mul] at w
  have bx := tilt_x (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _) ht w
  have by' : |v.2-u.2| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  linarith [le_abs_self (v.1-u.1)]

lemma PassageZ.span_at_tilt (h : PassageZ S d g beginTime endTime)
    (D : threshold ≤ d) (hc : IsConnected S) (t : Time)
    (ht : |cos (-(g.ang t beginTime))| = √2 / 2) :
    ∀ p ∈ S, ∀ q ∈ S, distSq p q ≤ d^2 + 1 := by
  let U := g.base S t
  let z := -(g.ang t beginTime)
  have hs : √2 / 2 ≤ |sin z| := by
    change |cos z| = √2 / 2 at ht
    have ht' := congrArg (fun x : ℝ => x^2) ht
    change |cos z|^2 = (√2 / 2)^2 at ht'
    rw [sq_abs] at ht'
    nlinarith [sin_sq_add_cos_sq z, sq_abs (sin z), abs_nonneg (sin z),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hu : IsPreconnected U :=
    hc.isPreconnected.image _ (continuous_rigidMap (g.angle t) (g.shift t)).continuousOn
  have hw : ∀ p ∈ U, ∀ q ∈ U,
      |p.1-q.1| ≤ √2 + |p.2-q.2| ∧ |p.2-q.2| ≤ √2 + |p.1-q.1| := by
    intro p hp q hq
    have w := h.frame_width t p hp q hq
    rw [sub_eq_add_neg, ← neg_mul] at w
    have unit : (-sin z)^2 + (cos z)^2 = 1 := by rw [neg_sq]; exact sin_sq_add_cos_sq _
    refine ⟨tilt_x unit ht.ge w, ?_⟩
    rw [add_comm] at w
    exact tilt_x (s := cos z) (c := -sin z) (by linarith) (by rw [abs_neg]; exact hs) w
  intro p hp q hq
  rw [← distSq_rigid (g.angle t) (g.shift t)]
  have hB := pow_le_pow_left₀ (show 0 ≤ threshold from Real.sqrt_nonneg _) D 2
  apply le_trans _ (add_le_add_left hB 1)
  change distSq (g.atTime t p) (g.atTime t q) ≤ threshold^2 + 1
  rcases h.not_both D hc t ht.ge with hl|hr
  · have hsub : half '' U ⊆ lowerHall := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact hall_left (h.inside t x hx) (hl x hx)
    have H := hall_bound (hu.image half cont_half.continuousOn) hsub
    have e : ∀ p ∈ half '' U, ∀ q ∈ half '' U,
        |p.1-q.1| ≤ √2 + |p.2-q.2| ∧ |p.2-q.2| ≤ √2 + |p.1-q.1| := by
      rintro _ ⟨u,h1,rfl⟩ _ ⟨v,h2,rfl⟩
      simpa only [half,neg_sub_neg,sub_sub_sub_cancel_left] using hw v h2 u h1
    have K := H e _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rw [half_rigid, distSq_rigid] at K
    exact K
  · let f : Plane → Plane := fun u => u - (d,0)
    have hsub : f '' U ⊆ lowerHall := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact hall_right (h.inside t x hx) (hr x hx)
    have H := hall_bound (hu.image f (continuous_id.sub continuous_const).continuousOn) hsub
    have e : ∀ p ∈ f '' U, ∀ q ∈ f '' U,
        |p.1-q.1| ≤ √2 + |p.2-q.2| ∧ |p.2-q.2| ≤ √2 + |p.1-q.1| := by
      rintro _ ⟨u,h1,rfl⟩ _ ⟨v,h2,rfl⟩
      simpa only [f,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using hw u h1 v h2
    have K := H e _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    simpa only [distSq, f, Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right] using K

theorem single_passage_rigidity (h : PassageZ S d g beginTime endTime)
    (D : threshold ≤ d) (hk : IsCompact S) (hc : IsConnected S) :
    volume.real S ≤ M ∧ (volume.real S = M → ∃ θ v, S = rigidMap θ v '' referenceSofa) := by
  let _ : PreconnectedSpace Time := Subtype.preconnectedSpace isPreconnected_Icc
  let F := fun t => |cos (-(g.ang t beginTime))|
  by_cases high : ∀ t, √2 / 2 ≤ F t
  · have sep : leftTimes g S ∪ rightTimes g S = univ :=
      eq_univ_of_forall fun t => h.not_both D hc t (high t)
    exact of_cover h hk hc sep
  push Not at high
  obtain ⟨t,ht⟩ := high
  have cf : Continuous F := by
    have := g.ca
    unfold F Motion.ang
    fun_prop
  have ha : F beginTime = 1 := by simp [F,Motion.ang]
  obtain ⟨u,_,hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ beginTime)
    cf.continuousOn (show √2/2 ∈ Icc (F t) (F beginTime) from
      ⟨ht.le, by rw [ha]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]⟩)
  exact fixed_gap h hk hc (h.span_at_tilt D hc u hu)

lemma reference_A_small : A < 1 := by
  have eq : (A * sinBeta)^2 + (A * cosBeta)^2 = A^2 := by
    unfold sinBeta cosBeta
    linear_combination A^2 * sin_sq_add_cos_sq beta
  have s : A * sinBeta = 1/4 := by linarith [four_mul_A_mul_sinBeta]
  rw [s] at eq
  have c := pow_le_pow_left₀ (mul_nonneg A_pos.le cosBeta_pos.le) A_mul_cosBeta_lt_seven_eighths.le 2
  nlinarith

theorem reference_fits (D : threshold ≤ d) :
    ∃ g : Motion Time, PassageZ referenceSofa d g beginTime endTime := by
  have hw : Witness referenceSofa (2*k) lowerReferencePath :=
    makeWitness (K := referenceHull) (N := referenceNiche) (fun _ => Iff.rfl)
      mirror_mem_referenceHull referenceNiche_mirror reflect_mem_referenceSofa
      isCompact_referenceSofa isConnected_referenceSofa (fun _ => rfl)
      lowerReferencePath_start referenceSofa_lowerPassage volumeReal_referenceSofa
  have d3 : 3 < d := by linarith [threshold_large, Real.sqrt_nonneg 2]
  refine ⟨_,join_passage hw.symm hw.starts hw.passage (by linarith)
    (by unfold k; linarith [reference_A_small]) ?_⟩
  intro t ht p hp
  rw [lowerReferencePath_eq_canonical ht]
  let a := Real.pi / 2 * t
  obtain ⟨q,hq,hmax⟩ := exists_coordDot_eq_support isCompact_referenceHull
    ⟨_,center_mem_referenceHull⟩ (unitNormal a)
  have P := referenceHull_subset_box (referenceSofa_subset_referenceHull hp)
  have Q := referenceHull_subset_box hq
  have dx : |q.1-p.1| ≤ 8/3 := by
    obtain ⟨⟨h1,h2⟩,_⟩ := P
    obtain ⟨⟨h3,h4⟩,_⟩ := Q
    exact abs_le.mpr (by constructor <;> linarith [reference_A_small])
  have dy : |q.2-p.2| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [P.2.1,P.2.2,Q.2.1,Q.2.2])
  have X := mul_le_mul dx (Real.abs_cos_le_one a) (abs_nonneg _) (by norm_num)
  have Y := mul_le_mul dy (Real.abs_sin_le_one a) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at X Y
  change -d - 1 ≤ coordDot p (unitNormal a) + 1 - support referenceHull (unitNormal a)
  rw [← hmax]
  unfold coordDot unitNormal
  dsimp
  linarith [(abs_le.mp X).2, (abs_le.mp Y).2]

theorem sharp_fixed_Z (D : threshold ≤ d) :
    IsGreatest {v : ℝ | ∃ U : Set Plane, IsCompact U ∧ IsConnected U ∧
      (∃ m : Motion Time, PassageZ U d m beginTime endTime) ∧ volume.real U = v} M ∧
    (∀ {U : Set Plane}, IsCompact U → IsConnected U →
      (∃ m : Motion Time, PassageZ U d m beginTime endTime) → volume.real U = M →
      ∃ θ v, U = rigidMap θ v '' referenceSofa) := by
  refine ⟨⟨⟨_,isCompact_referenceSofa,isConnected_referenceSofa,
    reference_fits D,volumeReal_referenceSofa⟩,?_⟩,?_⟩
  · rintro v ⟨U,hk,hc,⟨m,h⟩,rfl⟩
    exact (single_passage_rigidity h D hk hc).1
  · rintro U hk hc ⟨m,h⟩
    exact (single_passage_rigidity h D hk hc).2

end SingleZ
end

open AmbidextrousSofa AmbidextrousSofa.Reference

/-!
# The sharp area in one Z-shaped corridor

The single motion takes the entire compact connected set from the left arm to the right
arm. It may stop, reverse direction or touch a wall. Each crossing may have a different
initial placement. Time is the interval [0,3]. The middle strip is horizontal. The
quantity d measures horizontal clearance between the two inner corners.

The result states existence and uniqueness of the positive cubic root and existence
of one maximizing set for all sufficiently separated corridors. At every stated fixed
gap it bounds every competitor from a single passage and characterizes all equality
cases up to a direct rigid motion. The separation is sufficient, with no minimality claim.
-/

noncomputable section
open Set MeasureTheory
namespace SingleZResult

/-- A direct rigid placement of a point in Cartesian coordinates. -/
def place (θ : ℝ) (v p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) + v

/-- A passage through the closed unit-width Z. The allowed points lie in the rectangle
[-1,d+1] × [0,1] or the vertical arms [-1,0] × [0,∞) and [d,d+1] × (-∞,1].
The starting and ending copies lie wholly in their respective arms. -/
def crosses (S : Set (ℝ × ℝ)) (d : ℝ) : Prop :=
  0 < d ∧
  ∃ (a : Icc (0 : ℝ) 3 → ℝ) (v : Icc (0 : ℝ) 3 → ℝ × ℝ),
    Continuous a ∧ Continuous v ∧
    (∀ t, ∀ p ∈ S,
      let q := place (a t) (v t) p;
      -1 ≤ q.1 ∧ q.1 ≤ d+1 ∧ (q.2 < 0 → d ≤ q.1) ∧ (1 < q.2 → q.1 ≤ 0)) ∧
    (∀ t : Icc (0 : ℝ) 3, t.1 = 0 → ∀ p ∈ S,
      let q := place (a t) (v t) p;
      -1 ≤ q.1 ∧ q.1 ≤ 0 ∧ 0 ≤ q.2) ∧
    (∀ t : Icc (0 : ℝ) 3, t.1 = 3 → ∀ p ∈ S,
      let q := place (a t) (v t) p;
      d ≤ q.1 ∧ q.1 ≤ d+1 ∧ q.2 ≤ 1)

/-- A single maximizing body works at every gap d ≥ √(11+8√2). Its Lebesgue area is
the sharp upper bound for that fixed gap, with equality forcing congruence. -/
theorem maximum :
    ∃ y : ℝ, 0 < y ∧ 4*y^3 + 3*y = 1 ∧ (∀ z : ℝ, 4*z^3 + 3*z = 1 → z = y) ∧
    ∃ R : Set (ℝ × ℝ), IsCompact R ∧ IsConnected R ∧
      volume.real R = 1 + 4*y^2 + Real.arctan y ∧
      ∀ d : ℝ, Real.sqrt (11 + 8 * Real.sqrt 2) ≤ d →
        crosses R d ∧
        ∀ S : Set (ℝ × ℝ), IsCompact S → IsConnected S → crosses S d →
          volume.real S ≤ 1 + 4*y^2 + Real.arctan y ∧
          (volume.real S = 1 + 4*y^2 + Real.arctan y →
            ∃ θ v, S = place θ v '' R) := by
  refine ⟨Y, Y_pos, Y_equation, ?_, referenceSofa, isCompact_referenceSofa,
    isConnected_referenceSofa, volumeReal_referenceSofa, ?_⟩
  · intro z hz
    exact eq_Y_of_cubic_eq_zero (sub_eq_zero.mpr hz)
  · intro d hd
    have D : SingleZ.threshold ≤ d := hd
    constructor
    · obtain ⟨g,hg⟩ := SingleZ.reference_fits D
      refine ⟨hg.pos, g.angle, g.shift, g.ca, g.cs, hg.inside, ?_, ?_⟩
      · intro t ht
        have e : t = SingleZ.beginTime := Subtype.ext ht
        subst t
        exact hg.start
      · intro t ht
        have e : t = SingleZ.endTime := Subtype.ext ht
        subst t
        exact hg.finish
    · intro S hk hc hp
      obtain ⟨hpos, a, v, ha, hv, hinside, hstart, hfinish⟩ := hp
      let g : SingleZ.Motion SingleZ.Time := ⟨a, v, ha, hv⟩
      have hp' : SingleZ.PassageZ S d g SingleZ.beginTime SingleZ.endTime :=
        ⟨hpos, hinside, hstart SingleZ.beginTime rfl, hfinish SingleZ.endTime rfl⟩
      exact SingleZ.single_passage_rigidity hp' D hk hc

end SingleZResult
end
