import Mathlib

/-!
# Extending continuous selections for closed sets

For a space `X` let `F(X)` be the family of its nonempty closed subsets with the Vietoris topology. A
continuous selection for `F(X)` is a continuous map `f : F(X) → X` with `f S ∈ S` for every `S`.
V. Gutev (*Extension of hyperspace selections*, arXiv:2310.19085v2, Section 4) asks for which `Z ⊆ X`
every continuous selection for `F(Z)` can be extended to a continuous selection for `F(X)`.

Main results:

* `question_21`: yes, if `X` is completely metrizable and strongly zero-dimensional and `Z` is closed.
* `question_23`: in particular for all closed sets of irrational numbers.
* `question_22`: in the same spaces every monotone selection for `F(Z)` can be extended to a monotone
  selection for `F(X)`. Monotone selections are continuous by definition here.
* `question_20`: for a metrizable space `X` all continuous selections for the families `F(Z)` with `Z`
  compact can be extended if and only if `X` is totally separated and `F(X)` has a continuous selection.
* `exists_not_zeroDimensional`: there is a separable completely metrizable space which is totally
  separated, has a monotone selection for `F(X)` and is not zero-dimensional. The space is Kuratowski's
  set, a classical example; new is only the selection.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last lines
print the axioms used.
-/

open TopologicalSpace Set

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

/-! The other definitions are ours. -/

/-- Every continuous selection for the nonempty closed subsets of `Z` can be extended to a
continuous selection for all nonempty closed subsets of `X`. -/
def ClosedSelectionsExtend {X : Type*} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∀ g, IsSelection {S | S ∈ closedFamily X ∧ S ⊆ Z} g →
    ∃ f, IsSelection (closedFamily X) f ∧ ∀ S ∈ closedFamily X, S ⊆ Z → f S = g S

/-- A continuous selection `f` is monotone if `f S = f T` for all `S ⊆ T` with `f T ∈ S`. -/
def IsMonotoneSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  IsSelection D f ∧ ∀ S ∈ D, ∀ T ∈ D, S ⊆ T → f T ∈ S → f S = f T

/-- Two disjoint closed sets can be separated by a clopen set. For a normal space this means that the
covering dimension is at most zero. -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ C, IsClopen C ∧ A ⊆ C ∧ Disjoint C B

namespace ClosedSets

open Topology Filter

section
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

theorem continuous_inter_clopen {V : Set X} (hV : IsClopen V) :
    Continuous (fun S : Set X => S ∩ V) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  constructor
  · intro W hW
    have h : (fun S : Set X => S ∩ V) ⁻¹' W.powerset = (Vᶜ ∪ W).powerset := by
      ext S
      exact inter_subset S V W
    rw [h]
    exact (hV.compl.isOpen.union hW).powerset_vietoris
  · intro W hW
    have h : (fun S : Set X => S ∩ V) ⁻¹' W.powerset = (Vᶜ ∪ W).powerset := by
      ext S
      exact inter_subset S V W
    rw [h]
    exact (hV.compl.isClosed.union hW).powerset_vietoris

/-- In a normal space the closure of the image depends continuously on the set. -/
theorem continuous_closure_image [NormalSpace X] {r : X → X} (hr : Continuous r) :
    Continuous (fun S : Set X => closure (r '' S)) := by
  rw [continuous_iff_continuousAt]
  intro S
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩) hS
  · obtain ⟨V', hV', h1, h2⟩ := normal_exists_closure_subset isClosed_closure hV hS
    have h3 : (r ⁻¹' V').powerset ∈ 𝓝 S :=
      (hV'.preimage hr).powerset_vietoris.mem_nhds fun x hx =>
        h1 (subset_closure (mem_image_of_mem r hx))
    filter_upwards [h3] with T hT
    exact (closure_mono (image_subset_iff.2 hT)).trans h2
  · obtain ⟨y, hy, hyV⟩ := hS
    obtain ⟨_, hxV, x, hx, rfl⟩ := mem_closure_iff.1 hy V hV hyV
    have h3 : {T : Set X | (T ∩ r ⁻¹' V).Nonempty} ∈ 𝓝 S :=
      (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV.preimage hr)).mem_nhds
        ⟨x, hx, hxV⟩
    filter_upwards [h3] with T hT
    obtain ⟨t, ht, htV⟩ := hT
    exact ⟨r t, subset_closure (mem_image_of_mem r ht), htV⟩

end

/-! ### Sequences of locally constant maps -/

section Classes

variable {X α : Type*} {p : ℕ → X → α}

/-- The points `y` with the same first `n` values `p 0 y, …, p (n - 1) y` as `x`. -/
def cls (p : ℕ → X → α) (n : ℕ) (x : X) : Set X := {y | ∀ k < n, p k y = p k x}

theorem mem_cls_self (n : ℕ) (x : X) : x ∈ cls p n x := fun _ _ => rfl

theorem cls_eq {n : ℕ} {x y : X} (h : y ∈ cls p n x) : cls p n y = cls p n x := by
  ext z
  exact ⟨fun hz k hk => (hz k hk).trans (h k hk), fun hz k hk => (hz k hk).trans (h k hk).symm⟩

theorem mem_cls_comm {n : ℕ} {x y : X} (h : y ∈ cls p n x) : x ∈ cls p n y :=
  fun k hk => (h k hk).symm

theorem cls_anti {m n : ℕ} (h : m ≤ n) (x : X) : cls p n x ⊆ cls p m x :=
  fun _ hy k hk => hy k (hk.trans_le h)

variable [TopologicalSpace X]

theorem isClopen_cls (hp : ∀ n, IsLocallyConstant (p n)) (n : ℕ) (x : X) :
    IsClopen (cls p n x) := by
  have h : cls p n x = ⋂ k ∈ Finset.range n, {y | p k y = p k x} := by
    ext y
    simp [cls]
  rw [h]
  exact isClopen_biInter_finset fun k _ => (hp k).isClopen_fiber _

/-- The classes of the sequence `p` give neighbourhood bases in `Z` for the points of `Z`, and every
point outside `Z` has a class which does not meet `Z`. -/
structure Separates (p : ℕ → X → α) (Z : Set X) : Prop where
  basis : ∀ z ∈ Z, ∀ U ∈ 𝓝 z, ∃ n, ∀ y ∈ Z, y ∈ cls p n z → y ∈ U
  avoid : ∀ x ∉ Z, ∃ n, ∀ y ∈ Z, y ∉ cls p n x

open Classical in
/-- **The retraction.** For `x ∉ Z` let `l x` be the last number `n` for which the class of `x`
meets `Z`, and let `r x` be a chosen point of `Z` in this class. -/
theorem exists_retraction (hp : ∀ n, IsLocallyConstant (p n)) {Z : Set X} (hZ : Separates p Z)
    (hne : Z.Nonempty) :
    ∃ (r : X → X) (l : X → ℕ), (∀ x, r x ∈ Z) ∧ (∀ z ∈ Z, r z = z) ∧ Continuous r ∧
      (∀ x ∉ Z, r x ∈ cls p (l x) x) ∧ (∀ x ∉ Z, ∀ y ∈ Z, y ∉ cls p (l x + 1) x) ∧
      ∀ x ∉ Z, ∀ y ∈ cls p (l x + 1) x, l y = l x ∧ r y = r x := by
  have hex : ∀ x ∉ Z, ∃ n, ∀ y ∈ Z, y ∉ cls p (n + 1) x := by
    intro x hx
    obtain ⟨n, hn⟩ := hZ.avoid x hx
    exact ⟨n, fun y hy h => hn y hy (cls_anti n.le_succ x h)⟩
  let l : X → ℕ := fun x => if hx : x ∈ Z then 0 else Nat.find (hex x hx)
  have hl : ∀ x (hx : x ∉ Z), l x = Nat.find (hex x hx) := fun x hx => dite_eq_right hx
  have hl1 : ∀ x ∉ Z, ∀ y ∈ Z, y ∉ cls p (l x + 1) x := by
    intro x hx
    rw [hl x hx]
    exact Nat.find_spec (hex x hx)
  have hl2 : ∀ x ∉ Z, (Z ∩ cls p (l x) x).Nonempty := by
    intro x hx
    rcases Nat.eq_zero_or_pos (l x) with h | h
    · obtain ⟨z, hz⟩ := hne
      exact ⟨z, hz, fun k hk => absurd (h ▸ hk) (Nat.not_lt_zero k)⟩
    · have h1 : l x - 1 < Nat.find (hex x hx) := by
        rw [← hl x hx]
        omega
      have h2 := Nat.find_min (hex x hx) h1
      push Not at h2
      obtain ⟨y, hy, hyx⟩ := h2
      rw [Nat.sub_add_cancel h] at hyx
      exact ⟨y, hy, hyx⟩
  have hc : ∀ B : Set X, ∃ c, B.Nonempty → c ∈ B := by
    intro B
    by_cases hB : B.Nonempty
    · exact ⟨hB.some, fun _ => hB.some_mem⟩
    · exact ⟨hne.some, fun h => absurd h hB⟩
  choose c hc using hc
  let r : X → X := fun x => if x ∈ Z then x else c (Z ∩ cls p (l x) x)
  have hr1 : ∀ z ∈ Z, r z = z := fun z hz => ite_eq_left hz
  have hr2 : ∀ x ∉ Z, r x = c (Z ∩ cls p (l x) x) := fun x hx => ite_eq_right hx
  have hr3 : ∀ x ∉ Z, r x ∈ Z ∩ cls p (l x) x := fun x hx => hr2 x hx ▸ hc _ (hl2 x hx)
  have hrZ : ∀ x, r x ∈ Z := by
    intro x
    by_cases hx : x ∈ Z
    · rwa [hr1 x hx]
    · exact (hr3 x hx).1
  have hconst : ∀ x ∉ Z, ∀ y ∈ cls p (l x + 1) x, l y = l x ∧ r y = r x := by
    intro x hx y hy
    have hyZ : y ∉ Z := fun h => hl1 x hx y h hy
    have h1 : ∀ n ≤ l x + 1, cls p n y = cls p n x := fun n hn => cls_eq (cls_anti hn x hy)
    have h2 : l y = l x := by
      rw [hl y hyZ, Nat.find_eq_iff]
      constructor
      · rw [h1 _ le_rfl]
        exact hl1 x hx
      · intro n hn hcon
        obtain ⟨z, hz, hzx⟩ := hl2 x hx
        refine hcon z hz ?_
        rw [h1 (n + 1) (by omega)]
        exact cls_anti hn x hzx
    exact ⟨h2, by rw [hr2 y hyZ, hr2 x hx, h2, h1 _ (Nat.le_succ _)]⟩
  refine ⟨r, l, hrZ, hr1, ?_, fun x hx => (hr3 x hx).2, hl1, hconst⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Z
  · rw [ContinuousAt, hr1 x hx, tendsto_def]
    intro U hU
    obtain ⟨n, hn⟩ := hZ.basis x hx U hU
    filter_upwards [(isClopen_cls hp n x).isOpen.mem_nhds (mem_cls_self n x)] with y hy
    refine hn _ (hrZ y) ?_
    by_cases hyZ : y ∈ Z
    · rwa [hr1 y hyZ]
    · have h1 : n ≤ l y := by
        by_contra hcon
        exact hl1 y hyZ x hx (cls_anti (by omega) y (mem_cls_comm hy))
      rw [← cls_eq hy]
      exact cls_anti h1 y (hr3 y hyZ).2
  · have h1 : ∀ᶠ y in 𝓝 x, r y = r x := by
      filter_upwards [(isClopen_cls hp (l x + 1) x).isOpen.mem_nhds (mem_cls_self _ x)] with y hy
      exact (hconst x hx y hy).2
    exact ContinuousAt.congr continuousAt_const (h1.mono fun _ h => h.symm)

end Classes

/-! ### The extension theorem -/

section Extend
attribute [local instance] TopologicalSpace.vietoris
variable {X α : Type*} [TopologicalSpace X] {p : ℕ → X → α}

open Classical in
/-- **The extension theorem.** Suppose that the nonempty closed subsets of the normal space `X` have a
continuous selection and that a sequence of locally constant maps separates `Z`. Then every
continuous selection for the nonempty closed subsets of `Z` can be extended. -/
theorem extend [T4Space X] (hX : HasSelection (closedFamily X)) (hp : ∀ n, IsLocallyConstant (p n))
    {Z : Set X} (hZ : Separates p Z) (hne : Z.Nonempty) : ClosedSelectionsExtend Z := by
  obtain ⟨h, hh⟩ := hX
  rintro g ⟨hgc, hgm⟩
  obtain ⟨r, -, hrZ, hr1, hr, -⟩ := exists_retraction hp hZ hne
  -- the sets `W n`
  let W : ℕ → Set X := fun n => {x | ∃ z ∈ Z, z ∈ cls p n x}
  have hW : ∀ n, IsClopen (W n) := by
    intro n
    have h1 : ∀ x, ∀ y ∈ cls p n x, (y ∈ W n ↔ x ∈ W n) := by
      intro x y hy
      change (∃ z ∈ Z, z ∈ cls p n y) ↔ ∃ z ∈ Z, z ∈ cls p n x
      rw [cls_eq hy]
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [(isClopen_cls hp n x).isOpen.mem_nhds (mem_cls_self n x)] with y hy
      exact fun hyW => hx ((h1 x y hy).1 hyW)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [(isClopen_cls hp n x).isOpen.mem_nhds (mem_cls_self n x)] with y hy
      exact (h1 x y hy).2 hx
  have hZW : ∀ n, Z ⊆ W n := fun n z hz => ⟨z, hz, mem_cls_self n z⟩
  have hWZ : ⋂ n, W n = Z := by
    refine subset_antisymm (fun x hx => ?_) (subset_iInter hZW)
    by_contra hcon
    obtain ⟨n, hn⟩ := hZ.avoid x hcon
    obtain ⟨z, hz, hzx⟩ := mem_iInter.1 hx n
    exact hn z hz hzx
  have hex : ∀ S : Set X, ¬ S ⊆ Z → ∃ n, ¬ S ⊆ W n := by
    intro S hS
    by_contra hcon
    push Not at hcon
    exact hS (hWZ ▸ subset_iInter hcon)
  have hZcl : IsClosed Z := by
    rw [← hWZ]
    exact isClosed_iInter fun n => (hW n).isClosed
  -- the closed set `C S` and the point `z S`
  let C : Set X → Set X := fun S => closure (r '' S)
  have hCc : Continuous C := continuous_closure_image hr
  have hCZ : ∀ S, C S ⊆ Z := fun S => closure_minimal (image_subset_iff.2 fun x _ => hrZ x) hZcl
  have hCF : ∀ S ∈ closedFamily X, C S ∈ closedFamily X := fun S hS =>
    ⟨(hS.1.image r).closure, isClosed_closure⟩
  have hCS : ∀ S ∈ closedFamily X, S ⊆ Z → C S = S := by
    intro S hS hSZ
    have h1 : r '' S = S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hr1 y (hSZ hy)]
      · exact fun hx => ⟨x, hx, hr1 x (hSZ hx)⟩
    change closure (r '' S) = S
    rw [h1, hS.2.closure_eq]
  let z : Set X → X := fun S => g (C S)
  have hzm : ∀ S ∈ closedFamily X, z S ∈ C S := fun S hS => hgm _ ⟨hCF S hS, hCZ S⟩
  have hzc : ContinuousOn z (closedFamily X) :=
    hgc.comp hCc.continuousOn fun S hS => ⟨hCF S hS, hCZ S⟩
  -- the number `k S` and the clopen set `P n c`
  let k : Set X → ℕ := fun S => if hS : S ⊆ Z then 0 else Nat.find (hex S hS)
  let P : ℕ → X → Set X := fun n c => r ⁻¹' cls p n c
  have hPcl : ∀ n c, IsClopen (P n c) := fun n c => (isClopen_cls hp n c).preimage hr
  have hSP : ∀ S ∈ closedFamily X, ∀ n, (S ∩ P n (z S)).Nonempty := by
    intro S hS n
    obtain ⟨_, h2, x, hx, rfl⟩ := mem_closure_iff.1 (hzm S hS) _
      (isClopen_cls hp n (z S)).isOpen (mem_cls_self n _)
    exact ⟨x, hx, h2⟩
  let f : Set X → X := fun S => if S ⊆ Z then g S else h (S ∩ P (k S) (z S))
  have hf1 : ∀ S, S ⊆ Z → f S = g S := fun S hS => ite_eq_left hS
  have hf2 : ∀ S, ¬ S ⊆ Z → f S = h (S ∩ P (k S) (z S)) := fun S hS => ite_eq_right hS
  have hfam : ∀ S ∈ closedFamily X, ∀ n c, (S ∩ P n c).Nonempty → S ∩ P n c ∈ closedFamily X :=
    fun S hS n c hne => ⟨hne, hS.2.inter (hPcl n c).isClosed⟩
  have hnear : ∀ S₀ ∈ closedFamily X, ∀ n, ∀ᶠ S in 𝓝[closedFamily X] S₀, z S ∈ cls p n (z S₀) :=
    fun S₀ hS₀ n => (hzc S₀ hS₀).eventually
      ((isClopen_cls hp n (z S₀)).isOpen.mem_nhds (mem_cls_self n _))
  have hsub : ∀ S₀ : Set X, ∀ n, (∀ j < n, S₀ ⊆ W j) →
      ∀ᶠ S in 𝓝[closedFamily X] S₀, ∀ j < n, S ⊆ W j := by
    intro S₀ n hn
    have h1 : ∀ᶠ S in 𝓝[closedFamily X] S₀, S ⊆ ⋂ j ∈ Finset.range n, W j := by
      refine mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds (IsOpen.powerset_vietoris
        (isOpen_biInter_finset fun j _ => (hW j).isOpen)) ?_)
      exact subset_iInter₂ fun j hj => hn j (Finset.mem_range.1 hj)
    filter_upwards [h1] with S hS j hj
    exact hS.trans (biInter_subset_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 hj)))
  refine ⟨f, ⟨?_, ?_⟩, fun S _ hS => hf1 S hS⟩
  · intro S₀ hS₀
    by_cases hSZ : S₀ ⊆ Z
    · -- continuity at a subset of `Z`
      have hz0 : z S₀ = g S₀ := by
        change g (C S₀) = g S₀
        rw [hCS S₀ hS₀ hSZ]
      have hz0Z : z S₀ ∈ Z := hCZ S₀ (hzm S₀ hS₀)
      rw [ContinuousWithinAt, hf1 S₀ hSZ, ← hz0, tendsto_nhds]
      intro U hU hzU
      obtain ⟨N, hN, hzN, hNU⟩ : ∃ N, IsOpen N ∧ z S₀ ∈ N ∧ closure N ⊆ U := by
        obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hzU)
        exact ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht,
          (closure_minimal interior_subset htc).trans htU⟩
      obtain ⟨m, hm⟩ := hZ.basis (z S₀) hz0Z N (hN.mem_nhds hzN)
      have hO : IsOpen (U ∪ r ⁻¹' (closure N)ᶜ) :=
        hU.union (isClosed_closure.isOpen_compl.preimage hr)
      have h1 : ∀ᶠ S in 𝓝[closedFamily X] S₀, S ⊆ U ∪ r ⁻¹' (closure N)ᶜ := by
        refine mem_nhdsWithin_of_mem_nhds (hO.powerset_vietoris.mem_nhds fun x hx => ?_)
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · refine Or.inr fun hxN => hxU (hNU ?_)
          rwa [hr1 x (hSZ hx)] at hxN
      filter_upwards [h1, hnear S₀ hS₀ m, hsub S₀ m fun j _ => hSZ.trans (hZW j),
        self_mem_nhdsWithin] with S hS1 hS2 hS3 hS
      change f S ∈ U
      by_cases hS' : S ⊆ Z
      · have h4 : z S = g S := by
          change g (C S) = g S
          rw [hCS S hS hS']
        rw [hf1 S hS', ← h4]
        exact hNU (subset_closure (hm _ (hCZ S (hzm S hS)) hS2))
      · rw [hf2 S hS']
        have h5 := hh.2 _ (hfam S hS _ _ (hSP S hS (k S)))
        have h6 : m ≤ k S := by
          have h7 : k S = Nat.find (hex S hS') := dite_eq_right hS'
          rw [h7, Nat.le_find_iff]
          exact fun j hj hcon => hcon (hS3 j hj)
        have h9 : r (h (S ∩ P (k S) (z S))) ∈ cls p m (z S₀) :=
          cls_eq hS2 ▸ cls_anti h6 _ h5.2
        rcases hS1 h5.1 with h10 | h10
        · exact h10
        · exact absurd (subset_closure (hm _ (hrZ _) h9)) h10
    · -- continuity at the other sets
      have hk0 : k S₀ = Nat.find (hex S₀ hSZ) := dite_eq_right hSZ
      have h1 := hsub S₀ (k S₀) fun j hj =>
        not_not.1 (Nat.find_min (hex S₀ hSZ) (hk0 ▸ hj))
      have h2 : ∀ᶠ S in 𝓝[closedFamily X] S₀, ¬ S ⊆ W (k S₀) := by
        refine mem_nhdsWithin_of_mem_nhds
          ((hW (k S₀)).isClosed.powerset_vietoris.isOpen_compl.mem_nhds ?_)
        have := Nat.find_spec (hex S₀ hSZ)
        rwa [← hk0] at this
      have h4 : ∀ᶠ S in 𝓝[closedFamily X] S₀, f S = h (S ∩ P (k S₀) (z S₀)) := by
        filter_upwards [h1, h2, hnear S₀ hS₀ (k S₀)] with S hS1 hS2 hS3
        have hS' : ¬ S ⊆ Z := fun hcon => hS2 (hcon.trans (hZW _))
        have h5 : k S = k S₀ := by
          have h7 : k S = Nat.find (hex S hS') := dite_eq_right hS'
          rw [h7, Nat.find_eq_iff]
          exact ⟨hS2, fun n hn => not_not.2 (hS1 n hn)⟩
        have h8 : P (k S₀) (z S) = P (k S₀) (z S₀) := by
          change r ⁻¹' cls p (k S₀) (z S) = r ⁻¹' cls p (k S₀) (z S₀)
          rw [cls_eq hS3]
        rw [hf2 S hS', h5, h8]
      have h5 : ContinuousWithinAt (fun S => h (S ∩ P (k S₀) (z S₀))) (closedFamily X) S₀ := by
        have hne := hSP S₀ hS₀ (k S₀)
        have hN : {S : Set X | (S ∩ P (k S₀) (z S₀)).Nonempty} ∈ 𝓝 S₀ :=
          (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hPcl _ _).isOpen).mem_nhds hne
        have h6 : ContinuousWithinAt (fun S => h (S ∩ P (k S₀) (z S₀)))
            (closedFamily X ∩ {S : Set X | (S ∩ P (k S₀) (z S₀)).Nonempty}) S₀ :=
          ContinuousWithinAt.comp (t := closedFamily X) (hh.1 _ (hfam S₀ hS₀ _ _ hne))
            (continuous_inter_clopen (hPcl _ _)).continuousWithinAt
            fun S hS => hfam S hS.1 _ _ hS.2
        exact (continuousWithinAt_inter hN).1 h6
      exact h5.congr_of_eventuallyEq h4 (h4.self_of_nhdsWithin hS₀)
  · intro S hS
    by_cases hS' : S ⊆ Z
    · rw [hf1 S hS']
      exact hgm S ⟨hS, hS'⟩
    · rw [hf2 S hS']
      exact (hh.2 _ (hfam S hS _ _ (hSP S hS (k S)))).1

end Extend

/-! ### Monotone orders -/

/-- A linear order whose rays are open and for which every nonempty closed set has a least element.
Its least elements form a monotone selection for the nonempty closed sets. -/
structure IsMonotoneOrder (X : Type*) [TopologicalSpace X] [LinearOrder X] : Prop where
  isOpen_Iio : ∀ a : X, IsOpen (Iio a)
  isOpen_Ioi : ∀ a : X, IsOpen (Ioi a)
  exists_isLeast : ∀ S : Set X, IsClosed S → S.Nonempty → ∃ m, IsLeast S m

namespace IsMonotoneOrder

variable {X : Type*} [TopologicalSpace X] [LinearOrder X]

section
attribute [local instance] TopologicalSpace.vietoris

/-- The least elements form a monotone selection. -/
theorem isMonotoneSelection (hX : IsMonotoneOrder X) {f : Set X → X}
    (hf : ∀ S ∈ closedFamily X, IsLeast S (f S)) : IsMonotoneSelection (closedFamily X) f := by
  refine ⟨⟨?_, fun S hS => (hf S hS).1⟩, fun S hS T hT hST h => le_antisymm ((hf S hS).2 h)
    ((hf T hT).2 (hST (hf S hS).1))⟩
  intro S hS
  obtain ⟨hm, hmin⟩ := hf S hS
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU hmU
  -- open sets `A` and `B` such that every point of `A` is smaller than every point of `B`
  obtain ⟨A, B, hA, hB, hmA, hSB, hAB⟩ : ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ f S ∈ A ∧
      S \ U ⊆ B ∧ ∀ a ∈ A, ∀ b ∈ B, a < b := by
    by_cases hne : (S \ U).Nonempty
    · obtain ⟨m', hm', hmin'⟩ := hX.exists_isLeast (S \ U) (hS.2.sdiff hU) hne
      have hmm : f S < m' := lt_of_le_of_ne (hmin hm'.1) fun h => hm'.2 (h ▸ hmU)
      by_cases hc : ∃ c, f S < c ∧ c < m'
      · obtain ⟨c, hc1, hc2⟩ := hc
        exact ⟨Iio c, Ioi c, hX.isOpen_Iio c, hX.isOpen_Ioi c, hc1,
          fun x hx => hc2.trans_le (hmin' hx), fun a ha b hb => lt_trans ha hb⟩
      · refine ⟨Iio m', Ioi (f S), hX.isOpen_Iio m', hX.isOpen_Ioi _, hmm,
          fun x hx => hmm.trans_le (hmin' hx), fun a ha b hb => ?_⟩
        exact lt_of_le_of_lt (not_lt.1 fun h => hc ⟨a, h, ha⟩) hb
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, mem_univ _,
        fun x hx => absurd ⟨x, hx⟩ hne, fun _ _ b hb => absurd hb (notMem_empty b)⟩
  have h1 : ∀ᶠ T in 𝓝[closedFamily X] S, T ⊆ U ∪ B :=
    mem_nhdsWithin_of_mem_nhds ((hU.union hB).powerset_vietoris.mem_nhds fun x hx => by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr (hSB ⟨hx, hxU⟩))
  have h2 : ∀ᶠ T in 𝓝[closedFamily X] S, (T ∩ (U ∩ A)).Nonempty :=
    mem_nhdsWithin_of_mem_nhds ((TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
      (hU.inter hA)).mem_nhds ⟨f S, hm, hmU, hmA⟩)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with T hT1 hT2 hT
  obtain ⟨a, haT, haU, haA⟩ := hT2
  obtain ⟨hmT, hminT⟩ := hf T hT
  change f T ∈ U
  rcases hT1 hmT with h | h
  · exact h
  · exact absurd (hAB a haA _ h) (not_lt.2 (hminT haT))

end

theorem exists_least [Nonempty X] (hX : IsMonotoneOrder X) :
    ∃ f : Set X → X, ∀ S ∈ closedFamily X, IsLeast S (f S) := by
  have h : ∀ S : Set X, ∃ m, S ∈ closedFamily X → IsLeast S m := by
    intro S
    by_cases hS : S ∈ closedFamily X
    · obtain ⟨m, hm⟩ := hX.exists_isLeast S hS.2 hS.1
      exact ⟨m, fun _ => hm⟩
    · exact ⟨Classical.arbitrary X, fun h => absurd h hS⟩
  choose f hf using h
  exact ⟨f, hf⟩

theorem hasSelection [Nonempty X] (hX : IsMonotoneOrder X) : HasSelection (closedFamily X) := by
  obtain ⟨f, hf⟩ := hX.exists_least
  exact ⟨f, (hX.isMonotoneSelection hf).1⟩

end IsMonotoneOrder

/-! ### The lexicographic order -/

section LexOrder

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] {p : ℕ → X → α}

/-- A sequence of points whose tails lie in one class of every level converges. -/
def CompleteSeq (p : ℕ → X → α) : Prop :=
  ∀ x : ℕ → X, (∀ n, ∀ m ≥ n, x m ∈ cls p n (x n)) → ∃ a, Tendsto x atTop (𝓝 a)

theorem isOpen_lex (hp : ∀ n, IsLocallyConstant (p n)) (a : X) :
    IsOpen {x | ∃ n, (∀ k < n, p k x = p k a) ∧ p n x < p n a} ∧
      IsOpen {x | ∃ n, (∀ k < n, p k a = p k x) ∧ p n a < p n x} := by
  constructor <;>
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨n, h1, h2⟩
    filter_upwards [(isClopen_cls hp (n + 1) x).isOpen.mem_nhds (mem_cls_self _ x)] with y hy
    refine ⟨n, fun k hk => ?_, ?_⟩
    · simpa only [hy k (by omega)] using h1 k hk
    · simpa only [hy n (by omega)] using h2

/-- The lexicographic infimum of a nonempty set: a sequence `c` of values such that points of `S` share
arbitrarily many values with `c`, and no point of `S` comes before `c`. -/
theorem exists_lexInf {X α : Type*} [LinearOrder α] [WellFoundedLT α] (p : ℕ → X → α) {S : Set X}
    (hne : S.Nonempty) : ∃ c : ℕ → α, (∀ n, ∃ x ∈ S, ∀ k < n, p k x = c k) ∧
      ∀ y ∈ S, (∀ k, p k y = c k) ∨ ∃ n, (∀ k < n, p k y = c k) ∧ c n < p n y := by
  classical
  -- minimise the values one after the other
  have hstep : ∀ (n : ℕ) (T : Set X), T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, p n x ≤ p n y := by
    intro n T hT
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (wellFounded_lt (α := α)).has_min (p n '' T) (hT.image _)
    exact ⟨x, hx, fun y hy => not_lt.1 (h _ (mem_image_of_mem _ hy))⟩
  have : Nonempty X := ⟨hne.some⟩
  choose! m hmT hm using hstep
  let T : ℕ → Set X := fun n => Nat.rec S (fun n T => T ∩ {x | p n x = p n (m n T)}) n
  have hT1 : ∀ n, T (n + 1) = T n ∩ {x | p n x = p n (m n (T n))} := fun n => rfl
  have hTne : ∀ n, (T n).Nonempty := by
    intro n
    induction n with
    | zero => exact hne
    | succ n ih => exact ⟨m n (T n), hmT n _ ih, rfl⟩
  have hTanti : Antitone T := antitone_nat_of_succ_le fun n => by
    rw [hT1]
    exact inter_subset_left
  have hval : ∀ n, ∀ y ∈ T n, ∀ k < n, p k y = p k (m k (T k)) := by
    intro n y hy k hk
    have h1 : y ∈ T (k + 1) := hTanti hk hy
    rw [hT1] at h1
    exact h1.2
  refine ⟨fun k => p k (m k (T k)), fun n => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := hTne n
    exact ⟨x, hTanti (Nat.zero_le n) hx, hval n x hx⟩
  · by_cases h : ∀ k, p k y = p k (m k (T k))
    · exact Or.inl h
    · right
      push Not at h
      have h1 : ∀ k < Nat.find h, p k y = p k (m k (T k)) :=
        fun k hk => not_not.1 (Nat.find_min h hk)
      have h2 : ∀ k ≤ Nat.find h, y ∈ T k := by
        intro k
        induction k with
        | zero => exact fun _ => hy
        | succ k ih =>
          intro hk
          rw [hT1]
          exact ⟨ih (by omega), h1 k (by omega)⟩
      exact ⟨Nat.find h, h1, lt_of_le_of_ne (hm _ _ (hTne _) y (h2 _ le_rfl))
        (Ne.symm (Nat.find_spec h))⟩

theorem exists_isLeast_lex [T1Space X] [WellFoundedLT α] (hp : ∀ n, IsLocallyConstant (p n))
    (hb : Separates p univ) (hc : CompleteSeq p) {S : Set X} (hcl : IsClosed S) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, y = m ∨ ∃ n, (∀ k < n, p k m = p k y) ∧ p n m < p n y := by
  obtain ⟨c, h1, h2⟩ := exists_lexInf p hne
  choose x hxS hx using h1
  obtain ⟨m, hm⟩ := hc x fun n j hj k hk => (hx j k (hk.trans_le hj)).trans (hx n k hk).symm
  have hmc : ∀ k, p k m = c k := by
    intro k
    obtain ⟨j, hj1, hj2⟩ := ((hm.eventually ((isClopen_cls hp (k + 1) m).isOpen.mem_nhds
      (mem_cls_self _ m))).and (eventually_gt_atTop k)).exists
    exact (hj1 k k.lt_succ_self).symm.trans (hx j k hj2)
  refine ⟨m, hcl.mem_of_tendsto hm (Eventually.of_forall hxS), fun y hy => ?_⟩
  rcases h2 y hy with h | ⟨n, h, h'⟩
  · left
    by_contra hcon
    obtain ⟨n, hn⟩ := hb.basis m (mem_univ m) _ (isOpen_compl_singleton.mem_nhds (Ne.symm hcon))
    exact hn y (mem_univ y) (fun k _ => (h k).trans (hmc k).symm) rfl
  · exact Or.inr ⟨n, fun k hk => (hmc k).trans (h k hk).symm, by rwa [hmc n]⟩

/-- If the classes of `p` form a base and `p` is complete, then `X` has a monotone order. -/
theorem exists_isMonotoneOrder [T1Space X] [WellFoundedLT α] (hp : ∀ n, IsLocallyConstant (p n))
    (hb : Separates p univ) (hc : CompleteSeq p) :
    ∃ o : LinearOrder X, @IsMonotoneOrder X _ o := by
  have hinj : Function.Injective fun x => toLex fun n => p n x := by
    intro x y hxy
    by_contra hcon
    obtain ⟨n, hn⟩ := hb.basis x (mem_univ x) _ (isOpen_compl_singleton.mem_nhds hcon)
    exact hn y (mem_univ y) (fun k _ => (congrFun (toLex.injective hxy) k).symm) rfl
  let o : LinearOrder X := LinearOrder.lift' (fun x => toLex fun n => p n x) hinj
  have hlt : ∀ x y : X, x < y ↔ ∃ n, (∀ k < n, p k x = p k y) ∧ p n x < p n y := fun x y => Iff.rfl
  refine ⟨o, ⟨fun a => ?_, fun a => ?_, fun S hS hne => ?_⟩⟩
  · exact (isOpen_lex hp a).1
  · exact (isOpen_lex hp a).2
  · obtain ⟨m, hm, h⟩ := exists_isLeast_lex hp hb hc hS hne
    refine ⟨m, hm, fun y hy => ?_⟩
    rcases h y hy with rfl | h
    · exact le_rfl
    · exact le_of_lt ((hlt m y).2 h)

end LexOrder

/-! ### Monotone orders of closed subsets extend -/

section MonotoneExtension

variable {X α : Type*} [TopologicalSpace X] [T2Space X] [LinearOrder α] [WellFoundedLT α]
  {p : ℕ → X → α}

open Classical in
/-- **Extension of monotone orders.** If the classes of `p` form a base of `X` and `p` is complete,
then every monotone order of a nonempty closed subspace `i : A → X` can be extended to a monotone order
of `X`. -/
theorem IsMonotoneOrder.extend (hp : ∀ n, IsLocallyConstant (p n)) (hb : Separates p univ)
    (hc : CompleteSeq p) {A : Type*} [TopologicalSpace A] [Nonempty A] [LinearOrder A]
    (hZo : IsMonotoneOrder A) {i : A → X} (hi : IsClosedEmbedding i) :
    ∃ o : LinearOrder X, @IsMonotoneOrder X _ o ∧ ∀ a b : A, a ≤ b → o.le (i a) (i b) := by
  obtain ⟨Z, hZi⟩ : ∃ Z, Z = range i := ⟨_, rfl⟩
  have hZ : IsClosed Z := hZi ▸ hi.isClosed_range
  have hne : Z.Nonempty := hZi ▸ range_nonempty i
  have hiZ : ∀ a, i a ∈ Z := fun a => hZi ▸ mem_range_self a
  have hsep : Separates p Z := by
    refine ⟨fun z _ U hU => ?_, fun x hx => ?_⟩
    · obtain ⟨n, hn⟩ := hb.basis z (mem_univ z) U hU
      exact ⟨n, fun y _ hy => hn y (mem_univ y) hy⟩
    · obtain ⟨n, hn⟩ := hb.basis x (mem_univ x) _ (hZ.isOpen_compl.mem_nhds hx)
      exact ⟨n, fun y hy hyx => hn y (mem_univ y) hyx hy⟩
  obtain ⟨r, l, hrZ, hr1, hr, hrl, hl1, hconst⟩ := exists_retraction hp hsep hne
  have hqex : ∀ x, ∃ a, i a = r x := fun x => by
    have := hrZ x
    rwa [hZi] at this
  choose q hqr using hqex
  have hq : Continuous q := by
    rw [hi.isInducing.continuous_iff, show i ∘ q = r from funext hqr]
    exact hr
  have hq1 : ∀ x ∈ Z, i (q x) = x := fun x hx => (hqr x).trans (hr1 x hx)
  have hqi : ∀ a, q (i a) = a := fun a => hi.injective (hq1 _ (hiZ a))
  have hqinj : ∀ x ∈ Z, ∀ y ∈ Z, q x = q y → x = y := fun x hx y hy h => by
    rw [← hq1 x hx, ← hq1 y hy, h]
  have hev1 : ∀ x0 y, q x0 < y → ∀ᶠ x in 𝓝 x0, q x < y := fun x0 y h =>
    ((hZo.isOpen_Iio y).preimage hq).mem_nhds h
  have hev2 : ∀ x0 y, y < q x0 → ∀ᶠ x in 𝓝 x0, y < q x := fun x0 y h =>
    ((hZo.isOpen_Ioi y).preimage hq).mem_nhds h
  have hql : ∀ x ∉ Z, i (q x) ∈ cls p (l x) x := fun x hx => hqr x ▸ hrl x hx
  -- the first point `F V` of a closed set `V`
  have hF : ∀ V : Set A, ∃ y : WithTop A, IsClosed V → ∀ w : A, y ≤ ↑w ↔ ∃ v ∈ V, v ≤ w := by
    intro V
    by_cases hV : IsClosed V ∧ V.Nonempty
    · obtain ⟨v0, hv0, hmin⟩ := hZo.exists_isLeast V hV.1 hV.2
      refine ⟨↑v0, fun _ w => ?_⟩
      rw [WithTop.coe_le_coe]
      exact ⟨fun h => ⟨v0, hv0, h⟩, fun ⟨v, hv, h⟩ => (hmin hv).trans h⟩
    · refine ⟨⊤, fun hVc w => ⟨fun h => ?_, fun ⟨v, hv, _⟩ => absurd ⟨hVc, v, hv⟩ hV⟩⟩
      exact absurd (top_le_iff.1 h) (WithTop.coe_ne_top)
  choose F hF using hF
  let V : X → Set A := fun x => {v | q x ≤ v ∧ i v ∉ cls p (l x) x}
  have hge : ∀ a : A, IsClosed {v : A | a ≤ v} := fun a => by
    have h : {v : A | a ≤ v} = (Iio a)ᶜ := by
      ext v
      simp
    rw [h]
    exact (hZo.isOpen_Iio a).isClosed_compl
  have hVc : ∀ x, IsClosed (V x) := fun x =>
    (hge (q x)).inter ((isClopen_cls hp (l x) x).compl.isClosed.preimage hi.continuous)
  let Y : X → WithTop A := fun x => if x ∈ Z then ↑(q x) else F (V x)
  let L : X → ℕ := fun x => if x ∈ Z then 0 else l x + 1
  have hY1 : ∀ x ∈ Z, Y x = ↑(q x) := fun x hx => ite_eq_left hx
  have hY2 : ∀ x ∉ Z, Y x = F (V x) := fun x hx => ite_eq_right hx
  have hL1 : ∀ x ∈ Z, L x = 0 := fun x hx => ite_eq_left hx
  have hL2 : ∀ x ∉ Z, L x = l x + 1 := fun x hx => ite_eq_right hx
  have hYle : ∀ x ∉ Z, ∀ w : A, Y x ≤ ↑w ↔ ∃ v ∈ V x, v ≤ w := fun x hx => by
    rw [hY2 x hx]
    exact hF _ (hVc x)
  -- basic facts on `Y`
  have K2 : ∀ x ∉ Z, (↑(q x) : WithTop A) < Y x := by
    intro x hx
    rw [← not_le, hYle x hx]
    rintro ⟨v, hv, hvq⟩
    obtain rfl : v = q x := le_antisymm hvq hv.1
    exact hv.2 (hql x hx)
  have K3 : ∀ x ∉ Z, ∀ w : A, q x ≤ w → i w ∉ cls p (l x) x → Y x ≤ ↑w :=
    fun x hx w h1 h2 => (hYle x hx w).2 ⟨w, ⟨h1, h2⟩, le_rfl⟩
  have K4 : ∀ x ∉ Z, ∀ y : A, Y x = ↑y → q x < y ∧ i y ∉ cls p (l x) x := by
    intro x hx y hy
    obtain ⟨v, hv, hvy⟩ := (hYle x hx y).1 hy.le
    have h1 : Y x ≤ ↑v := (hYle x hx v).2 ⟨v, hv, le_rfl⟩
    rw [hy, WithTop.coe_le_coe] at h1
    obtain rfl : v = y := le_antisymm hvy h1
    exact ⟨WithTop.coe_lt_coe.1 (hy ▸ K2 x hx), hv.2⟩
  have hloc : ∀ x ∉ Z, ∀ y ∈ cls p (l x + 1) x, y ∉ Z ∧ Y y = Y x ∧ L y = L x := by
    intro x hx y hy
    have hyZ : y ∉ Z := fun h => hl1 x hx y h hy
    obtain ⟨h1, h2⟩ := hconst x hx y hy
    have h3 : V y = V x := by
      have h4 : q y = q x := hi.injective ((hqr y).trans (h2.trans (hqr x).symm))
      have h5 : cls p (l y) y = cls p (l x) x := by
        rw [h1]
        exact cls_eq (cls_anti (Nat.le_succ _) x hy)
      change {v : A | q y ≤ v ∧ i v ∉ cls p (l y) y} = _
      rw [h4, h5]
    exact ⟨hyZ, by rw [hY2 y hyZ, hY2 x hx, h3], by rw [hL2 y hyZ, hL2 x hx, h1]⟩
  have hnbhd : ∀ x n, ∀ᶠ y in 𝓝 x, y ∈ cls p n x := fun x n =>
    (isClopen_cls hp n x).isOpen.mem_nhds (mem_cls_self n x)
  have hlarge : ∀ z ∈ Z, ∀ m y, y ∈ cls p m z → y ∉ Z → m ≤ l y := by
    intro z hz m y hy hyZ
    by_contra hcon
    exact hl1 y hyZ z hz (cls_anti (by omega) y (mem_cls_comm hy))
  -- the order
  let key : X → WithTop A ×ₗ (ℕᵒᵈ ×ₗ Lex (ℕ → α)) := fun x =>
    toLex (Y x, toLex (OrderDual.toDual (L x), toLex fun n => p n x))
  have hinj : Function.Injective key := by
    intro x y hxy
    by_contra hcon
    have h1 : ∀ n, p n x = p n y := fun n => congrFun (congrArg
      (fun k : WithTop A ×ₗ (ℕᵒᵈ ×ₗ Lex (ℕ → α)) => (ofLex (ofLex (ofLex k).2).2 : ℕ → α)) hxy) n
    obtain ⟨n, hn⟩ := hb.basis x (mem_univ x) _ (isOpen_compl_singleton.mem_nhds hcon)
    exact hn y (mem_univ y) (fun k _ => (h1 k).symm) rfl
  let o : LinearOrder X := LinearOrder.lift' key hinj
  have hlt : ∀ x y : X, x < y ↔ Y x < Y y ∨ Y x = Y y ∧ (L y < L x ∨ L x = L y ∧
      ∃ n, (∀ k < n, p k x = p k y) ∧ p n x < p n y) := by
    intro x y
    have h1 : x < y ↔ key x < key y := Iff.rfl
    rw [h1, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
    exact Iff.rfl
  refine ⟨o, ⟨fun a => ?_, fun a => ?_, fun S hS hSne => ?_⟩, fun a b hab => ?_⟩
  · -- the rays `{x | x < a}` are open
    rw [isOpen_iff_mem_nhds]
    intro x0 (hx0 : x0 < a)
    by_cases hx : x0 ∈ Z
    · have h1 : Y x0 < Y a := by
        rcases (hlt x0 a).1 hx0 with h | ⟨h, h' | ⟨h', -⟩⟩
        · exact h
        · rw [hL1 x0 hx] at h'
          exact absurd h' (Nat.not_lt_zero _)
        · by_cases ha : a ∈ Z
          · rw [hY1 x0 hx, hY1 a ha, WithTop.coe_inj] at h
            obtain rfl := hqinj x0 hx a ha h
            exact absurd hx0 (lt_irrefl _)
          · rw [hL1 x0 hx, hL2 a ha] at h'
            omega
      rw [hY1 x0 hx] at h1
      have h2 : ∀ᶠ x in 𝓝 x0, x ∉ Z → L a < L x := by
        filter_upwards [hnbhd x0 (L a)] with x hx1 hxZ
        have := hlarge x0 hx (L a) x hx1 hxZ
        rw [hL2 x hxZ]
        omega
      suffices h3 : ∀ᶠ x in 𝓝 x0, (x ∈ Z → Y x < Y a) ∧ (x ∉ Z → Y x ≤ Y a) by
        filter_upwards [h2, h3] with x hx2 hx3
        by_cases hxZ : x ∈ Z
        · exact (hlt x a).2 (Or.inl (hx3.1 hxZ))
        · rcases (hx3.2 hxZ).lt_or_eq with h | h
          · exact (hlt x a).2 (Or.inl h)
          · exact (hlt x a).2 (Or.inr ⟨h, Or.inl (hx2 hxZ)⟩)
      by_cases hYa : Y a = ⊤
      · refine Eventually.of_forall fun x => ⟨fun hxZ => ?_, fun _ => hYa ▸ le_top⟩
        rw [hYa, hY1 x hxZ]
        exact WithTop.coe_lt_top _
      · obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hYa
        rw [← hy] at h1 ⊢
        rw [WithTop.coe_lt_coe] at h1
        have h3 := hev1 x0 y h1
        have hne : x0 ≠ i y := by
          intro h
          rw [h, hqi] at h1
          exact absurd h1 (lt_irrefl _)
        obtain ⟨m, hm⟩ := hb.basis x0 (mem_univ x0) _ (isOpen_compl_singleton.mem_nhds hne)
        filter_upwards [h3, hnbhd x0 m] with x hx3 hxm
        refine ⟨fun hxZ => ?_, fun hxZ => K3 x hxZ y hx3.le fun hcon => ?_⟩
        · rw [hY1 x hxZ]
          exact WithTop.coe_lt_coe.2 hx3
        · refine hm (i y) (mem_univ _) ?_ rfl
          rw [← cls_eq hxm]
          exact cls_anti (hlarge x0 hx m x hxm hxZ) x hcon
    · obtain ⟨U, hU, hUa⟩ : ∃ U ∈ 𝓝 x0, ∀ x ∈ U, x ∈ cls p (l x0 + 1) x0 → x < a := by
        rcases (hlt x0 a).1 hx0 with h | ⟨h, h' | ⟨h', h''⟩⟩
        · refine ⟨univ, univ_mem, fun x _ hx1 => (hlt x a).2 (Or.inl ?_)⟩
          rwa [(hloc x0 hx x hx1).2.1]
        · refine ⟨univ, univ_mem, fun x _ hx1 => (hlt x a).2 (Or.inr ?_)⟩
          rw [(hloc x0 hx x hx1).2.1, (hloc x0 hx x hx1).2.2]
          exact ⟨h, Or.inl h'⟩
        · refine ⟨_, (isOpen_lex hp a).1.mem_nhds h'', fun x hx2 hx1 => (hlt x a).2 (Or.inr ?_)⟩
          rw [(hloc x0 hx x hx1).2.1, (hloc x0 hx x hx1).2.2]
          exact ⟨h, Or.inr ⟨h', hx2⟩⟩
      filter_upwards [hU, hnbhd x0 (l x0 + 1)] with x h1 h2 using hUa x h1 h2
  · -- the rays `{x | a < x}` are open
    rw [isOpen_iff_mem_nhds]
    intro x0 (hx0 : a < x0)
    by_cases hx : x0 ∈ Z
    · have h1 : Y a < Y x0 ∨ Y a = Y x0 ∧ a ∉ Z := by
        rcases (hlt a x0).1 hx0 with h | ⟨h, h'⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, fun ha => ?_⟩
          rw [hY1 x0 hx, hY1 a ha, WithTop.coe_inj] at h
          obtain rfl := hqinj a ha x0 hx h
          exact absurd hx0 (lt_irrefl _)
      rw [hY1 x0 hx] at h1
      have hYq : ∀ x, (↑(q x) : WithTop A) ≤ Y x := by
        intro x
        by_cases hxZ : x ∈ Z
        · exact (hY1 x hxZ).ge
        · exact (K2 x hxZ).le
      rcases h1 with h1 | ⟨h1, ha⟩
      · obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h1)
        rw [← hy, WithTop.coe_lt_coe] at h1
        have h3 := hev2 x0 y h1
        filter_upwards [h3] with x hx3
        refine (hlt a x).2 (Or.inl ?_)
        rw [← hy]
        exact (WithTop.coe_lt_coe.2 hx3).trans_le (hYq x)
      · obtain ⟨h2, h3⟩ := K4 a ha _ h1
        have h4 := hev2 x0 (q a) h2
        have h5 : ∀ᶠ x in 𝓝 x0, i (q x) ∉ cls p (l a) a :=
          ((isClopen_cls hp (l a) a).compl.isOpen.preimage (hi.continuous.comp hq)).mem_nhds h3
        filter_upwards [h4, h5] with x hx4 hx5
        have h6 : Y a ≤ ↑(q x) := K3 a ha (q x) hx4.le hx5
        by_cases hxZ : x ∈ Z
        · rw [← hY1 x hxZ] at h6
          rcases h6.lt_or_eq with h | h
          · exact (hlt a x).2 (Or.inl h)
          · refine (hlt a x).2 (Or.inr ⟨h, Or.inl ?_⟩)
            rw [hL1 x hxZ, hL2 a ha]
            omega
        · exact (hlt a x).2 (Or.inl (h6.trans_lt (K2 x hxZ)))
    · obtain ⟨U, hU, hUa⟩ : ∃ U ∈ 𝓝 x0, ∀ x ∈ U, x ∈ cls p (l x0 + 1) x0 → a < x := by
        rcases (hlt a x0).1 hx0 with h | ⟨h, h' | ⟨h', h''⟩⟩
        · refine ⟨univ, univ_mem, fun x _ hx1 => (hlt a x).2 (Or.inl ?_)⟩
          rwa [(hloc x0 hx x hx1).2.1]
        · refine ⟨univ, univ_mem, fun x _ hx1 => (hlt a x).2 (Or.inr ?_)⟩
          rw [(hloc x0 hx x hx1).2.1, (hloc x0 hx x hx1).2.2]
          exact ⟨h, Or.inl h'⟩
        · refine ⟨_, (isOpen_lex hp a).2.mem_nhds h'', fun x hx2 hx1 => (hlt a x).2 (Or.inr ?_)⟩
          rw [(hloc x0 hx x hx1).2.1, (hloc x0 hx x hx1).2.2]
          exact ⟨h, Or.inr ⟨h', hx2⟩⟩
      filter_upwards [hU, hnbhd x0 (l x0 + 1)] with x h1 h2 using hUa x h1 h2
  · -- every nonempty closed set has a least element
    have hqY : ∀ s, ∀ w : A, Y s = ↑w → s ∈ Z → q s = w := fun s w h hs => by
      rw [hY1 s hs] at h
      exact WithTop.coe_inj.1 h
    have H1 : ∃ s0 ∈ S, ∀ s ∈ S, Y s0 ≤ Y s := by
      let T : Set A := {w | ∃ s ∈ S, Y s ≤ ↑w}
      by_cases hT : T.Nonempty
      · obtain ⟨z0, hz0, hmin⟩ := hZo.exists_isLeast (closure T) isClosed_closure hT.closure
        have hmin' : ∀ w ∈ T, z0 ≤ w := fun w hw => hmin (subset_closure hw)
        have hzT : z0 ∈ T := by
          by_contra hcon
          have hzS : i z0 ∉ S := fun h => hcon ⟨i z0, h, by rw [hY1 _ (hiZ z0), hqi]⟩
          obtain ⟨m, hm⟩ := hb.basis (i z0) (mem_univ _) _ (hS.isOpen_compl.mem_nhds hzS)
          let E : Set A := {w | z0 ≤ w ∧ i w ∉ cls p m (i z0)}
          have hEc : IsClosed E :=
            (hge z0).inter ((isClopen_cls hp m _).compl.isClosed.preimage hi.continuous)
          obtain ⟨t, ⟨s, hs, hst⟩, ht⟩ : ∃ t ∈ T, ∀ d ∈ E, t < d := by
            by_cases hE : E.Nonempty
            · obtain ⟨a, ha, hamin⟩ := hZo.exists_isLeast E hEc hE
              have h1 : z0 < a := lt_of_le_of_ne ha.1 fun h => ha.2 (h ▸ mem_cls_self m _)
              obtain ⟨t, hta, htT⟩ := mem_closure_iff.1 hz0 _ (hZo.isOpen_Iio a) h1
              exact ⟨t, htT, fun d hd => lt_of_lt_of_le hta (hamin hd)⟩
            · obtain ⟨t, ht⟩ := hT
              exact ⟨t, ht, fun d hd => absurd ⟨d, hd⟩ hE⟩
          have hsm : s ∉ cls p m (i z0) := fun h => hm s (mem_univ s) h hs
          by_cases hsZ : s ∈ Z
          · have h1 : q s ≤ t := by
              rw [hY1 s hsZ] at hst
              exact WithTop.coe_le_coe.1 hst
            have h2 : z0 ≤ q s := hmin' _ ⟨s, hs, (hY1 s hsZ).le⟩
            have h3 : q s ∈ E := ⟨h2, by rw [hq1 s hsZ]; exact hsm⟩
            exact absurd (ht _ h3) (not_lt.2 h1)
          · obtain ⟨v, hv, hvt⟩ := (hYle s hsZ t).1 hst
            have hvT : v ∈ T := ⟨s, hs, (hYle s hsZ v).2 ⟨v, hv, le_rfl⟩⟩
            have hvm : i v ∈ cls p m (i z0) := by
              by_contra h
              exact absurd (ht v ⟨hmin' v hvT, h⟩) (not_lt.2 hvt)
            obtain ⟨u, hu1, hu2⟩ : ∃ u : X, u ∈ cls p (l s) s ∧ u ∈ cls p m (i z0) := by
              rcases le_or_gt (q s) z0 with h | h
              · refine ⟨i z0, ?_, mem_cls_self m _⟩
                by_contra h1
                exact hcon ⟨s, hs, K3 s hsZ z0 h h1⟩
              · refine ⟨i (q s), hql s hsZ, ?_⟩
                by_contra h1
                exact absurd (ht _ ⟨h.le, h1⟩) (not_lt.2 (hv.1.trans hvt))
            rcases le_total m (l s) with h | h
            · refine hsm ?_
              rw [← cls_eq hu2]
              exact cls_anti h u (mem_cls_comm hu1)
            · refine hv.2 ?_
              rw [← cls_eq hu1]
              refine cls_anti h u ?_
              rw [cls_eq hu2]
              exact hvm
        obtain ⟨s0, hs0, h0⟩ := hzT
        refine ⟨s0, hs0, fun s hs => h0.trans ?_⟩
        by_cases hYs : Y s = ⊤
        · exact hYs ▸ le_top
        · obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hYs
          rw [← hy]
          exact WithTop.coe_le_coe.2 (hmin' y ⟨s, hs, hy.ge⟩)
      · obtain ⟨s0, hs0⟩ := hSne
        refine ⟨s0, hs0, fun s hs => ?_⟩
        by_cases hYs : Y s = ⊤
        · exact hYs ▸ le_top
        · obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 hYs
          exact absurd ⟨y, s, hs, hy.ge⟩ hT
    obtain ⟨s0, hs0, hmin0⟩ := H1
    have H2 : ∃ M, ∀ s ∈ S, Y s = Y s0 → L s ≤ M := by
      by_contra hcon
      push Not at hcon
      choose s hsS hsY hsL using hcon
      have hsZ : ∀ k, s k ∉ Z := fun k h => by
        have := hsL k
        rw [hL1 _ h] at this
        exact Nat.not_lt_zero _ this
      have hsl : ∀ k, k ≤ l (s k) := fun k => by
        have := hsL k
        rw [hL2 _ (hsZ k)] at this
        omega
      have hu : ∀ k, (↑(q (s k)) : WithTop A) < Y s0 := fun k => hsY k ▸ K2 _ (hsZ k)
      have hcross : ∀ j k, q (s j) ≤ q (s k) → r (s k) ∈ cls p (l (s j)) (r (s j)) := by
        intro j k hjk
        rw [cls_eq (hrl _ (hsZ j)), ← hqr]
        by_contra h
        have h1 := K3 _ (hsZ j) (q (s k)) hjk h
        rw [hsY j] at h1
        exact absurd (hu k) (not_lt.2 h1)
      obtain ⟨a, ha⟩ := hc (fun k => r (s k)) (by
        intro n m hmn
        rcases le_total (q (s n)) (q (s m)) with h | h
        · exact cls_anti (hsl n) _ (hcross n m h)
        · exact mem_cls_comm (cls_anti (hmn.trans (hsl m)) _ (hcross m n h)))
      have haZ : a ∈ Z := hZ.mem_of_tendsto ha (Eventually.of_forall fun k => hrZ _)
      have hsa : Tendsto s atTop (𝓝 a) := by
        rw [tendsto_def]
        intro U hU
        obtain ⟨n, hn⟩ := hb.basis a (mem_univ a) U hU
        filter_upwards [ha.eventually (hnbhd a n), eventually_ge_atTop n] with k hk1 hk2
        refine hn _ (mem_univ _) ?_
        rw [← cls_eq hk1]
        exact mem_cls_comm (cls_anti (hk2.trans (hsl k)) _ (hrl _ (hsZ k)))
      have haS : a ∈ S := hS.mem_of_tendsto hsa (Eventually.of_forall hsS)
      have hqa : Tendsto (fun k => q (s k)) atTop (𝓝 (q a)) := (hq.tendsto a).comp hsa
      have h1 : Y (s 0) ≤ ↑(q a) := by
        rw [hsY 0, ← hY1 a haZ]
        exact hmin0 a haS
      obtain ⟨v, hv, hva⟩ := (hYle _ (hsZ 0) _).1 h1
      have h2 : ∀ᶠ k in atTop, Y (s 0) ≤ ↑(q (s k)) := by
        rcases hva.lt_or_eq with h | h
        · filter_upwards [hqa.eventually ((hZo.isOpen_Ioi v).mem_nhds h)] with k hk
          exact (hYle _ (hsZ 0) _).2 ⟨v, hv, le_of_lt hk⟩
        · have h3 : q (s 0) < q a := by
            refine lt_of_le_of_ne (h ▸ hv.1) fun h4 => hv.2 ?_
            rw [h, ← h4]
            exact hql _ (hsZ 0)
          have h5 : a ∉ cls p (l (s 0)) (s 0) := fun h6 => hv.2 (by rw [h, hq1 a haZ]; exact h6)
          filter_upwards [hqa.eventually ((hZo.isOpen_Ioi _).mem_nhds h3), ha.eventually
            ((isClopen_cls hp (l (s 0)) (s 0)).isClosed.isOpen_compl.mem_nhds h5)] with k hk1 hk2
          exact K3 _ (hsZ 0) _ (le_of_lt hk1) (by rw [hqr]; exact hk2)
      obtain ⟨k, hk⟩ := h2.exists
      rw [hsY 0] at hk
      exact absurd (hu k) (not_lt.2 hk)
    obtain ⟨M, hM⟩ := H2
    obtain ⟨s1, ⟨hs1, hs1Y⟩, hs1L⟩ : ∃ s1 ∈ {s | s ∈ S ∧ Y s = Y s0},
        ∀ s ∈ {s | s ∈ S ∧ Y s = Y s0}, L s ≤ L s1 := by
      have hfin : (L '' {s | s ∈ S ∧ Y s = Y s0}).Finite :=
        (Set.finite_le_nat M).subset (image_subset_iff.2 fun s hs => hM s hs.1 hs.2)
      obtain ⟨_, ⟨s1, hs1, rfl⟩, h⟩ := Set.exists_max_image _ id hfin ⟨_, s0, ⟨hs0, rfl⟩, rfl⟩
      exact ⟨s1, hs1, fun s hs => h _ ⟨s, hs, rfl⟩⟩
    by_cases hZ1 : s1 ∈ Z
    · refine ⟨s1, hs1, fun s hs => ?_⟩
      rcases (hmin0 s hs).lt_or_eq with h | h
      · exact le_of_lt ((hlt s1 s).2 (Or.inl (hs1Y ▸ h)))
      · have h1 := hs1L s ⟨hs, h.symm⟩
        rw [hL1 s1 hZ1] at h1
        have h2 : s ∈ Z := by
          by_contra h3
          rw [hL2 s h3] at h1
          omega
        have h3 : Y s = ↑(q s1) := by rw [← h, ← hs1Y, hY1 s1 hZ1]
        exact le_of_eq (hqinj s h2 s1 hZ1 (hqY s _ h3 h2)).symm
    · let S3 : Set X := {s | s ∈ S ∧ Y s = Y s0 ∧ L s = L s1}
      have hS3 : IsClosed S3 := by
        rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro x hx3
        by_cases hxS : x ∈ S
        · by_cases hxZ : x ∈ Z
          · filter_upwards [hnbhd x (L s1)] with y hy hyS
            by_cases hyZ : y ∈ Z
            · have := hyS.2.2
              rw [hL1 y hyZ, hL2 s1 hZ1] at this
              omega
            · have h1 := hlarge x hxZ _ y hy hyZ
              have h2 := hyS.2.2
              rw [hL2 y hyZ] at h2
              omega
          · filter_upwards [hnbhd x (l x + 1)] with y hy hyS
            obtain ⟨-, h1, h2⟩ := hloc x hxZ y hy
            exact hx3 ⟨hxS, h1 ▸ hyS.2.1, h2 ▸ hyS.2.2⟩
        · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy hyS using hy hyS.1
      obtain ⟨m, ⟨hmS, hmY, hmL⟩, hmin⟩ :=
        exists_isLeast_lex hp hb hc hS3 ⟨s1, hs1, hs1Y, rfl⟩
      refine ⟨m, hmS, fun s hs => ?_⟩
      rcases (hmin0 s hs).lt_or_eq with h | h
      · exact le_of_lt ((hlt m s).2 (Or.inl (hmY ▸ h)))
      · rcases (hs1L s ⟨hs, h.symm⟩).lt_or_eq with h1 | h1
        · exact le_of_lt ((hlt m s).2 (Or.inr ⟨hmY.trans h, Or.inl (hmL ▸ h1)⟩))
        · rcases hmin s ⟨hs, h.symm, h1⟩ with rfl | h2
          · exact le_rfl
          · exact le_of_lt ((hlt m s).2 (Or.inr ⟨hmY.trans h, Or.inr ⟨hmL.trans h1.symm, h2⟩⟩))
  · -- the order of `A` is extended
    rcases hab.lt_or_eq with h | rfl
    · refine le_of_lt ((hlt (i a) (i b)).2 (Or.inl ?_))
      rw [hY1 _ (hiZ a), hY1 _ (hiZ b), hqi, hqi]
      exact WithTop.coe_lt_coe.2 h
    · exact le_rfl

end MonotoneExtension

/-! ### Strongly zero-dimensional metrizable spaces -/

section StronglyZero

/-- A step function. In a strongly zero-dimensional metric space the identity can be approximated by
locally constant maps. -/
theorem exists_step {X : Type*} [MetricSpace X] (h0 : StronglyZeroDimensional X) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : X → X, IsLocallyConstant p ∧ ∀ y, dist y (p y) < ε := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT X
  -- `c x` is the first point with distance less than `ε` from `x`
  have hc : ∀ x : X, ∃ c, dist x c < ε ∧ ∀ c', dist x c' < ε → c ≤ c' := by
    intro x
    obtain ⟨c, hc, h⟩ := (wellFounded_lt (α := X)).has_min {c | dist x c < ε}
      ⟨x, by simpa using hε⟩
    exact ⟨c, hc, fun c' hc' => not_lt.1 (h c' hc')⟩
  choose c hc1 hc2 using hc
  let δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  let G : ℕ → Set X := fun n => {x | dist x (c x) + δ n ≤ ε}
  -- points of `G n` with different first points are far from each other
  have hfar : ∀ n, ∀ x ∈ G n, ∀ y ∈ G n, dist x y < δ n → c x = c y := by
    have key : ∀ n, ∀ x ∈ G n, ∀ y, dist x y < δ n → c y ≤ c x := by
      intro n x hx y hxy
      refine hc2 y _ ?_
      have h1 : dist x (c x) + δ n ≤ ε := hx
      have h2 := dist_triangle y x (c x)
      rw [dist_comm y x] at h2
      linarith
    exact fun n x hx y hy hxy =>
      le_antisymm (key n y hy x (dist_comm x y ▸ hxy)) (key n x hx y hxy)
  let O : ℕ → Set X := fun n => ⋃ x ∈ G n, Metric.ball x (δ n / 2)
  have hO : ∀ n, IsOpen (O n) := fun n => isOpen_biUnion fun x _ => Metric.isOpen_ball
  have hGO : ∀ n, closure (G n) ⊆ O n := by
    intro n y hy
    obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 hy (δ n / 2) (by have := hδ n; positivity)
    exact mem_biUnion hx hxy
  choose C hC1 hC2 hC3 using fun n => h0 (closure (G n)) (O n)ᶜ isClosed_closure
    (hO n).isClosed_compl (disjoint_compl_right_iff_subset.2 (hGO n))
  have hCO : ∀ n, C n ⊆ O n := fun n => disjoint_compl_right_iff_subset.1 (hC3 n)
  have hex : ∀ y, ∃ n, y ∈ C n := by
    intro y
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 (hc1 y)) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, hC2 n (subset_closure ?_)⟩
    change dist y (c y) + (1 / 2 : ℝ) ^ n ≤ ε
    linarith
  have hw : ∀ y, ∃ x ∈ G (Nat.find (hex y)), dist y x < δ (Nat.find (hex y)) / 2 := by
    intro y
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hCO _ (Nat.find_spec (hex y)))
    exact ⟨x, hx, hxy⟩
  choose w hwG hwd using hw
  refine ⟨fun y => c (w y), (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, fun y => ?_⟩
  · have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ C (Nat.find (hex y)) :=
      (hC1 _).isOpen.mem_nhds (Nat.find_spec (hex y))
    have h2 : ∀ᶠ y' in 𝓝 y, ∀ k ∈ Finset.range (Nat.find (hex y)), y' ∉ C k := by
      rw [Filter.eventually_all_finset]
      exact fun k hk => (hC1 k).compl.isOpen.mem_nhds (Nat.find_min (hex y) (Finset.mem_range.1 hk))
    have h3 : ∀ᶠ y' in 𝓝 y, dist y' (w y) < δ (Nat.find (hex y)) / 2 :=
      Metric.isOpen_ball.mem_nhds (hwd y)
    filter_upwards [h1, h2, h3] with y' h1 h2 h3
    have h4 : Nat.find (hex y') = Nat.find (hex y) :=
      (Nat.find_eq_iff _).2 ⟨h1, fun k hk => h2 k (Finset.mem_range.2 hk)⟩
    have h5 := hwG y'
    have h6 := hwd y'
    rw [h4] at h5 h6
    refine hfar _ _ h5 _ (hwG y) ?_
    have h7 := dist_triangle (w y') y' (w y)
    rw [dist_comm (w y') y'] at h7
    linarith
  · have h1 : dist (w y) (c (w y)) + δ (Nat.find (hex y)) ≤ ε := hwG y
    have h2 := hwd y
    have h3 := dist_triangle y (w y) (c (w y))
    have h4 := hδ (Nat.find (hex y))
    linarith

/-- Locally constant maps `p n` with values close to the identity. -/
theorem exists_steps {X : Type*} [MetricSpace X] (h0 : StronglyZeroDimensional X) :
    ∃ p : ℕ → X → X, (∀ n, IsLocallyConstant (p n)) ∧ Separates p univ ∧
      (CompleteSpace X → ∀ x : ℕ → X, (∀ n, ∀ m ≥ n, x m ∈ cls p n (x n)) →
        ∃ a, Tendsto x atTop (𝓝 a)) := by
  choose p hp hd using fun n : ℕ => exists_step h0 (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have hcls : ∀ n x y, y ∈ cls p (n + 1) x → dist y x < 2 * (1 / 2) ^ n := by
    intro n x y hy
    have h1 := hd n y
    rw [hy n (Nat.lt_succ_self n)] at h1
    have h2 := hd n x
    have h3 := dist_triangle_right y x (p n x)
    linarith
  have hsmall : ∀ ε > 0, ∃ n : ℕ, 2 * (1 / 2 : ℝ) ^ n < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by linarith⟩
  refine ⟨p, hp, ⟨fun x _ U hU => ?_, fun x hx => absurd (mem_univ x) hx⟩, fun _ x hx => ?_⟩
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact ⟨n + 1, fun y _ hy => h ((hcls n x y hy).trans hn)⟩
  · refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hsmall ε hε
    exact ⟨n + 1, fun m hm => (hcls n _ _ (hx (n + 1) m hm)).trans hn⟩

end StronglyZero

/-! ### Monotone selections and monotone orders -/

section MonotoneSelections
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

theorem continuous_pair : Continuous fun p : X × X => ({p.1, p.2} : Set X) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  have key : ∀ U : Set X, (fun p : X × X => ({p.1, p.2} : Set X)) ⁻¹' U.powerset = U ×ˢ U := by
    intro U
    ext p
    simp only [mem_preimage, mem_powerset_iff, insert_subset_iff, singleton_subset_iff, mem_prod]
  exact ⟨fun U hU => key U ▸ hU.prod hU, fun U hU => key U ▸ hU.prod hU⟩

/-- A monotone selection for the closed subsets of `Z` consists of the least elements for a monotone
order of `Z`. -/
theorem exists_order [T2Space X] {Z : Set X} (hZ : IsClosed Z) {g : Set X → X}
    (hg : IsMonotoneSelection {S | S ∈ closedFamily X ∧ S ⊆ Z} g) :
    ∃ o : LinearOrder Z, @IsMonotoneOrder Z _ o ∧ ∀ S ∈ closedFamily X, S ⊆ Z →
      ∀ x y : Z, (x : X) = g S → (y : X) ∈ S → o.le x y := by
  classical
  obtain ⟨⟨hgc, hgm⟩, hmono⟩ := hg
  have hpD : ∀ x y : Z, ({(x : X), (y : X)} : Set X) ∈ {S | S ∈ closedFamily X ∧ S ⊆ Z} :=
    fun x y => ⟨⟨⟨x, mem_insert _ _⟩, (Set.toFinite _).isClosed⟩,
      insert_subset x.2 (singleton_subset_iff.2 y.2)⟩
  have hpair : ∀ S ∈ {S | S ∈ closedFamily X ∧ S ⊆ Z}, ∀ x y : Z, (x : X) = g S → (y : X) ∈ S →
      g {(x : X), (y : X)} = x := by
    intro S hS x y hx hy
    rw [hx]
    refine hmono _ ?_ S hS (insert_subset (hgm S hS) (singleton_subset_iff.2 hy)) (mem_insert _ _)
    rw [← hx]
    exact hpD x y
  let o : LinearOrder Z :=
    { le := fun x y => g {(x : X), (y : X)} = x
      le_refl := fun x => by
        have := hgm _ (hpD x x)
        simpa using this
      le_trans := by
        intro x y z hxy hyz
        have hT : ({(x : X), (y : X), (z : X)} : Set X) ∈ {S | S ∈ closedFamily X ∧ S ⊆ Z} :=
          ⟨⟨⟨x, mem_insert _ _⟩, (Set.toFinite _).isClosed⟩,
            insert_subset x.2 (insert_subset y.2 (singleton_subset_iff.2 z.2))⟩
        have h1 : ∀ m w : Z, (m : X) = g {(x : X), (y : X), (z : X)} →
            (w : X) ∈ ({(x : X), (y : X), (z : X)} : Set X) → g {(m : X), (w : X)} = m :=
          fun m w hm hw => hpair _ hT m w hm hw
        rcases hgm _ hT with h | h | h
        · exact h1 x z h.symm (by simp)
        · have h2 := h1 y x h.symm (by simp)
          rw [pair_comm] at h2
          have h3 : x = y := Subtype.ext (hxy.symm.trans h2)
          rw [h3]
          exact hyz
        · have h2 := h1 z y (mem_singleton_iff.1 h).symm (by simp)
          rw [pair_comm] at h2
          have h3 : y = z := Subtype.ext (hyz.symm.trans h2)
          rw [← h3]
          exact hxy
      le_antisymm := fun x y hxy hyx => by
        rw [pair_comm] at hyx
        exact Subtype.ext (hxy.symm.trans hyx)
      le_total := fun x y => by
        rcases hgm _ (hpD x y) with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rw [pair_comm]
          exact h
      toDecidableLE := Classical.decRel _ }
  have hc : Continuous fun p : Z × Z => g {(p.1 : X), (p.2 : X)} := by
    refine hgc.comp_continuous (continuous_pair.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)) fun p => hpD p.1 p.2
  refine ⟨o, ⟨fun a => ?_, fun a => ?_, fun S hS hne => ?_⟩, fun S hS hSZ x y hx hy =>
    hpair S ⟨hS, hSZ⟩ x y hx hy⟩
  · have h : @Iio Z o.toPreorder a = {y : Z | g {(a : X), (y : X)} = a}ᶜ := by
      ext y
      exact (@not_le Z o a y).symm
    rw [h]
    exact (isClosed_eq (hc.comp (Continuous.prodMk continuous_const continuous_id))
      continuous_const).isOpen_compl
  · have h : @Ioi Z o.toPreorder a = {y : Z | g {(y : X), (a : X)} = y}ᶜ := by
      ext y
      exact (@not_le Z o y a).symm
    rw [h]
    exact (isClosed_eq (hc.comp (Continuous.prodMk continuous_id continuous_const))
      continuous_subtype_val).isOpen_compl
  · have hS' : Subtype.val '' S ∈ {S | S ∈ closedFamily X ∧ S ⊆ Z} :=
      ⟨⟨hne.image _, hZ.isClosedEmbedding_subtypeVal.isClosedMap S hS⟩,
        by rintro _ ⟨x, -, rfl⟩; exact x.2⟩
    obtain ⟨m, hm, hmg⟩ := hgm _ hS'
    exact ⟨m, hm, fun x hx => hpair _ hS' m x hmg (mem_image_of_mem _ hx)⟩

end MonotoneSelections

/-! ### Questions 21, 22 and 23 -/

section Answers

variable {X : Type*} [TopologicalSpace X]

/-- **Question 21.** In a strongly zero-dimensional completely metrizable space every continuous
selection for the nonempty closed subsets of a closed set can be extended. -/
theorem question_21 [IsCompletelyMetrizableSpace X] (h0 : StronglyZeroDimensional X) {Z : Set X}
    (hZ : IsClosed Z) : ClosedSelectionsExtend Z := by
  let _ := upgradeIsCompletelyMetrizable X
  obtain ⟨p, hp, hb, hc⟩ := exists_steps h0
  intro g hg
  have : Nonempty X := ⟨g ∅⟩
  have hX : HasSelection (closedFamily X) := by
    obtain ⟨_, _⟩ := exists_wellFoundedLT X
    obtain ⟨o, ho⟩ := exists_isMonotoneOrder hp hb (hc inferInstance)
    exact @IsMonotoneOrder.hasSelection X _ o _ ho
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨f, hf⟩ := hX
    exact ⟨f, hf, fun S hS h => absurd (subset_empty_iff.1 h) hS.1.ne_empty⟩
  · have hsep : Separates p Z := by
      refine ⟨fun z _ U hU => ?_, fun x hx => ?_⟩
      · obtain ⟨n, hn⟩ := hb.basis z (mem_univ z) U hU
        exact ⟨n, fun y _ hy => hn y (mem_univ y) hy⟩
      · obtain ⟨n, hn⟩ := hb.basis x (mem_univ x) _ (hZ.isOpen_compl.mem_nhds hx)
        exact ⟨n, fun y hy hyx => hn y (mem_univ y) hyx hy⟩
    exact extend hX hp hsep hne g hg

/-- **Question 22.** In a strongly zero-dimensional completely metrizable space every monotone
selection for the nonempty closed subsets of a closed set can be extended to a monotone selection. -/
theorem question_22 [IsCompletelyMetrizableSpace X] (h0 : StronglyZeroDimensional X) {Z : Set X}
    (hZ : IsClosed Z) {g : Set X → X}
    (hg : IsMonotoneSelection {S | S ∈ closedFamily X ∧ S ⊆ Z} g) :
    ∃ f, IsMonotoneSelection (closedFamily X) f ∧ ∀ S ∈ closedFamily X, S ⊆ Z → f S = g S := by
  let _ := upgradeIsCompletelyMetrizable X
  obtain ⟨p, hp, hb, hc⟩ := exists_steps h0
  have : Nonempty X := ⟨g ∅⟩
  obtain ⟨oX, _⟩ := exists_wellFoundedLT X
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨o, ho⟩ := exists_isMonotoneOrder hp hb (hc inferInstance)
    obtain ⟨f, hf⟩ := @IsMonotoneOrder.exists_least X _ o _ ho
    exact ⟨f, @IsMonotoneOrder.isMonotoneSelection X _ o ho f hf,
      fun S hS h => absurd (subset_empty_iff.1 h) hS.1.ne_empty⟩
  · obtain ⟨oZ, hoZ, hle⟩ := exists_order hZ hg
    have : Nonempty Z := hne.to_subtype
    obtain ⟨o, ho, hext⟩ := @IsMonotoneOrder.extend X X _ _ oX _ p hp hb (hc inferInstance)
      Z _ _ oZ hoZ Subtype.val hZ.isClosedEmbedding_subtypeVal
    obtain ⟨f, hf⟩ := @IsMonotoneOrder.exists_least X _ o _ ho
    refine ⟨f, @IsMonotoneOrder.isMonotoneSelection X _ o ho f hf, fun S hS hSZ => ?_⟩
    have hgS : g S ∈ S := hg.1.2 S ⟨hS, hSZ⟩
    refine @IsLeast.unique X o.toPartialOrder S _ _ (hf S hS) ⟨hgS, fun x hx => ?_⟩
    exact hext ⟨g S, hSZ hgS⟩ ⟨x, hSZ hx⟩ (hle S hS hSZ _ _ rfl hx)

/-- A second countable space with a base of clopen sets is strongly zero-dimensional. -/
theorem stronglyZeroDimensional_of_basis [SecondCountableTopology X]
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U) : StronglyZeroDimensional X := by
  classical
  intro A B hA hB hAB
  have h1 : ∀ x : X, ∃ C, IsClopen C ∧ x ∈ C ∧ (Disjoint C A ∨ Disjoint C B) := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨C, hC, hxC, hCU⟩ := h x Bᶜ (hB.isOpen_compl.mem_nhds (disjoint_left.1 hAB hx))
      exact ⟨C, hC, hxC, Or.inr (disjoint_left.2 fun y hy => hCU hy)⟩
    · obtain ⟨C, hC, hxC, hCU⟩ := h x Aᶜ (hA.isOpen_compl.mem_nhds hx)
      exact ⟨C, hC, hxC, Or.inl (disjoint_left.2 fun y hy => hCU hy)⟩
  choose C hC hxC hCAB using h1
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.countable_cover_nhds fun x => (hC x).isOpen.mem_nhds (hxC x)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have h2 : (univ : Set X) = ∅ := by simpa using hTU.symm
    exact ⟨∅, isClopen_empty, fun x _ => (h2 ▸ mem_univ x : x ∈ (∅ : Set X)), empty_disjoint _⟩
  obtain ⟨t, ht⟩ := hT.exists_eq_range hTne
  have hex : ∀ x, ∃ n, x ∈ C (t n) := by
    intro x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hTU ▸ mem_univ x)
    rw [ht] at hy
    obtain ⟨n, rfl⟩ := hy
    exact ⟨n, hxy⟩
  -- `N x` is the first `n` with `x ∈ C (t n)`
  let N : X → ℕ := fun x => Nat.find (hex x)
  have hN : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ C (t (N x)) := (hC _).isOpen.mem_nhds (Nat.find_spec (hex x))
    have h2 : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range (N x), y ∉ C (t k) := by
      rw [Filter.eventually_all_finset]
      exact fun k hk => (hC _).compl.isOpen.mem_nhds (Nat.find_min (hex x) (Finset.mem_range.1 hk))
    filter_upwards [h1, h2] with y h1 h2
    exact (Nat.find_eq_iff _).2 ⟨h1, fun k hk => h2 k (Finset.mem_range.2 hk)⟩
  refine ⟨N ⁻¹' {n | ¬ Disjoint (C (t n)) A}, ⟨⟨by rw [← preimage_compl]; exact hN _⟩, hN _⟩,
    fun x hx hcon => disjoint_left.1 hcon (Nat.find_spec (hex x)) hx, disjoint_left.2 fun x hx hxB => ?_⟩
  exact disjoint_left.1 ((hCAB _).resolve_left hx) (Nat.find_spec (hex x)) hxB

/-- The irrational numbers are strongly zero-dimensional. -/
theorem stronglyZeroDimensional_irrational : StronglyZeroDimensional {x : ℝ // Irrational x} := by
  refine stronglyZeroDimensional_of_basis fun x U hU => ?_
  rw [nhds_subtype_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨a, b, hab, hVab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hab.1
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn hab.2
  refine ⟨Subtype.val ⁻¹' Ioo (a' : ℝ) b', ⟨?_, isOpen_Ioo.preimage continuous_subtype_val⟩,
    ⟨ha2, hb1⟩, fun y hy => hVU (hVab ⟨ha1.trans hy.1, hy.2.trans hb2⟩)⟩
  have h : (Subtype.val ⁻¹' Ioo (a' : ℝ) b' : Set {x : ℝ // Irrational x}) =
      Subtype.val ⁻¹' Icc (a' : ℝ) b' := by
    ext y
    refine ⟨fun hy => ⟨hy.1.le, hy.2.le⟩, fun hy => ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩⟩
    · exact fun h => y.2 ⟨a', h⟩
    · exact fun h => y.2 ⟨b', h.symm⟩
  rw [h]
  exact isClosed_Icc.preimage continuous_subtype_val

/-- **Question 23.** For every closed set `Z` of irrational numbers, every continuous selection for the
nonempty closed subsets of `Z` can be extended to the nonempty closed sets of irrational numbers. -/
theorem question_23 {Z : Set {x : ℝ // Irrational x}} (hZ : IsClosed Z) :
    ClosedSelectionsExtend Z := by
  have : IsCompletelyMetrizableSpace {x : ℝ // Irrational x} :=
    IsGδ.setOfPred_irrational.isCompletelyMetrizableSpace
  exact question_21 stronglyZeroDimensional_irrational hZ

end Answers

/-! ### Question 20 -/

section CompactSets

variable {X : Type*} [TopologicalSpace X]

/-- An open relation which orders every pair of different points in exactly one way. -/
structure IsOpenTournament (r : X → X → Prop) : Prop where
  isOpen : IsOpen {p : X × X | r p.1 p.2}
  asymm : ∀ {x y}, r x y → ¬ r y x
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

namespace IsOpenTournament

variable {r : X → X → Prop}

theorem swap (hr : IsOpenTournament r) : IsOpenTournament (fun x y => r y x) where
  isOpen := hr.isOpen.preimage continuous_swap
  asymm := fun h h' => hr.asymm h h'
  total := fun h => (hr.total h).symm

theorem irrefl (hr : IsOpenTournament r) (x : X) : ¬ r x x := fun h => hr.asymm h h

theorem ne (hr : IsOpenTournament r) {x y : X} (h : r x y) : x ≠ y := by
  rintro rfl
  exact hr.irrefl x h

theorem isOpen_gt (hr : IsOpenTournament r) (a : X) : IsOpen {t | r a t} :=
  hr.isOpen.preimage (by fun_prop : Continuous fun t : X => (a, t))

theorem isOpen_lt (hr : IsOpenTournament r) (a : X) : IsOpen {t | r t a} :=
  hr.isOpen.preimage (by fun_prop : Continuous fun t : X => (t, a))

/-- If `a` and `b` lie in the same clopen sets, then `a < b < c` implies `a < c`. -/
theorem trans_of_not_separated (hr : IsOpenTournament r) {a b c : X}
    (hab : ∀ C : Set X, IsClopen C → a ∈ C → b ∈ C) (h1 : r a b) (h2 : r b c) : r a c := by
  by_contra h3
  have hac : a ≠ c := by
    rintro rfl
    exact hr.asymm h1 h2
  have h4 : r c a := (hr.total hac).resolve_left h3
  -- the points which come before `b` and after `c`
  have hC : IsClopen {t | r t b ∧ r c t} := by
    refine ⟨⟨?_⟩, (hr.isOpen_lt b).inter (hr.isOpen_gt c)⟩
    have h5 : {t | r t b ∧ r c t}ᶜ = {t | r b t} ∪ {t | r t c} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or]
      constructor
      · rintro (h | h)
        · by_cases htb : t = b
          · exact Or.inr (htb ▸ h2)
          · exact Or.inl ((hr.total htb).resolve_left h)
        · by_cases htc : t = c
          · exact Or.inl (htc ▸ h2)
          · exact Or.inr ((hr.total htc).resolve_right h)
      · rintro (h | h)
        · exact Or.inl (hr.asymm h)
        · exact Or.inr (hr.asymm h)
    rw [h5]
    exact (hr.isOpen_gt b).union (hr.isOpen_lt c)
  exact hr.irrefl b (hab _ hC ⟨h1, h4⟩).1

end IsOpenTournament

section
attribute [local instance] TopologicalSpace.vietoris

/-- A continuous selection for the closed sets orders the pairs of points. -/
theorem isOpenTournament_of_selection [T2Space X] {f : Set X → X}
    (hf : IsSelection (closedFamily X) f) :
    IsOpenTournament (fun x y => x ≠ y ∧ f {x, y} = x) := by
  have hD : ∀ p : X × X, ({p.1, p.2} : Set X) ∈ closedFamily X := fun p =>
    ⟨⟨p.1, mem_insert _ _⟩, (Set.toFinite _).isClosed⟩
  have hc : Continuous fun p : X × X => f {p.1, p.2} := hf.1.comp_continuous continuous_pair hD
  refine ⟨?_, ?_, ?_⟩
  · have h : {p : X × X | p.1 ≠ p.2 ∧ f {p.1, p.2} = p.1} =
        {p : X × X | p.1 ≠ p.2} ∩ {p | f {p.1, p.2} ≠ p.2} := by
      ext p
      refine and_congr_right fun hp => ⟨fun h h' => hp (h.symm.trans h'), fun h => ?_⟩
      rcases hf.2 _ (hD p) with h' | h'
      · exact h'
      · exact absurd h' h
    rw [h]
    exact (isOpen_ne_fun continuous_fst continuous_snd).inter (isOpen_ne_fun hc continuous_snd)
  · rintro x y ⟨h1, h2⟩ ⟨-, h3⟩
    rw [pair_comm] at h3
    exact h1 (h2.symm.trans h3)
  · intro x y hxy
    rcases hf.2 _ (hD (x, y)) with h | h
    · exact Or.inl ⟨hxy, h⟩
    · refine Or.inr ⟨hxy.symm, ?_⟩
      rw [pair_comm]
      exact h

open Classical in
/-- On the subsets of three points `a`, `b`, `c` there is a continuous selection with
`a < b < c < a`. -/
theorem exists_cyclic_selection [T2Space X] {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ g, IsSelection {S | S ∈ closedFamily X ∧ S ⊆ {a, b, c}} g ∧
      g {a, b} = a ∧ g {b, c} = b ∧ g {c, a} = c := by
  let g : Set X → X := fun S =>
    if a ∈ S then (if b ∈ S then a else if c ∈ S then c else a) else if b ∈ S then b else c
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro S hS
    have hloc : ∀ x ∈ ({a, b, c} : Set X), ∀ᶠ T in 𝓝[{S | S ∈ closedFamily X ∧ S ⊆ {a, b, c}}] S,
        (x ∈ T ↔ x ∈ S) := by
      intro x _
      have hfin : (({a, b, c} : Set X) \ {x}).Finite := (Set.toFinite _).subset sdiff_subset
      by_cases hxS : x ∈ S
      · have h1 : ∀ᶠ T in 𝓝[{S | S ∈ closedFamily X ∧ S ⊆ {a, b, c}}] S,
            (T ∩ (({a, b, c} : Set X) \ {x})ᶜ).Nonempty :=
          mem_nhdsWithin_of_mem_nhds ((TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
            hfin.isClosed.isOpen_compl).mem_nhds ⟨x, hxS, fun h => h.2 rfl⟩)
        filter_upwards [h1, self_mem_nhdsWithin] with T ⟨y, hyT, hy⟩ hT
        have hyx : y = x := by
          by_contra h
          exact hy ⟨hT.2 hyT, h⟩
        exact ⟨fun _ => hxS, fun _ => hyx ▸ hyT⟩
      · have h1 : ∀ᶠ T in 𝓝[{S | S ∈ closedFamily X ∧ S ⊆ {a, b, c}}] S, T ⊆ {x}ᶜ :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.powerset_vietoris.mem_nhds
            fun y hy h => hxS (h ▸ hy))
        filter_upwards [h1] with T hT
        exact ⟨fun h => absurd rfl (hT h), fun h => absurd h hxS⟩
    have h : ∀ᶠ T in 𝓝[{S | S ∈ closedFamily X ∧ S ⊆ {a, b, c}}] S, g T = g S := by
      filter_upwards [hloc a (by simp), hloc b (by simp), hloc c (by simp)] with T h1 h2 h3
      simp only [g, h1, h2, h3]
    exact ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const h rfl
  · rintro S ⟨⟨⟨x, hx⟩, -⟩, hSZ⟩
    change (if a ∈ S then (if b ∈ S then a else if c ∈ S then c else a)
      else if b ∈ S then b else c) ∈ S
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
      simp only [ha, hb, hc, ite_true, ite_false]
    rcases hSZ hx with rfl | rfl | rfl
    · exact absurd hx ha
    · exact absurd hx hb
    · exact absurd hx hc
  · simp [g]
  · simp [g, hab, hca.symm]
  · simp [g, hab.symm, hbc]

end

/-- If the selections for compact sets extend, then the points of `X` are separated by clopen sets. -/
theorem totallySeparated_of_extend [T2Space X]
    (h : ∀ Z : Set X, IsCompact Z → Z.Nonempty → ClosedSelectionsExtend Z) :
    TotallySeparatedSpace X := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro a b hab
  by_contra hcon
  have hsep : ∀ C : Set X, IsClopen C → a ∈ C → b ∈ C := by
    intro C hC ha
    by_contra hb
    exact hcon ⟨C, hC, ha, hb⟩
  have hsep' : ∀ C : Set X, IsClopen C → b ∈ C → a ∈ C := by
    intro C hC hb
    by_contra ha
    exact hsep Cᶜ hC.compl ha hb
  by_cases h3 : ∃ c, c ≠ a ∧ c ≠ b
  · obtain ⟨c, hca, hcb⟩ := h3
    obtain ⟨g, hg, h1, h2, h3⟩ := exists_cyclic_selection hab hcb.symm hca
    obtain ⟨f, hf, hfg⟩ := h {a, b, c} (Set.toFinite _).isCompact ⟨a, mem_insert _ _⟩ g hg
    have hr := isOpenTournament_of_selection hf
    have hD : ∀ x y : X, ({x, y} : Set X) ∈ closedFamily X := fun x y =>
      ⟨⟨x, mem_insert _ _⟩, (Set.toFinite _).isClosed⟩
    have h4 := hr.trans_of_not_separated hsep (c := c)
      ⟨hab, (hfg _ (hD a b) (by simp [insert_subset_iff])).trans h1⟩
      ⟨hcb.symm, (hfg _ (hD b c) (by simp)).trans h2⟩
    exact hr.asymm h4 ⟨hca, (hfg _ (hD c a) (by simp [insert_subset_iff])).trans h3⟩
  · push Not at h3
    have h4 : ({a} : Set X) = {b}ᶜ := by
      ext x
      constructor
      · rintro rfl
        exact hab
      · intro hx
        by_contra hxa
        exact hx (h3 x hxa)
    exact hsep {a} ⟨isClosed_singleton, h4 ▸ isOpen_compl_singleton⟩ rfl |> fun h => hab h.symm

/-- **The countable family.** Let `Z` be a compact subset of a totally separated metric space with an
open tournament. There are countably many clopen sets such that for every `z ∈ Z` and every
`x ≠ z` one of them contains `x` and not `z`. -/
theorem exists_countable_clopens {X : Type*} [MetricSpace X] [TotallySeparatedSpace X]
    {r : X → X → Prop} (hr : IsOpenTournament r) {Z : Set X} (hZ : IsCompact Z) :
    ∃ C : ℕ → Set X, (∀ n, IsClopen (C n)) ∧ ∀ z ∈ Z, ∀ x, x ≠ z → ∃ n, x ∈ C n ∧ z ∉ C n := by
  -- one direction of the tournament, one distance
  have key : ∀ r : X → X → Prop, IsOpenTournament r → ∀ ε > 0, ∃ 𝒞 : Set (Set X), 𝒞.Countable ∧
      (∀ C ∈ 𝒞, IsClopen C) ∧ ∀ z ∈ Z, ∃ C ∈ 𝒞, z ∉ C ∧
        ∀ x, (∀ t, dist t z < ε → r t x) → x ∈ C := by
    intro r hr ε hε
    have h1 : ∀ z : X, ∃ C, IsClopen C ∧ ∃ N ∈ 𝓝 z, ∀ z' ∈ N, z' ∉ C ∧
        ∀ x, (∀ t, dist t z' < ε → r t x) → x ∈ C := by
      intro z
      by_cases hy : ∃ y, r z y ∧ dist y z < ε
      · obtain ⟨y, hzy, hyz⟩ := hy
        obtain ⟨S, hS, hyS, hzS⟩ :=
          totallySeparatedSpace_iff_exists_isClopen.1 ‹TotallySeparatedSpace X› (hr.ne hzy).symm
        have hC : IsClopen (S ∪ {t | r y t}) := by
          refine ⟨⟨?_⟩, hS.isOpen.union (hr.isOpen_gt y)⟩
          have h2 : (S ∪ {t | r y t})ᶜ = Sᶜ ∩ {t | r t y} := by
            ext t
            simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, mem_inter_iff]
            refine and_congr_right fun ht => ⟨fun h => ?_, fun h => hr.asymm h⟩
            exact (hr.total (fun h' => ht (h' ▸ hyS) : t ≠ y)).resolve_right h
          rw [h2]
          exact hS.compl.isOpen.inter (hr.isOpen_lt y)
        refine ⟨_, hC, Sᶜ ∩ {t | r t y} ∩ {t | dist y t < ε}, ?_, ?_⟩
        · refine ((hS.compl.isOpen.inter (hr.isOpen_lt y)).inter
            (isOpen_lt (continuous_const.dist continuous_id) continuous_const)).mem_nhds
            ⟨⟨hzS, hzy⟩, hyz⟩
        · rintro z' ⟨⟨h2, h3⟩, h4⟩
          exact ⟨fun h => h.elim h2 (hr.asymm h3), fun x hx => Or.inr (hx y h4)⟩
      · push Not at hy
        have hball : ∀ t, dist t z < ε → ¬ r z t := fun t ht h => absurd ht (not_lt.2 (hy t h))
        have hC : IsClopen {t | r z t} := by
          refine ⟨⟨?_⟩, hr.isOpen_gt z⟩
          have h2 : {t | r z t}ᶜ = {t | r t z} ∪ Metric.ball z ε := by
            ext t
            simp only [mem_compl_iff, mem_ofPred_eq, mem_union, Metric.mem_ball]
            constructor
            · intro h
              by_cases htz : t = z
              · exact Or.inr (by rw [htz, dist_self]; exact hε)
              · exact Or.inl ((hr.total htz).resolve_right h)
            · rintro (h | h)
              · exact hr.asymm h
              · exact hball t h
          rw [h2]
          exact (hr.isOpen_lt z).union Metric.isOpen_ball
        refine ⟨_, hC, Metric.ball z ε, Metric.ball_mem_nhds z hε, fun z' hz' => ?_⟩
        exact ⟨hball z' hz', fun x hx => hx z (dist_comm z' z ▸ hz')⟩
    choose C hC N hN hCN using h1
    obtain ⟨T, -, hT⟩ := hZ.elim_nhds_subcover N fun z _ => hN z
    refine ⟨C '' T, (T.finite_toSet.image C).countable, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact hC z
    · obtain ⟨z', hz', h⟩ := mem_iUnion₂.1 (hT hz)
      exact ⟨C z', mem_image_of_mem C hz', hCN z' z h⟩
  -- all distances and both directions
  choose 𝒞 h𝒞 h𝒞c h𝒞1 using fun n : ℕ => key r hr (1 / ((n : ℝ) + 1)) (by positivity)
  choose 𝒞' h𝒞' h𝒞c' h𝒞1' using fun n : ℕ => key _ hr.swap (1 / ((n : ℝ) + 1)) (by positivity)
  let 𝒟 : Set (Set X) := {∅} ∪ ((⋃ n, 𝒞 n) ∪ ⋃ n, 𝒞' n)
  have h𝒟 : 𝒟.Countable := (countable_singleton _).union
    ((countable_iUnion h𝒞).union (countable_iUnion h𝒞'))
  obtain ⟨C, hC⟩ := h𝒟.exists_eq_range ⟨∅, Or.inl rfl⟩
  have hmem : ∀ n, C n ∈ 𝒟 := fun n => hC ▸ mem_range_self n
  have hnear : ∀ s : X → X → Prop, IsOpenTournament s → ∀ z x, s z x → ∃ n : ℕ,
      ∀ t, dist t z < 1 / ((n : ℝ) + 1) → s t x := by
    intro s hs z x hzx
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((hs.isOpen_lt x).mem_nhds hzx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, fun t ht => h (Metric.mem_ball.2 (ht.trans hn))⟩
  refine ⟨C, fun n => ?_, fun z hz x hxz => ?_⟩
  · rcases hmem n with h | h | h
    · rw [mem_singleton_iff.1 h]
      exact isClopen_empty
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact h𝒞c k _ hk
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact h𝒞c' k _ hk
  · obtain ⟨D, hD, hxD, hzD⟩ : ∃ D ∈ 𝒟, x ∈ D ∧ z ∉ D := by
      rcases hr.total hxz.symm with h | h
      · obtain ⟨n, hn⟩ := hnear r hr z x h
        obtain ⟨D, hD, hzD, h2⟩ := h𝒞1 n z hz
        exact ⟨D, Or.inr (Or.inl (mem_iUnion.2 ⟨n, hD⟩)), h2 x hn, hzD⟩
      · obtain ⟨n, hn⟩ := hnear _ hr.swap z x h
        obtain ⟨D, hD, hzD, h2⟩ := h𝒞1' n z hz
        exact ⟨D, Or.inr (Or.inr (mem_iUnion.2 ⟨n, hD⟩)), h2 x hn, hzD⟩
    rw [hC] at hD
    obtain ⟨n, rfl⟩ := hD
    exact ⟨n, hxD, hzD⟩

/-- Compact subsets of a totally separated metrizable space with a selection are separated by a
sequence of locally constant maps. -/
theorem exists_separates_of_isCompact {X : Type*} [MetricSpace X] [TotallySeparatedSpace X]
    {r : X → X → Prop} (hr : IsOpenTournament r) {Z : Set X} (hZ : IsCompact Z) :
    ∃ p : ℕ → X → Prop, (∀ n, IsLocallyConstant (p n)) ∧ Separates p Z := by
  obtain ⟨C, hC, hsep⟩ := exists_countable_clopens hr hZ
  let p : ℕ → X → Prop := fun n x => x ∈ C n
  have hp : ∀ n, IsLocallyConstant (p n) := by
    intro n
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    by_cases hx : x ∈ C n
    · filter_upwards [(hC n).isOpen.mem_nhds hx] with y hy
      exact propext ⟨fun _ => hx, fun _ => hy⟩
    · filter_upwards [(hC n).compl.isOpen.mem_nhds hx] with y hy
      exact propext ⟨fun h => absurd h hy, fun h => absurd h hx⟩
  -- a decreasing sequence of nonempty compact sets has a common point
  have hcpt : ∀ x : X, ∀ F : Set X, IsClosed F → (∀ n, ∃ y ∈ Z, y ∈ F ∧ y ∈ cls p n x) →
      ∃ y ∈ Z, y ∈ F ∧ ∀ n, y ∈ cls p n x := by
    intro x F hF h
    have h1 := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => Z ∩ (F ∩ cls p n x))
      (fun n y hy => ⟨hy.1, hy.2.1, cls_anti n.le_succ x hy.2.2⟩)
      (fun n => by obtain ⟨y, h1, h2, h3⟩ := h n; exact ⟨y, h1, h2, h3⟩)
      (hZ.inter_right (hF.inter (isClopen_cls hp 0 x).isClosed))
      (fun n => hZ.isClosed.inter (hF.inter (isClopen_cls hp n x).isClosed))
    obtain ⟨y, hy⟩ := h1
    rw [mem_iInter] at hy
    exact ⟨y, (hy 0).1, (hy 0).2.1, fun n => (hy n).2.2⟩
  have hinj : ∀ z ∈ Z, ∀ x, (∀ n, z ∈ cls p n x) → x = z := by
    intro z hz x h
    by_contra hcon
    obtain ⟨n, hxn, hzn⟩ := hsep z hz x hcon
    exact hzn ((h (n + 1) n (Nat.lt_succ_self n)).mpr hxn)
  refine ⟨p, hp, ⟨fun z hz U hU => ?_, fun x hx => ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨y, hyZ, hyU, hy⟩ := hcpt z (interior U)ᶜ isOpen_interior.isClosed_compl fun n => by
      obtain ⟨y, h1, h2, h3⟩ := hcon n
      exact ⟨y, h1, fun h => h3 (interior_subset h), h2⟩
    exact hyU (hinj y hyZ z hy ▸ mem_interior_iff_mem_nhds.2 hU)
  · by_contra hcon
    push Not at hcon
    obtain ⟨y, hyZ, -, hy⟩ := hcpt x univ isClosed_univ fun n => by
      obtain ⟨y, h1, h2⟩ := hcon n
      exact ⟨y, h1, mem_univ y, h2⟩
    exact hx (hinj y hyZ x hy ▸ hyZ)

/-- **Question 20.** For a metrizable space the continuous selections for the nonempty closed subsets
of compact sets extend if and only if the space is totally separated and its nonempty closed sets have
a continuous selection. -/
theorem question_20 [Nonempty X] [MetrizableSpace X] :
    (∀ Z : Set X, IsCompact Z → Z.Nonempty → ClosedSelectionsExtend Z) ↔
      TotallySeparatedSpace X ∧ HasSelection (closedFamily X) := by
  let _ := metrizableSpaceMetric X
  constructor
  · intro h
    refine ⟨totallySeparated_of_extend h, ?_⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨f, hf, -⟩ := h {x} isCompact_singleton (singleton_nonempty x) (fun _ => x)
      ⟨by let _ := TopologicalSpace.vietoris X; exact continuousOn_const, fun S hS => by
        obtain ⟨y, hy⟩ := hS.1.1
        exact (hS.2 hy : y = x) ▸ hy⟩
    exact ⟨f, hf⟩
  · rintro ⟨_, hX⟩ Z hZ hne
    obtain ⟨f, hf⟩ := hX
    obtain ⟨p, hp, hsep⟩ := exists_separates_of_isCompact (isOpenTournament_of_selection hf) hZ
    exact extend ⟨f, hf⟩ hp hsep hne

end CompactSets

/-! ### A totally separated space with a monotone order that is not zero-dimensional -/

section Example

/-- The number of elements of `A` below `n`. Subsets of `ℕ` are written as maps to `Bool`. -/
def cnt (A : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt A n + if A n then 1 else 0

/-- The sum of `(-1) ^ a / 2 ^ i` over the elements `a < n` of `A`, where `i` is the number of elements of
`A` below `a`. -/
noncomputable def val (A : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => val A n + (if A n then (-1) ^ n else 0) * (1 / 2) ^ cnt A n

theorem cnt_val_congr {A B : ℕ → Bool} {n : ℕ} (h : ∀ k < n, A k = B k) :
    cnt A n = cnt B n ∧ val A n = val B n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => h k (hk.trans n.lt_succ_self)
    simp only [cnt, val, h1, h2, h n n.lt_succ_self, and_self]

theorem cnt_val_of_false {A : ℕ → Bool} {n m : ℕ} (hnm : n ≤ m) (h : ∀ k ≥ n, A k = false) :
    cnt A m = cnt A n ∧ val A m = val A n := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m hm ih => simp [cnt, val, h m hm, ih.1, ih.2]

theorem abs_val_sub_le (A : ℕ → Bool) {n m : ℕ} (hnm : n ≤ m) :
    |val A m - val A n| ≤ 2 * (1 / 2) ^ cnt A n - 2 * (1 / 2) ^ cnt A m := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    cases hA : A m with
    | false => simpa [cnt, val, hA] using ih
    | true =>
      have h1 : val A (m + 1) - val A n = (val A m - val A n) + (-1) ^ m * (1 / 2) ^ cnt A m := by
        simp only [val, hA, ite_true]
        ring
      have h2 : |((-1 : ℝ) ^ m * (1 / 2) ^ cnt A m)| = (1 / 2) ^ cnt A m := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
      have h3 : cnt A (m + 1) = cnt A m + 1 := by simp [cnt, hA]
      rw [h1, h3, pow_succ]
      refine (abs_add_le _ _).trans ?_
      rw [h2]
      linarith

/-- The function `φ` on the Cantor set. -/
theorem exists_phi (A : ℕ → Bool) : ∃ s, Tendsto (val A) atTop (𝓝 s) := by
  have h1 : Antitone fun n => 2 * (1 / 2 : ℝ) ^ cnt A n := antitone_nat_of_succ_le fun n => by
    have : cnt A n ≤ cnt A (n + 1) := Nat.le_add_right _ _
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
    linarith
  have h2 : CauchySeq fun n => 2 * (1 / 2 : ℝ) ^ cnt A n := by
    refine (tendsto_atTop_ciInf h1 ⟨0, ?_⟩).cauchySeq
    rintro _ ⟨n, rfl⟩
    positivity
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h2 ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  refine lt_of_le_of_lt (abs_val_sub_le A hn) (lt_of_le_of_lt ?_ h3)
  rw [abs_sub_comm]
  exact le_abs_self _

noncomputable def phi (A : ℕ → Bool) : ℝ := (exists_phi A).choose

theorem tendsto_phi (A : ℕ → Bool) : Tendsto (val A) atTop (𝓝 (phi A)) := (exists_phi A).choose_spec

theorem abs_phi_sub_le (A : ℕ → Bool) (n : ℕ) : |phi A - val A n| ≤ 2 * (1 / 2) ^ cnt A n := by
  refine le_of_tendsto ((tendsto_phi A).sub_const _).abs (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  have h1 := abs_val_sub_le A hm
  have h2 : (0 : ℝ) < 2 * (1 / 2) ^ cnt A m := by positivity
  linarith

theorem phi_of_false {A : ℕ → Bool} {n : ℕ} (h : ∀ k ≥ n, A k = false) : phi A = val A n :=
  tendsto_nhds_unique (tendsto_phi A) (tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨n, fun _ hm => (cnt_val_of_false hm h).2.symm⟩))

theorem exists_le_cnt {A : ℕ → Bool} (hA : ∀ N, ∃ k ≥ N, A k = true) (j : ℕ) : ∃ n, j ≤ cnt A n := by
  have hmono : Monotone (cnt A) := monotone_nat_of_le_succ fun n => Nat.le_add_right _ _
  induction j with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, hk, hkA⟩ := hA n
    refine ⟨k + 1, ?_⟩
    have h1 : cnt A (k + 1) = cnt A k + 1 := by simp [cnt, hkA]
    rw [h1]
    exact Nat.succ_le_succ (hn.trans (hmono hk))

theorem exists_small {A : ℕ → Bool} (hA : ∀ N, ∃ k ≥ N, A k = true) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, 4 * (1 / 2 : ℝ) ^ cnt A n < ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hn⟩ := exists_le_cnt hA j
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
  exact ⟨n, by linarith⟩

/-- The space: the graph of `φ`, a subspace of the product of the Cantor set and the real line. Up to an
affine change of the second coordinate this is Kuratowski's set. -/
abbrev Graph : Type := {x : (ℕ → Bool) × ℝ // x.2 = phi x.1}

/-- The point of the graph over `A`. -/
noncomputable def pt (A : ℕ → Bool) : Graph := ⟨(A, phi A), rfl⟩

theorem continuous_cnt_val (n : ℕ) : Continuous (fun A => cnt A n) ∧ Continuous (fun A => val A n) := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    have h1 : Continuous fun A : ℕ → Bool => if A n then 1 else 0 :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then 1 else 0)).comp
        (continuous_apply n)
    have h2 : Continuous fun A : ℕ → Bool => if A n then (-1 : ℝ) ^ n else 0 :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (-1 : ℝ) ^ n else 0)).comp
        (continuous_apply n)
    have h3 : Continuous fun A : ℕ → Bool => (1 / 2 : ℝ) ^ cnt A n :=
      (continuous_of_discreteTopology (f := fun j : ℕ => (1 / 2 : ℝ) ^ j)).comp ih.1
    exact ⟨ih.1.add h1, ih.2.add (h2.mul h3)⟩

/-- The graph of `φ` is a `Gδ` set, so it is completely metrizable. -/
theorem isGδ_graph : IsGδ {x : (ℕ → Bool) × ℝ | x.2 = phi x.1} := by
  classical
  let fin : Finset ℕ → ℕ → Bool := fun F k => decide (k ∈ F)
  have h : {x : (ℕ → Bool) × ℝ | x.2 = phi x.1} =
      (⋂ n, {x : (ℕ → Bool) × ℝ | |x.2 - val x.1 n| ≤ 2 * (1 / 2) ^ cnt x.1 n}) ∩
        ⋂ F : Finset ℕ, ({x | x.1 ≠ fin F} ∪ {x | x.2 = phi (fin F)}) := by
    ext ⟨A, s⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    constructor
    · rintro rfl
      refine ⟨abs_phi_sub_le A, fun F => ?_⟩
      by_cases hF : A = fin F
      · exact Or.inr (by rw [hF])
      · exact Or.inl hF
    · rintro ⟨h1, h2⟩
      by_cases hA : ∀ N, ∃ k ≥ N, A k = true
      · by_contra hne
        obtain ⟨n, hn⟩ := exists_small hA (abs_pos.2 (sub_ne_zero.2 hne))
        have h3 := h1 n
        have h4 := abs_phi_sub_le A n
        have h5 := abs_sub_le s (val A n) (phi A)
        rw [abs_sub_comm (val A n)] at h5
        linarith
      · push Not at hA
        obtain ⟨N, hN⟩ := hA
        have h3 : A = fin ((Finset.range N).filter fun k => A k = true) := by
          funext k
          by_cases hk : k < N
          · simp [fin, hk]
          · have h4 := hN k (not_lt.1 hk)
            simp only [fin, Finset.mem_filter, Finset.mem_range, hk, false_and, decide_false]
            simpa using h4
        rcases h2 ((Finset.range N).filter fun k => A k = true) with h4 | h4
        · exact absurd h3 h4
        · rw [h4, ← h3]
  rw [h]
  refine IsGδ.inter (IsClosed.isGδ (isClosed_iInter fun n => ?_)) (IsGδ.iInter fun F => ?_)
  · exact isClosed_le ((continuous_snd.sub ((continuous_cnt_val n).2.comp continuous_fst)).abs)
      (continuous_const.mul ((continuous_of_discreteTopology (f := fun j : ℕ => (1 / 2 : ℝ) ^ j)).comp
        ((continuous_cnt_val n).1.comp continuous_fst)))
  · exact ((isOpen_compl_singleton (x := fin F)).preimage continuous_fst).isGδ.union
      (isClosed_eq continuous_snd continuous_const).isGδ

/-- The `k`-th coordinate, with the order in which elements come before gaps. -/
def coord (k : ℕ) (x : Graph) : Bool := !(x.1.1 k)

theorem isLocallyConstant_coord (k : ℕ) : IsLocallyConstant (coord k) := by
  rw [IsLocallyConstant.iff_continuous]
  exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp
    ((continuous_apply k).comp (continuous_fst.comp continuous_subtype_val))

theorem mem_cls_coord {n : ℕ} {x y : Graph} : y ∈ cls coord n x ↔ ∀ k < n, y.1.1 k = x.1.1 k := by
  simp only [cls, coord, mem_ofPred_eq, Bool.not_inj_iff]

/-- Neighbourhoods in the graph. -/
theorem exists_nhds (x : Graph) {U : Set Graph} (hU : U ∈ 𝓝 x) : ∃ n, ∃ ε > 0,
    ∀ y : Graph, (∀ k < n, y.1.1 k = x.1.1 k) → |phi y.1.1 - phi x.1.1| < ε → y ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨V1, hV1, V2, hV2, hV12⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.1 hV1
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hO _ hxO
  obtain ⟨ε, hε, hε2⟩ := Metric.mem_nhds_iff.1 hV2
  refine ⟨I.sup id + 1, ε, hε, fun y hy1 hy2 => hVU (hV12 ⟨hOV (hIu fun k hk => ?_), hε2 ?_⟩)⟩
  · have h1 : k ≤ I.sup id := Finset.le_sup (f := id) hk
    rw [hy1 k (by omega)]
    exact (hu k hk).2
  · rw [Metric.mem_ball, Real.dist_eq, y.2, x.2]
    exact hy2

/-- At an infinite set the function `φ` is continuous. -/
theorem exists_cls_subset (x : Graph) (hx : ∀ N, ∃ k ≥ N, x.1.1 k = true) {U : Set Graph}
    (hU : U ∈ 𝓝 x) : ∃ n, cls coord n x ⊆ U := by
  obtain ⟨n, ε, hε, h⟩ := exists_nhds x hU
  obtain ⟨m, hm⟩ := exists_small hx hε
  refine ⟨max n m, fun y hy => ?_⟩
  rw [mem_cls_coord] at hy
  refine h y (fun k hk => hy k (lt_max_of_lt_left hk)) ?_
  obtain ⟨h1, h2⟩ := cnt_val_congr (n := m) fun k hk => hy k (lt_max_of_lt_right hk)
  have h3 := abs_phi_sub_le y.1.1 m
  have h4 := abs_phi_sub_le x.1.1 m
  rw [h1, h2] at h3
  rw [abs_sub_comm] at h4
  have h5 := abs_sub_le (phi y.1.1) (val x.1.1 m) (phi x.1.1)
  linarith

theorem Graph.ext' {x y : Graph} (h : ∀ k, x.1.1 k = y.1.1 k) : x = y := by
  have h1 : x.1.1 = y.1.1 := funext h
  exact Subtype.ext (Prod.ext h1 (by rw [x.2, y.2, h1]))

/-- The lexicographic order of the graph is monotone. -/
theorem exists_isMonotoneOrder_graph : ∃ o : LinearOrder Graph, @IsMonotoneOrder Graph _ o := by
  have hinj : Function.Injective fun x : Graph => toLex fun n => coord n x := by
    intro x y hxy
    refine Graph.ext' fun k => ?_
    have := congrFun (toLex.injective hxy) k
    simpa [coord] using this
  let o : LinearOrder Graph := LinearOrder.lift' (fun x => toLex fun n => coord n x) hinj
  have hlt : ∀ x y : Graph, o.lt x y ↔ ∃ n, (∀ k < n, coord k x = coord k y) ∧ coord n x < coord n y :=
    fun x y => Iff.rfl
  refine ⟨o, ⟨fun a => (isOpen_lex isLocallyConstant_coord a).1,
    fun a => (isOpen_lex isLocallyConstant_coord a).2, fun S hS hne => ?_⟩⟩
  obtain ⟨c, h1, h2⟩ := exists_lexInf coord hne
  let m : Graph := pt fun k => !(c k)
  have hmc : ∀ k, coord k m = c k := fun k => by simp [coord, m, pt]
  have hmS : m ∈ S := by
    by_cases hinf : ∀ N, ∃ k ≥ N, m.1.1 k = true
    · by_contra hcon
      obtain ⟨n, hn⟩ := exists_cls_subset m hinf (hS.isOpen_compl.mem_nhds hcon)
      obtain ⟨x, hx, hxc⟩ := h1 n
      exact hn (fun k hk => (hxc k hk).trans (hmc k).symm) hx
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hc : ∀ k ≥ N, c k = true := by
        intro k hk
        have := hN k hk
        simpa [m, pt] using this
      obtain ⟨x, hx, hxc⟩ := h1 N
      have hxm : x = m := by
        refine Graph.ext' fun k => ?_
        have h3 : coord k x = c k := by
          rcases h2 x hx with h | ⟨n, h3, h4⟩
          · exact h k
          · exfalso
            by_cases hnN : n < N
            · exact absurd (hxc n hnN) (ne_of_gt h4)
            · rw [hc n (not_lt.1 hnN)] at h4
              exact absurd h4 (not_lt.2 (Bool.le_true _))
        have := h3.trans (hmc k).symm
        simpa [coord] using this
      exact hxm ▸ hx
  refine ⟨m, hmS, fun y hy => ?_⟩
  rcases h2 y hy with h | ⟨n, h, h'⟩
  · have h3 : m = y := Graph.ext' fun k => by
      have := (hmc k).trans (h k).symm
      simpa [coord] using this
    rw [← h3]
    exact @le_refl Graph o.toPreorder m
  · exact @le_of_lt Graph o.toPreorder _ _
      ((hlt m y).2 ⟨n, fun k hk => (hmc k).trans (h k hk).symm, by rwa [hmc n]⟩)

instance totallySeparatedSpace_graph : TotallySeparatedSpace Graph := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  have h : ∃ k, coord k x ≠ coord k y := by
    by_contra hcon
    push Not at hcon
    exact hxy (Graph.ext' fun k => by simpa [coord] using hcon k)
  obtain ⟨k, hk⟩ := h
  exact ⟨{z | coord k z = coord k x}, (isLocallyConstant_coord k).isClopen_fiber _, rfl,
    fun h => hk (Eq.symm h)⟩

/-! #### The graph is not zero-dimensional -/

/-- The set `q ∪ {n}`. -/
def ins (q : ℕ → Bool) (n : ℕ) : ℕ → Bool := fun k => if k = n then true else q k

theorem ins_facts {q : ℕ → Bool} {N n : ℕ} (hq : ∀ k ≥ N, q k = false) (hn : N ≤ n) :
    (∀ k ≥ n + 1, ins q n k = false) ∧ (∀ k < n, ins q n k = q k) ∧
      cnt (ins q n) (n + 1) = cnt q N + 1 ∧
      val (ins q n) (n + 1) = val q N + (-1) ^ n * (1 / 2) ^ cnt q N := by
  have h1 : ∀ k < n, ins q n k = q k := fun k hk => by simp [ins, hk.ne]
  obtain ⟨h2, h3⟩ := cnt_val_congr h1
  obtain ⟨h4, h5⟩ := cnt_val_of_false hn hq
  have h6 : ins q n n = true := by simp [ins]
  refine ⟨fun k hk => ?_, h1, ?_, ?_⟩
  · have hkn : k ≠ n := by omega
    simp only [ins, hkn, ite_false]
    exact hq k (by omega)
  · simp [cnt, h6, h2, h4]
  · simp only [val, h6, h2, h3, h4, h5, ite_true]

/-- Every finite set `q` below `N` can be continued by even or odd numbers so that `φ` comes close to one
end of its range. -/
theorem exists_extreme (q : ℕ → Bool) (N : ℕ) (σ : ℕ) (hσ : σ < 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ → Bool, (∀ k < N, A k = q k) ∧
      |phi A - (val q N + (-1) ^ σ * (2 * (1 / 2) ^ cnt q N))| < δ := by
  let A : ℕ → Bool := fun k => if k < N then q k else decide (k % 2 = σ)
  have hA1 : ∀ k < N, A k = q k := fun k hk => by simp [A, hk]
  have hA2 : ∀ k ≥ N, A k = decide (k % 2 = σ) := fun k hk => by simp [A, not_lt.2 hk]
  have hinf : ∀ M, ∃ k ≥ M, A k = true := fun M =>
    ⟨2 * (M + N) + σ, by omega, by rw [hA2 _ (by omega)]; exact decide_eq_true (by omega)⟩
  obtain ⟨h1, h2⟩ := cnt_val_congr hA1
  have h3 : ∀ m ≥ N, val A m = val q N + (-1) ^ σ * (2 * (1 / 2) ^ cnt q N - 2 * (1 / 2) ^ cnt A m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [h1, h2]; ring
    | succ m hm ih =>
      by_cases hmσ : m % 2 = σ
      · have h4 : A m = true := by rw [hA2 m hm]; exact decide_eq_true hmσ
        have h5 : (-1 : ℝ) ^ m = (-1) ^ σ := by
          rw [← hmσ]
          exact neg_one_pow_eq_pow_mod_two m
        simp only [val, cnt, h4, ite_true, h5, ih, pow_succ]
        ring
      · have h4 : A m = false := by rw [hA2 m hm]; exact decide_eq_false hmσ
        simp [val, cnt, h4, ih]
  obtain ⟨n, hn⟩ := exists_small hinf hδ
  have hmono : Monotone (cnt A) := monotone_nat_of_le_succ fun n => Nat.le_add_right _ _
  refine ⟨A, hA1, ?_⟩
  have h4 := abs_phi_sub_le A (max n N)
  rw [h3 _ (le_max_right _ _)] at h4
  have h5 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hmono (le_max_left n N))
  have h6 : (0 : ℝ) < (1 / 2) ^ cnt A (max n N) := by positivity
  have h7 : |((-1 : ℝ) ^ σ * (2 * (1 / 2) ^ cnt A (max n N)))| = 2 * (1 / 2) ^ cnt A (max n N) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
  have h8 := abs_sub_le (phi A) (val q N + (-1) ^ σ * (2 * (1 / 2) ^ cnt q N -
    2 * (1 / 2) ^ cnt A (max n N))) (val q N + (-1) ^ σ * (2 * (1 / 2) ^ cnt q N))
  have h9 : val q N + (-1) ^ σ * (2 * (1 / 2) ^ cnt q N - 2 * (1 / 2) ^ cnt A (max n N)) -
      (val q N + (-1) ^ σ * (2 * (1 / 2) ^ cnt q N)) =
        -((-1) ^ σ * (2 * (1 / 2) ^ cnt A (max n N))) := by ring
  rw [h9, abs_neg, h7] at h8
  linarith

/-- The finite set `q` below `N` is split by `W`: near the lower end of the range of `φ` all points over
continuations of `q` lie in `W`, near the upper end none does. -/
def Split (W : Set Graph) (q : ℕ → Bool) (N : ℕ) : Prop :=
  (∀ k ≥ N, q k = false) ∧ ∃ δ > 0, ∀ x : Graph, (∀ k < N, x.1.1 k = q k) →
    (phi x.1.1 ≤ val q N - 2 * (1 / 2) ^ cnt q N + δ → x ∈ W) ∧
      (val q N + 2 * (1 / 2) ^ cnt q N - δ ≤ phi x.1.1 → x ∉ W)

/-- The step when the point over `q` lies in `W`. The first half of the splitting is not needed. -/
theorem split_of_mem {W : Set Graph} (hW : IsOpen W) {q : ℕ → Bool} {N : ℕ}
    (hq : ∀ k ≥ N, q k = false) (hqW : pt q ∈ W) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : Graph, (∀ k < N, x.1.1 k = q k) →
      val q N + 2 * (1 / 2) ^ cnt q N - δ ≤ phi x.1.1 → x ∉ W) :
    ∃ n ≥ N, Split W (ins q n) (n + 1) := by
  obtain ⟨M, ε, hε, hM⟩ := exists_nhds (pt q) (hW.mem_nhds hqW)
  refine ⟨2 * max N M, by omega, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ins_facts hq (by omega : N ≤ 2 * max N M)
  rw [Even.neg_one_pow ⟨max N M, by ring⟩, one_mul] at h4
  refine ⟨h1, min δ (ε / 2), by positivity, fun x hx => ?_⟩
  have hx1 : ∀ k < 2 * max N M, x.1.1 k = q k := fun k hk =>
    (hx k (by omega)).trans (h2 k hk)
  have h5 := abs_phi_sub_le x.1.1 (2 * max N M + 1)
  obtain ⟨h6, h7⟩ := cnt_val_congr hx
  rw [h6, h7, h3, h4, pow_succ] at h5
  rw [h3, h4, pow_succ]
  have h8 := abs_le.1 h5
  have h9 : min δ (ε / 2) ≤ δ := min_le_left _ _
  have h10 : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
  constructor
  · intro h11
    refine hM x (fun k hk => hx1 k (by omega)) ?_
    change |phi x.1.1 - phi q| < ε
    rw [phi_of_false hq, abs_lt]
    constructor <;> linarith [h8.1]
  · intro h11
    exact h x (fun k hk => hx1 k (by omega)) (by linarith)

/-- The step when the point over `q` does not lie in `W`. -/
theorem split_of_notMem {W : Set Graph} (hW : IsClosed W) {q : ℕ → Bool} {N : ℕ}
    (hq : ∀ k ≥ N, q k = false) (hqW : pt q ∉ W) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : Graph, (∀ k < N, x.1.1 k = q k) →
      phi x.1.1 ≤ val q N - 2 * (1 / 2) ^ cnt q N + δ → x ∈ W) :
    ∃ n ≥ N, Split W (ins q n) (n + 1) := by
  obtain ⟨M, ε, hε, hM⟩ := exists_nhds (pt q) (hW.isOpen_compl.mem_nhds hqW)
  refine ⟨2 * max N M + 1, by omega, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ins_facts hq (by omega : N ≤ 2 * max N M + 1)
  rw [Odd.neg_one_pow ⟨max N M, rfl⟩] at h4
  refine ⟨h1, min δ (ε / 2), by positivity, fun x hx => ?_⟩
  have hx1 : ∀ k < 2 * max N M + 1, x.1.1 k = q k := fun k hk =>
    (hx k (by omega)).trans (h2 k hk)
  have h5 := abs_phi_sub_le x.1.1 (2 * max N M + 1 + 1)
  obtain ⟨h6, h7⟩ := cnt_val_congr hx
  rw [h6, h7, h3, h4, pow_succ] at h5
  rw [h3, h4, pow_succ]
  have h8 := abs_le.1 h5
  have h9 : min δ (ε / 2) ≤ δ := min_le_left _ _
  have h10 : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
  constructor
  · intro h11
    exact h x (fun k hk => hx1 k (by omega)) (by linarith)
  · intro h11
    refine hM x (fun k hk => hx1 k (by omega)) ?_
    change |phi x.1.1 - phi q| < ε
    rw [phi_of_false hq, abs_lt]
    constructor <;> linarith [h8.2]

/-- No clopen set splits a finite set. -/
theorem not_split {W : Set Graph} (hW : IsClopen W) (q : ℕ → Bool) (N : ℕ) : ¬ Split W q N := by
  intro h0
  have hstep : ∀ s : {s : (ℕ → Bool) × ℕ // Split W s.1 s.2},
      ∃ n ≥ s.1.2, Split W (ins s.1.1 n) (n + 1) := by
    rintro ⟨⟨q, N⟩, hq, δ, hδ, h⟩
    by_cases hqW : pt q ∈ W
    · exact split_of_mem hW.isOpen hq hqW hδ fun x hx => (h x hx).2
    · exact split_of_notMem hW.isClosed hq hqW hδ fun x hx => (h x hx).1
  choose n hn hns using hstep
  let s : ℕ → {s : (ℕ → Bool) × ℕ // Split W s.1 s.2} := fun j =>
    Nat.rec ⟨(q, N), h0⟩ (fun _ s => ⟨(ins s.1.1 (n s), n s + 1), hns s⟩) j
  have hs : ∀ j, s (j + 1) = ⟨(ins (s j).1.1 (n (s j)), n (s j) + 1), hns (s j)⟩ := fun j => rfl
  have hN : ∀ j, (s j).1.2 ≤ n (s j) := fun j => hn (s j)
  have hNlt : ∀ j, (s j).1.2 < (s (j + 1)).1.2 := fun j => by
    rw [hs j]
    exact Nat.lt_succ_of_le (hN j)
  have hmono : StrictMono fun j => (s j).1.2 := strictMono_nat_of_lt_succ hNlt
  have hagree1 : ∀ j, ∀ k < (s j).1.2, (s (j + 1)).1.1 k = (s j).1.1 k := by
    intro j k hk
    rw [hs j]
    have : k ≠ n (s j) := by have := hN j; omega
    simp [ins, this]
  have hagree : ∀ i j, i ≤ j → ∀ k < (s i).1.2, (s j).1.1 k = (s i).1.1 k := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun k _ => rfl
    | succ j hj ih =>
      exact fun k hk => (hagree1 j k (hk.trans_le (hmono.monotone hj))).trans (ih k hk)
  -- the limit
  let A : ℕ → Bool := fun k => (s (k + 1)).1.1 k
  have hlt : ∀ k, k < (s (k + 1)).1.2 := fun k => (Nat.lt_succ_self k).trans_le (hmono.id_le (k + 1))
  have hA : ∀ j, ∀ k < (s j).1.2, A k = (s j).1.1 k := by
    intro j k hk
    rcases le_total j (k + 1) with h | h
    · exact hagree j (k + 1) h k hk
    · exact (hagree (k + 1) j h k (hlt k)).symm
  have hinf : ∀ M, ∃ k ≥ M, (pt A).1.1 k = true := by
    intro M
    refine ⟨n (s M), (hmono.id_le M).trans (hN M), ?_⟩
    change A (n (s M)) = true
    have h1 : n (s M) < (s (M + 1)).1.2 := by rw [hs M]; exact Nat.lt_succ_self _
    rw [hA (M + 1) _ h1, hs M]
    simp [ins]
  by_cases hAW : pt A ∈ W
  · obtain ⟨j, hj⟩ := exists_cls_subset (pt A) hinf (hW.isOpen.mem_nhds hAW)
    obtain ⟨-, δ, hδ, h⟩ := (s j).2
    obtain ⟨B, hB1, hB2⟩ := exists_extreme (s j).1.1 (s j).1.2 0 (by norm_num) hδ
    refine (h (pt B) hB1).2 ?_ (hj (mem_cls_coord.2 fun k hk => ?_))
    · have := (abs_lt.1 hB2).1
      change _ ≤ phi B
      rw [pow_zero, one_mul] at this
      linarith
    · have h1 : k < (s j).1.2 := lt_of_lt_of_le hk (hmono.id_le j)
      exact (hB1 k h1).trans (hA j k h1).symm
  · obtain ⟨j, hj⟩ := exists_cls_subset (pt A) hinf (hW.isClosed.isOpen_compl.mem_nhds hAW)
    obtain ⟨-, δ, hδ, h⟩ := (s j).2
    obtain ⟨B, hB1, hB2⟩ := exists_extreme (s j).1.1 (s j).1.2 1 (by norm_num) hδ
    refine hj (mem_cls_coord.2 fun k hk => ?_) ((h (pt B) hB1).1 ?_)
    · have h1 : k < (s j).1.2 := lt_of_lt_of_le hk (hmono.id_le j)
      exact (hB1 k h1).trans (hA j k h1).symm
    · have := (abs_lt.1 hB2).2
      change phi B ≤ _
      rw [pow_one] at this
      linarith

/-- The empty set has no small clopen neighbourhoods in the graph. -/
theorem not_zeroDimensionalSpace_graph : ¬ ZeroDimensionalSpace Graph := by
  intro h
  let e : ℕ → Bool := fun _ => false
  have he : ∀ k ≥ 0, e k = false := fun _ _ => rfl
  have hphi : Continuous fun x : Graph => phi x.1.1 := by
    have h1 : (fun x : Graph => phi x.1.1) = fun x => x.1.2 := funext fun x => x.2.symm
    rw [h1]
    exact continuous_snd.comp continuous_subtype_val
  have hU : {x : Graph | phi x.1.1 < 1} ∈ 𝓝 (pt e) := by
    refine (isOpen_lt hphi continuous_const).mem_nhds ?_
    change phi e < 1
    rw [phi_of_false he]
    exact zero_lt_one
  obtain ⟨W, ⟨hW, heW⟩, hWU⟩ := (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.1 h (pt e)).mem_iff.1 hU
  obtain ⟨n, -, hn⟩ := split_of_mem hW.isOpen he heW one_pos fun x _ hx hxW => by
    have h1 : phi x.1.1 < 1 := hWU hxW
    simp only [val, cnt, pow_zero] at hx
    linarith
  exact not_split hW _ _ hn

/-- **The example.** There is a separable completely metrizable space which is totally separated and has a
monotone selection for its nonempty closed sets, but is not zero-dimensional. -/
theorem exists_not_zeroDimensional : ∃ (X : Type) (_ : TopologicalSpace X), PolishSpace X ∧
    TotallySeparatedSpace X ∧ (∃ f, IsMonotoneSelection (closedFamily X) f) ∧
      ¬ ZeroDimensionalSpace X := by
  have h1 : IsCompletelyMetrizableSpace Bool := inferInstance
  have h2 : IsCompletelyMetrizableSpace (ℕ → Bool) := inferInstance
  have h3 : IsCompletelyMetrizableSpace ((ℕ → Bool) × ℝ) := inferInstance
  have h4 : SeparableSpace ((ℕ → Bool) × ℝ) := inferInstance
  have h5 : PolishSpace ((ℕ → Bool) × ℝ) := inferInstance
  refine ⟨Graph, inferInstance, isGδ_graph.polishSpace, inferInstance, ?_,
    not_zeroDimensionalSpace_graph⟩
  obtain ⟨o, ho⟩ := exists_isMonotoneOrder_graph
  have : Nonempty Graph := ⟨pt fun _ => false⟩
  obtain ⟨f, hf⟩ := @IsMonotoneOrder.exists_least Graph _ o _ ho
  exact ⟨f, @IsMonotoneOrder.isMonotoneSelection Graph _ o ho f hf⟩

end Example

end ClosedSets

#print axioms ClosedSets.question_20
#print axioms ClosedSets.question_21
#print axioms ClosedSets.question_22
#print axioms ClosedSets.question_23
#print axioms ClosedSets.exists_not_zeroDimensional
