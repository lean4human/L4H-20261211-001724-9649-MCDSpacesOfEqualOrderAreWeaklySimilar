import Mathlib

-- Center of distances (note.tex, Section 1):
-- C(X) = {t ≥ 0 : for every x ∈ X there is y ∈ X with d(x,y) = t}.
def centerOfDistances (X : Type) [MetricSpace X] : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ x : X, ∃ y : X, dist x y = t}

-- MCD (note.tex, Section 6): a finite ultrametric space with |X| = 2^{|C(X)|-1}.
def IsMCD (X : Type) [MetricSpace X] [Fintype X] : Prop :=
  Fintype.card X = 2 ^ ((centerOfDistances X).ncard - 1)

-- Weak similarity X → Y: a bijection Φ together with a strictly increasing map of
-- distance sets f with d(Φx,Φy) = f(d(x,y)); equivalently a bijection that
-- preserves the strict order of distances between pairs.
def WeaklySimilar (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ Φ : X ≃ Y, ∀ x y x' y' : X,
    dist x y < dist x' y' ↔ dist (Φ x) (Φ y) < dist (Φ x') (Φ y')

-- Section 6 consequence (Conjecture 4.2 of Dovgoshey--Rovenska, arXiv:2603.25850):
-- for an MCD space X and a finite ultrametric space Y, Y is MCD with |Y| = |X|
-- iff X and Y are weakly similar.
def wishpool_target_prop : Prop :=
  ∀ (X : Type) [MetricSpace X] [Fintype X] [IsUltrametricDist X] [Nonempty X]
    (Y : Type) [MetricSpace Y] [Fintype Y] [IsUltrametricDist Y] [Nonempty Y],
    IsMCD X →
      ((IsMCD Y ∧ Fintype.card Y = Fintype.card X) ↔ WeaklySimilar X Y)
