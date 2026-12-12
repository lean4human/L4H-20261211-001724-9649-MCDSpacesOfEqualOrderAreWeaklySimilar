-- trureturing-ref: 0af74ea226fea981c85ace7f359bb25456b68058
import Target
import D5.S3.Combinatorics.Geometry.Ultrametric.MCDWeakSimilarity

open D5.S3.Combinatorics.Geometry
open D5.S3.Combinatorics.Geometry.Ultrametric.MCDWeakSimilarity in
private theorem weak_iff (X Y : Type) [MetricSpace X] [MetricSpace Y] :
    _root_.WeaklySimilar X Y ↔ Ultrametric.MCDWeakSimilarity.WeaklySimilar X Y := by
  classical
  constructor
  · rintro ⟨Φ, hΦ⟩
    let hasPair (r : ℝ) := ∃ p : X × X, dist (Φ p.1) (Φ p.2) = r
    let f (r : ℝ) := if h : hasPair r then
      dist (Classical.choose h).1 (Classical.choose h).2 else 0
    have hf (x y : X) : dist x y = f (dist (Φ x) (Φ y)) := by
      let r := dist (Φ x) (Φ y)
      have h : hasPair r := ⟨(x, y), rfl⟩
      dsimp only [f]
      rw [dite_eq_left h]
      have hp := Classical.choose_spec h
      rcases lt_trichotomy (dist x y) (dist (Classical.choose h).1 (Classical.choose h).2)
        with hl | he | hg
      · exact (lt_irrefl r ((hΦ _ _ _ _).mp hl |>.trans_le (le_of_eq hp))).elim
      · exact he
      · exact ((not_lt_of_ge (le_of_eq hp.symm)) ((hΦ _ _ _ _).mp hg)).elim
    refine ⟨Φ, f, ?_, hf⟩
    rintro a ⟨u, v, rfl⟩ b ⟨w, z, rfl⟩ hab
    have hh := (hΦ (Φ.symm u) (Φ.symm v) (Φ.symm w) (Φ.symm z)).mpr (by simpa using hab)
    simpa only [hf (Φ.symm u) (Φ.symm v), hf (Φ.symm w) (Φ.symm z),
      Equiv.apply_symm_apply] using hh
  · rintro ⟨Φ, f, hf, hdist⟩
    refine ⟨Φ, fun x y x' y' => ?_⟩
    rw [hdist x y, hdist x' y']
    have hxy : dist (Φ x) (Φ y) ∈ distances Y := ⟨_, _, rfl⟩
    have hxy' : dist (Φ x') (Φ y') ∈ distances Y := ⟨_, _, rfl⟩
    exact hf.lt_iff_lt hxy hxy'

private theorem center_eq (X : Type) [MetricSpace X] :
    centerOfDistances X = DovgosheyRovenskaCentralEdges.center X := by
  ext r
  simp only [centerOfDistances, DovgosheyRovenskaCentralEdges.center, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => forall_congr' fun x => exists_congr fun y => by rw [dist_comm]

theorem wishpool_solution : wishpool_target_prop := by
  intro X _ _ _ _ Y _ _ _ _ hX
  unfold IsMCD at hX ⊢
  rw [center_eq X] at hX
  rw [center_eq Y, weak_iff]
  let h := Ultrametric.MCDWeakSimilarity.result
  constructor
  · rintro ⟨hY, hYX⟩
    exact h.1 (by simpa only [Nat.card_eq_fintype_card] using hX)
      (by simpa only [Nat.card_eq_fintype_card] using hY)
      (by simpa only [Nat.card_eq_fintype_card] using hYX.symm)
  · intro hXY
    have hc := h.2.1 hXY
    obtain ⟨Φ, _, _, _⟩ := hXY
    have hYX := (Fintype.card_congr Φ).symm
    refine ⟨?_, hYX⟩
    rw [hYX, hX]
    simp only [Set.ncard_def, hc]
