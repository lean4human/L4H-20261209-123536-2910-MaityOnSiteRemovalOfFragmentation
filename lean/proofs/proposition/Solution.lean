-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.SpinChains.MaitySimilarity

open scoped Matrix
open D5.S3.Quantum.SpinChains.MaitySimilarity

private theorem maityGNonunitary : Gᴴ * G ≠ 1 := by
  intro hUnitary
  have hAdjoint : Gᴴ = GInv := calc
    Gᴴ = Gᴴ * (G * GInv) := by rw [g_inverse.1, mul_one]
    _ = GInv := by rw [← mul_assoc, hUnitary, one_mul]
  have hEntry := congrArg (fun A : MaitySiteMatrix => A 1 0) hAdjoint
  change star (((1 : ℚ) : ℂ)) = (((0 : ℚ) : ℂ)) at hEntry
  norm_num at hEntry

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨h, G, GInv, g_inverse.1, g_inverse.2, maityGNonunitary, ?_⟩
  -- Introduce the transformed bond from the target's let before the length and its bound.
  intro h' L hL
  obtain ⟨_, _, hBonds, hCard, _, hSectors, hRank, hFull, _⟩ := result (L := L) hL
  obtain ⟨P, hOrthogonal⟩ := hSectors
  let patterns : Fin (2 ^ L) ≃ (Fin L → Bool) := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hBonds
  · refine ⟨fun i => (P (patterns i)).val, fun i => (P (patterns i)).property, ?_⟩
    intro i j hij
    exact hOrthogonal (fun heq => hij (patterns.injective heq))
  · exact hRank
  · exact hFull
