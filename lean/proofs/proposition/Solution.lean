-- trureturing-ref: 3ce4a1dcbf904044db85d3f5f13d9a0ae92f5871
import Target
import D5.S1.Dynamics.Shadowing.PowersTwoReturnDistances

open D5.S1.Dynamics.Shadowing
open scoped PiCountable

/-- Allowing empty exterior words does not impose an extra gluing condition. -/
private theorem returnQuasiFiniteType_of_positiveWords (D : Set ℤ)
    (h : MeddaughStephens53.quasiFiniteType (returnDistanceSubshift D)) :
    ReturnQuasiFiniteType D := by
  obtain ⟨M, hMpos, hM⟩ := h
  refine ⟨M, ?_⟩
  intro n hn u v hu hv
  rintro ⟨w, hw, hwLang, huw, hwv⟩
  by_cases huEmpty : u = []
  · subst u
    exact ⟨w, hw, hwLang, by simpa using hwv⟩
  by_cases hvEmpty : v = []
  · subst v
    exact ⟨w, hw, hwLang, by simpa using huw⟩
  have hwNonempty : w ≠ [] := by
    rintro rfl
    simp at hw
    omega
  have huwNonempty : u ++ w ≠ [] :=
    fun hnil => huEmpty (List.append_eq_nil_iff.mp hnil).1
  have hwvNonempty : w ++ v ≠ [] :=
    fun hnil => hvEmpty (List.append_eq_nil_iff.mp hnil).2
  obtain ⟨z, hz, hzLang, huzv⟩ :=
    hM n hn u v ⟨huEmpty, hu⟩ ⟨hvEmpty, hv⟩
      ⟨w, hw, ⟨hwNonempty, hwLang⟩, ⟨huwNonempty, huw⟩, ⟨hwvNonempty, hwv⟩⟩
  exact ⟨z, hz, hzLang.2, huzv.2⟩

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨hne, _, _, htwo, hnotQFT⟩ := powers_two_return_distance_example
  refine ⟨ReturnBit, inferInstance, inferInstance, returnDistanceSubshift powersTwoDistances,
    ?_, htwo, fun h => hnotQFT (returnQuasiFiniteType_of_positiveWords _ h)⟩
  obtain ⟨x⟩ := hne
  exact ⟨x.1, x.2⟩
