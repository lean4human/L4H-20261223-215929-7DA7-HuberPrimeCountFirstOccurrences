import Target
import HuberTable

open HB

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have h := listed_all n hn
  simp only [listed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨lo,hi⟩,v⟩,t⟩ := h
  refine ⟨_,t,Or.inl ⟨start n,lo,rfl,?_,?_⟩⟩
  · exact (valid_spec (valid_all _ lo hi)).1.trans v
  intro j hj lt eq
  obtain ⟨e,l⟩ := valid_spec (valid_all j hj (by omega))
  rw [← e,eq] at l
  omega
