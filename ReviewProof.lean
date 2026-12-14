import Literal
import Controlled

namespace Independent

theorem real_endpoint : unrestricted := by
  intro _ _ hn hd p hp
  exact GradingGap.polynomial_five hn hd p hp

theorem rational_endpoint : attained
    (9382566679625894988601727508489965298031/4703721385552194481955471263168955961494 : ℚ) :=
  (frozen_matches _).mp Race.bound

#print axioms real_endpoint
#print axioms rational_endpoint

end Independent
