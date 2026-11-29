import OccDiscrete35
import OccPhysicalFinish

namespace Feedback.OccActual35
/-- Every actual failed run is in the restricted slow-coordinate box after
the explicitly counted warm-up, through the last physical endpoint. -/
theorem occupancy : Update35.Occupancy := occupancy_of_excess discrete_excess

#print axioms occupancy
end Feedback.OccActual35
