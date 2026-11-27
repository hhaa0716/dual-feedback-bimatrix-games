import Feedback.Cube.DAGProgramSpecs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Feedback.Cube.DAG.Programs

def A : Program (endpointA) where
  code := dagCode% "v 2 0|c 43 25|c 1 1|v 0 0|c 7 8|- 3 4|p 5 0|+ 2 6|c 7 20|c 11 10|- 3 9|p 10 0|* 8 11|- 7 12|m 1 13|v 1 0|* 14 15|+ 0 16|c 2 1|* 18 14|- 17 19|c 1 2|* 20 21"
  result := 22
  correct := by rfl

def B : Program (endpointB) where
  code := dagCode% "v 2 0|c 43 25|c 1 1|v 0 0|c 7 8|- 3 4|p 5 0|+ 2 6|c 7 20|c 11 10|- 3 9|p 10 0|* 8 11|- 7 12|m 1 13|v 1 0|* 14 15|- 0 16|c 1 2|* 17 18"
  result := 19
  correct := by rfl

def cap : Program (Gain.varianceCapE u) where
  code := dagCode% "c 2 3|v 1 0|c 1 4|- 1 2|p 3 0|* 0 4|c 4 1|- 6 1|p 7 0|* 5 8"
  result := 9
  correct := by rfl

end Feedback.Cube.DAG.Programs
