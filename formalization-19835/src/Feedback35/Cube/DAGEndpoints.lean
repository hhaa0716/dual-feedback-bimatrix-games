import Feedback35.Cube.DAGProgramSpecs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Feedback.Cube.New35.DAG.Programs

def A : Program endpointA where
  code := dagCode% "v 2 0|c 43 25|c 1 1|c 47 50|v 0 0|c 7 8|- 4 5|p 6 0|* 3 7|+ 2 8|c 6 25|c 53 50|- 4 11|p 12 0|* 10 13|- 9 14|m 1 15|v 1 0|* 16 17|+ 0 18|c 2 1|* 20 16|- 19 21|c 1 2|* 22 23"
  result := 24
  correct := by rfl

def B : Program endpointB where
  code := dagCode% "v 2 0|c 43 25|c 1 1|c 47 50|v 0 0|c 7 8|- 4 5|p 6 0|* 3 7|+ 2 8|c 6 25|c 53 50|- 4 11|p 12 0|* 10 13|- 9 14|m 1 15|v 1 0|* 16 17|- 0 18|c 1 2|* 19 20"
  result := 21
  correct := by rfl

def cap : Program (Gain.varianceCapE u) where
  code := dagCode% "c 2 3|v 1 0|c 1 4|- 1 2|p 3 0|* 0 4|c 4 1|- 6 1|p 7 0|* 5 8"
  result := 9
  correct := by rfl

end Feedback.Cube.New35.DAG.Programs
