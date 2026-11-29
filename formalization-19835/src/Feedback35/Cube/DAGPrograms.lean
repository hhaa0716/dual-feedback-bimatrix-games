import Feedback35.Cube.DAGBin0
import Feedback35.Cube.DAGBin1
import Feedback35.Cube.DAGBin2
import Feedback35.Cube.DAGBin3
import Feedback35.Cube.DAGBin4
import Feedback35.Cube.DAGBin5
import Feedback35.Cube.DAGEndpoints
import Feedback35.Cube.DAGFallback
import Feedback35.Cube.DAGBase0
import Feedback35.Cube.DAGBase1
import Feedback35.Cube.DAGBase2
import Feedback35.Cube.DAGBase3

namespace Feedback.Cube.New35.DAG.Programs

def base : (va : Fin 4) → (i : Fin 3) → Program (baseExpr va i)
  | 0, 0 => base_0_0
  | 0, 1 => base_0_1
  | 0, 2 => base_0_2
  | 1, 0 => base_1_0
  | 1, 1 => base_1_1
  | 1, 2 => base_1_2
  | 2, 0 => base_2_0
  | 2, 1 => base_2_1
  | 2, 2 => base_2_2
  | 3, 0 => base_3_0
  | 3, 1 => base_3_1
  | 3, 2 => base_3_2

def gain : (va : Fin 4) → (i : Fin 6) → Program (gainExpr va i)
  | 0, 0 => gain_0_0
  | 0, 1 => gain_0_1
  | 0, 2 => gain_0_2
  | 0, 3 => gain_0_3
  | 0, 4 => gain_0_4
  | 0, 5 => gain_0_5
  | 1, 0 => gain_1_0
  | 1, 1 => gain_1_1
  | 1, 2 => gain_1_2
  | 1, 3 => gain_1_3
  | 1, 4 => gain_1_4
  | 1, 5 => gain_1_5
  | 2, 0 => gain_2_0
  | 2, 1 => gain_2_1
  | 2, 2 => gain_2_2
  | 2, 3 => gain_2_3
  | 2, 4 => gain_2_4
  | 2, 5 => gain_2_5
  | 3, 0 => gain_3_0
  | 3, 1 => gain_3_1
  | 3, 2 => gain_3_2
  | 3, 3 => gain_3_3
  | 3, 4 => gain_3_4
  | 3, 5 => gain_3_5


end Feedback.Cube.New35.DAG.Programs
