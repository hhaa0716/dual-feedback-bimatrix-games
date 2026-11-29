import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p120_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p121_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p122_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p123_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p124_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p125_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p126_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p127_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
