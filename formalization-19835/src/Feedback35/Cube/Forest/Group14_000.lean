import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p112_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLuLLuLLuvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p113_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLvLuvLLuLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p114_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p115_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p116_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLuLLuLLuvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p117_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLvLuvLLuLLuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p118_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p119_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
