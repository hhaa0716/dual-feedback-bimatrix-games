import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p216_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzvLLzLvuLLzLuLLuvLLuLvuzLLvLLvuLLvLLvuzvLLLvzLLzuLLuLvLLvuzLLvLuLLvLuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p217_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvLuzLLvLLvzvLLuLLuzLLzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p218_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLuLLuvLLvLuLLuvzLLuLvLLuLvzu"
  ok := by rw [← fastPass_eq]; native_decide

def p219_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzvLLzLLzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p220_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLvzLLzuLLzLuvLLvLLzLvzLLvLLzLvzuLLzLLzuvzLLzLLzuLLuvLLvLLzLvzLLLvzuLLzLLzuvzuLLuLvLLuLvzLLvLLuLvzuvLLzLuLLuvLLLvzLLzuLLzLuvzLLuLvLLzLLzuLLzvzuLLvLLuLvzLLvLLvzuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p221_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzvLLLvzuLLvLLvuvLLzLLzuLLzLLzuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p222_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLzLLzvLLzLvuzLLuLLvLLvuzvLLuLLvLLvuzLLuLLuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p223_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLuvLLzLLzvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
