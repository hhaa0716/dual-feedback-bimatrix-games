import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p304_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLzvLLLzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p305_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuvLLvzLLLuvLLvzuLLLzuLLzLLvLzuvLLuLLuvzLLzLLzuLLvLzLLvLLvzuvLLuLLzLLzuvzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p306_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLzLLzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p307_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuvLLvzLLLuvLLvzuLLzLLzuLLvLzLLvLzuvLLuLLzLLzuvzLLLuvLLLzvzLLvLLvzuuv"
  ok := by rw [← fastPass_eq]; native_decide

def p308_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p309_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLvLzLLLuvLLvzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p310_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p311_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLLuvLLvzLLLuvLLvzuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
