import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p288_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨274877906944, 1305670057984⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p289_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLuLzLLvLzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p290_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLLzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p291_0000 : Piece .b4 ⟨⟨3229815406592, 3813930958848⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLvLzuLLLuvLLvzLLuLLLzuvLLvzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p292_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨274877906944, 1305670057984⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p293_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p294_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLu"
  ok := by rw [← fastPass_eq]; native_decide

def p295_0000 : Piece .b4 ⟨⟨3813930958848, 4398046511104⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLzLLzuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
