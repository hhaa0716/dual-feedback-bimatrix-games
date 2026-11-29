import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p048_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuvLLvuLLuLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p049_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuvLLuLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p050_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p051_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p052_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuvLLvuLLvLuLLuvLLuLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p053_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLvLuvLLuLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p054_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p055_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
