import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p144_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLuLLvLuLLuvLLuLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p145_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLvLLvuvLLuLLuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p146_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p147_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p148_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLuLLvLuLLvLLvuvLLuLLuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p149_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLvLLvuvLLuLLuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p150_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p151_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
