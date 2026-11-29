import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p136_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLLvuLLuvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p137_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p138_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLvvLLuLLuvLLvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p139_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p140_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLvLLvuLLuvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p141_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p142_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuvLLvvLLuLLuvLLvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p143_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
