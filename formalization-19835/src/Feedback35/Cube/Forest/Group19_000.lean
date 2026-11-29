import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p152_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLuuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p153_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p154_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p155_0000 : Piece .b2 ⟨⟨962072674304, 996432412672⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p156_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLuuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p157_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p158_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p159_0000 : Piece .b2 ⟨⟨996432412672, 1030792151040⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
