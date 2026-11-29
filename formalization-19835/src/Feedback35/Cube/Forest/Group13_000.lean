import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p104_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p105_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p106_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p107_0000 : Piece .b1 ⟨⟨893353197568, 927712935936⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p108_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLLuvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p109_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p110_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p111_0000 : Piece .b1 ⟨⟨927712935936, 962072674304⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
