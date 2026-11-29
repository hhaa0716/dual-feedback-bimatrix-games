import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p040_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p041_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p042_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p043_0000 : Piece .b0 ⟨⟨549755813888, 687194767360⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p044_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p045_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p046_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p047_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
