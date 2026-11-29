import NativeForest.Shape
import Feedback35.Cube.ForestInterface

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p008_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuv"
  ok := by native_decide

def p009_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by native_decide

def p010_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuv"
  ok := by native_decide

def p011_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by native_decide

def p012_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuv"
  ok := by native_decide

def p013_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by native_decide

def p014_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuv"
  ok := by native_decide

def p015_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by native_decide

end Feedback.Cube.New35.Forest
