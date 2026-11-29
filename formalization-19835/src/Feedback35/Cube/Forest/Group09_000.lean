import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p072_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p073_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p074_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p075_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p076_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p077_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p078_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p079_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
