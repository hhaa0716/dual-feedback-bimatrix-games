import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p064_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨274877906944, 1305670057984⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLuLLuLLLuvuvuLLLuuLLuLLvLLvuuvLLvLLvuLLLzvLLLuLzvuuLLLuvLLuLLLzuvuLLzLLzuLLvLzLLvLzuvLLvLLvuLLuzLLLzvLzLLLuLzvLzuvuuvuvLLvLLvuLLuLLLzuvLLuLLzLuvuvLLvLLvuLLuLLuvLLuuvuLLvLzLLvLzuLLuLLuvLzLLuLLuvLLvzuvLLvLzLLvLzuLLuLLuvLLvzLLuLzuvuLLvLLLzvuLLuzLLzLLzvLLzLLzvuLLuzvLLzLuLLzLuvLLvzLLvLLvuLLuzvuLLvLLvuLLuzLLvLzLLvLzuvLLzLuLLuvuuvLLLuvLLvuLLuLvLLvuvLLuLLuvuuvuLLuLvLLvLLvuLLuvuLLuLLvLLvuuvLLzLLuLzvLLuLzLLLzuLLuzvuLLuLLzLLvLzuuvLLzLLvLzuLzLLzLLzuLLuzvLLvLzLLvLzuLLuzLLuLzLLuLzuLLuzvuLLvLzLLvLzuLLuLvLLvzLLuLvLLvzuuvuLLuLvLLLzuLLuvuLLvLLvuLLLvuvLLzLvLLzLvuLLvLLvuvuuvuLLuLvLLLvuLLuvuLLvLLuLvuLLvLLvuvLLuLvLLuLLuvuLLvLLvuvuuvLLuLzLLuLzvLLvzLLvLzLLuLzvLLvzuLLuLzLLzvLLuLzLLzvuvLLzLLvuLzLLvLzLLzuvLLzLLzvLLvuvuLLvLLvuLLvLLvuvLLvLLvuLLvLuvuvLLzLLzuLLzLuvLLuLLuvuLLvLuLLuuvLLuLLuvLLvuvuLLvLLvuLLuvLLuLvuLLvLuLLuuvuLLuLLvvLLuLvuLLvLLvuvLLvLLvuLLvLLvuvuLLvLuLLvLLvuvLLuLLuvuuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p065_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLuLvuLLvLLvuvLLuLLuvLLvLLvuLLuvuLLuLLuvvuLLvLLvuLLuvvLLvLLvuLLLvuvLLvLLvuLLuLvvuLLvLLvuLLuvvLLvLLvuLLvLLvuvLLvLuLLuvuLLvLLvuLLuvvuLLuLvLLvuLLuvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p066_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLvLLvuvLLuLLuvuLLvLLvuuLLvLuLLuvLLuLvuLLvLLvuLLuuvLLvLLvuLLuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p067_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLvuLLvLLvuvLLvLuLLvLuvuLLvLLvuLLuvvLLuLvLLvuLLuLLuvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p068_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨274877906944, 1305670057984⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuvLLuLLLvuvuLLLuuLLLuuvLLuLLLvuuLLvLLvuLLLuvLLLuvuuvuvLLLvuLLvLLLuvuvLLuLLvLLuuvuLLuLLuvLLuLLuvuLLzLLzvLLzLLzvuLLvLLvuuvLLvLLvuLLvLLvuvLLuLLuvuuvuLLLuvLLuLLLvuvuLLuLLLvuuvLLvLLvuLLvLLzLvuvLLLzvLLLuLzvuLLuLzLvLLuLzLLuvuvuLLvLLuLvuLLuLLuvLLuLLuvuuvuLLvLLuLLuvuLLvLLvuLLLvuvLLvLLuLvuLLvLLvuvuuvLLLzvLLvLzuLLvLLvuLLvLuuvLLvLLvuLLvLLvuvuLLuLLuvLLuLLuvuLLuLLuvLLvuuvLLvLuLLvLuvLLuLLuvuLLvLuLLuuvuLLuLvLLuLvuLLvLLvuvLLvLLvuLLvLLvuvuLLvLLvuLLvLLvuvLLuLLvLuvuuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p069_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLuLvuLLvLLvuvLLuLLuvLLvLLvuLLuvuLLvLLvuvuLLvLvLLvLvuvLLvLLvuLLvLLvuvLLvLLvuLLvLLvuvuLLvLLvuLLuvvLLvLLvuLLvLLvuvLLvLLvuLLvLLvuvuLLvLLvuLLuvvuLLuLvLLuLvuLLvLLvuvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p070_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLvLLvuvLLuLLuvuLLvLLvuuLLvLuLLuvLLuLvuLLLuvLLvuLLvLuuvLLvLLvuLLuLuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p071_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLvuLLuLvLLvuvLLvLuLLvLuvuLLuLvLLuuLLvLuvvLLuLLuvLLvuLLvLLvuvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
