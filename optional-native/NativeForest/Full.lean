import NativeForest.Group00
import NativeForest.Group01
import NativeForest.Group02
import NativeForest.Group03
import NativeForest.Group04
import NativeForest.Group05
import NativeForest.Group06
import NativeForest.Group07
import NativeForest.Group08
import NativeForest.Group09
import NativeForest.Group10
import NativeForest.Group11
import NativeForest.Group12
import NativeForest.Group13
import NativeForest.Group14
import NativeForest.Group15
import NativeForest.Group16

namespace Feedback.Cube.NativeForest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def verified : (br : CubeCover.Branch) → Piece br (CubeCover.roots br)
  | .b0 => (.merge .v (.merge .v (.merge .u (.merge .u (.merge .v (.merge .u (.merge .v (.merge .z (.merge .u (.merge .u p000 p001) p002) p003) (.merge .u p004 p005)) p006) (.merge .u p007 p008)) p009) p010) p011) p012)
  | .b1 => p013
  | .b2 => (.merge .v (.merge .v p014 (.merge .u (.merge .u (.merge .u p015 (.merge .v (.merge .u p016 p017) p018)) p019) p020)) p021)
  | .b3 => (.merge .v (.merge .v (.merge .u (.merge .z (.merge .u (.merge .v p022 (.merge .u p023 (.merge .z (.merge .u p024 (.merge .z (.merge .v (.merge .u p025 (.merge .z p026 (.merge .v p027 p028))) p029) (.merge .v (.merge .u p030 (.merge .v p031 (.merge .u (.merge .z (.merge .u p032 (.merge .v p033 (.merge .z (.merge .u (.merge .v (.merge .z p034 p035) p036) (.merge .v (.merge .z (.merge .u p037 p038) (.merge .u (.merge .v p039 (.merge .z (.merge .v (.merge .u p040 p041) p042) p043)) (.merge .v (.merge .z p044 p045) (.merge .z (.merge .v (.merge .u (.merge .z p046 (.merge .v p047 p048)) p049) p050) (.merge .u p051 (.merge .v p052 p053)))))) p054)) p055))) p056) (.merge .z (.merge .v p057 (.merge .u (.merge .z (.merge .u (.merge .v (.merge .z p058 (.merge .u (.merge .z p059 (.merge .v p060 p061)) p062)) p063) p064) (.merge .u p065 p066)) p067)) p068)))) p069))) p070))) (.merge .z (.merge .u (.merge .v p071 (.merge .z p072 (.merge .u p073 p074))) p075) (.merge .u (.merge .v p076 (.merge .u (.merge .v p077 (.merge .u p078 p079)) p080)) p081))) p082) p083) (.merge .u (.merge .z (.merge .u (.merge .u p084 (.merge .v (.merge .z (.merge .u (.merge .z p085 p086) (.merge .z (.merge .v p087 (.merge .u (.merge .z p088 p089) p090)) (.merge .v p091 p092))) (.merge .u p093 p094)) p095)) (.merge .u (.merge .z (.merge .v (.merge .z p096 (.merge .u p097 p098)) p099) (.merge .v (.merge .u (.merge .v p100 p101) (.merge .z p102 p103)) (.merge .u p104 p105))) (.merge .z p106 (.merge .v p107 (.merge .u (.merge .z (.merge .v (.merge .u p108 p109) p110) p111) p112))))) (.merge .u p113 (.merge .u (.merge .z (.merge .v (.merge .u p114 (.merge .u p115 p116)) p117) p118) (.merge .z (.merge .v p119 p120) p121)))) p122)) (.merge .u (.merge .u p123 p124) p125))
  | .b4 => (.merge .v (.merge .v p126 p127) (.merge .z (.merge .u p128 p129) p130))

theorem full_cube (p : CubeCover.Point) (hp : CubeCover.InsideCube p) :
    finalObjective p.z p.u p.v ≤ -1/1000000 := whole verified p hp

end Feedback.Cube.NativeForest

#print axioms Feedback.Cube.NativeForest.full_cube
