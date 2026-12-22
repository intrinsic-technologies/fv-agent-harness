import Harness.Proofs.ServiceObservableCalendarSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar

structure Logical (r : KernelRun) (t : Nat) : Prop where
  at1000 : ExecutesSite r t 0x1000
  at1002 : ExecutesSite r t 0x1002
  at100b : ExecutesSite r t 0x100b
  at101a : ExecutesSite r t 0x101a
  at101e : ExecutesSite r t 0x101e
  at1038 : ExecutesSite r t 0x1038
  at1047 : ExecutesSite r t 0x1047
  at1051 : ExecutesSite r t 0x1051
  at1058 : ExecutesSite r t 0x1058
  at105a : ExecutesSite r t 0x105a
  at105f : ExecutesSite r t 0x105f
  at1072 : ExecutesSite r t 0x1072
  at1084 : ExecutesSite r t 0x1084
  at1089 : ExecutesSite r t 0x1089
  at109f : ExecutesSite r t 0x109f
  at10cf : ExecutesSite r t 0x10cf
  at1118 : ExecutesSite r t 0x1118
  at1136 : ExecutesSite r t 0x1136
  at1148 : ExecutesSite r t 0x1148
  at1162 : ExecutesSite r t 0x1162
  at116e : ExecutesSite r t 0x116e
  at1174 : ExecutesSite r t 0x1174
  at1177 : ExecutesSite r t 0x1177
  at11a2 : ExecutesSite r t 0x11a2
  at11ba : ExecutesSite r t 0x11ba
  at11ce : ExecutesSite r t 0x11ce
  at11ec : ExecutesSite r t 0x11ec
  at1200 : ExecutesSite r t 0x1200

structure Control (r : KernelRun) (t : Nat) : Prop where
  at1005 : ExecutesSite r t 0x1005
  at100e : ExecutesSite r t 0x100e
  at1027 : ExecutesSite r t 0x1027
  at1087 : ExecutesSite r t 0x1087
  at1091 : ExecutesSite r t 0x1091
  at1093 : ExecutesSite r t 0x1093
  at10ba : ExecutesSite r t 0x10ba
  at10be : ExecutesSite r t 0x10be
  at10cb : ExecutesSite r t 0x10cb
  at10cd : ExecutesSite r t 0x10cd
  at10f1 : ExecutesSite r t 0x10f1
  at110c : ExecutesSite r t 0x110c
  at1123 : ExecutesSite r t 0x1123
  at1144 : ExecutesSite r t 0x1144
  at1160 : ExecutesSite r t 0x1160
  at1165 : ExecutesSite r t 0x1165
  at1171 : ExecutesSite r t 0x1171
  at1187 : ExecutesSite r t 0x1187
  at1189 : ExecutesSite r t 0x1189

structure Memory (r : KernelRun) (t : Nat) : Prop where
  at1014 : ExecutesSite r t 0x1014
  at1074 : ExecutesSite r t 0x1074
  at112c : ExecutesSite r t 0x112c
  at1168 : ExecutesSite r t 0x1168
  at1196 : ExecutesSite r t 0x1196
  at1199 : ExecutesSite r t 0x1199
  at11b6 : ExecutesSite r t 0x11b6
  at11d6 : ExecutesSite r t 0x11d6
  at120b : ExecutesSite r t 0x120b
  at1210 : ExecutesSite r t 0x1210
  at1212 : ExecutesSite r t 0x1212

structure Move (r : KernelRun) (t : Nat) : Prop where
  at1017 : ExecutesSite r t 0x1017
  at102d : ExecutesSite r t 0x102d
  at102f : ExecutesSite r t 0x102f
  at103c : ExecutesSite r t 0x103c
  at103f : ExecutesSite r t 0x103f
  at1044 : ExecutesSite r t 0x1044
  at1062 : ExecutesSite r t 0x1062
  at1077 : ExecutesSite r t 0x1077
  at107c : ExecutesSite r t 0x107c
  at1081 : ExecutesSite r t 0x1081
  at109c : ExecutesSite r t 0x109c
  at10a7 : ExecutesSite r t 0x10a7
  at10c0 : ExecutesSite r t 0x10c0
  at10e1 : ExecutesSite r t 0x10e1
  at10f7 : ExecutesSite r t 0x10f7
  at1128 : ExecutesSite r t 0x1128
  at114b : ExecutesSite r t 0x114b
  at1152 : ExecutesSite r t 0x1152
  at1159 : ExecutesSite r t 0x1159
  at1179 : ExecutesSite r t 0x1179
  at1182 : ExecutesSite r t 0x1182
  at118b : ExecutesSite r t 0x118b
  at119f : ExecutesSite r t 0x119f
  at11a6 : ExecutesSite r t 0x11a6
  at11b3 : ExecutesSite r t 0x11b3
  at11be : ExecutesSite r t 0x11be
  at11c8 : ExecutesSite r t 0x11c8
  at11d1 : ExecutesSite r t 0x11d1
  at11d9 : ExecutesSite r t 0x11d9
  at11e3 : ExecutesSite r t 0x11e3
  at11e9 : ExecutesSite r t 0x11e9
  at11f0 : ExecutesSite r t 0x11f0
  at11fa : ExecutesSite r t 0x11fa
  at1219 : ExecutesSite r t 0x1219

structure Arithmetic (r : KernelRun) (t : Nat) : Prop where
  at1020 : ExecutesSite r t 0x1020
  at1055 : ExecutesSite r t 0x1055
  at105c : ExecutesSite r t 0x105c
  at106a : ExecutesSite r t 0x106a
  at106d : ExecutesSite r t 0x106d
  at106f : ExecutesSite r t 0x106f
  at108c : ExecutesSite r t 0x108c
  at10ad : ExecutesSite r t 0x10ad
  at10b0 : ExecutesSite r t 0x10b0
  at10b3 : ExecutesSite r t 0x10b3
  at10c6 : ExecutesSite r t 0x10c6
  at10da : ExecutesSite r t 0x10da
  at10dd : ExecutesSite r t 0x10dd
  at10ee : ExecutesSite r t 0x10ee
  at10f3 : ExecutesSite r t 0x10f3
  at1100 : ExecutesSite r t 0x1100
  at1103 : ExecutesSite r t 0x1103
  at1108 : ExecutesSite r t 0x1108
  at110a : ExecutesSite r t 0x110a
  at1120 : ExecutesSite r t 0x1120
  at1141 : ExecutesSite r t 0x1141
  at115c : ExecutesSite r t 0x115c
  at117c : ExecutesSite r t 0x117c
  at117f : ExecutesSite r t 0x117f
  at1185 : ExecutesSite r t 0x1185
  at1190 : ExecutesSite r t 0x1190
  at119c : ExecutesSite r t 0x119c
  at11d4 : ExecutesSite r t 0x11d4
  at1209 : ExecutesSite r t 0x1209
  at120e : ExecutesSite r t 0x120e

structure Product (r : KernelRun) (t : Nat) : Prop where
  at1034 : ExecutesSite r t 0x1034
  at104a : ExecutesSite r t 0x104a
  at1095 : ExecutesSite r t 0x1095
  at10a3 : ExecutesSite r t 0x10a3
  at10d3 : ExecutesSite r t 0x10d3
  at1111 : ExecutesSite r t 0x1111
  at111c : ExecutesSite r t 0x111c
  at112f : ExecutesSite r t 0x112f
  at113a : ExecutesSite r t 0x113a
  at11b0 : ExecutesSite r t 0x11b0
  at11cb : ExecutesSite r t 0x11cb
  at11e6 : ExecutesSite r t 0x11e6
  at11fd : ExecutesSite r t 0x11fd
  at1203 : ExecutesSite r t 0x1203
  at1206 : ExecutesSite r t 0x1206

structure Carry (r : KernelRun) (t : Nat) : Prop where
  at10e7 : ExecutesSite r t 0x10e7
  at10fd : ExecutesSite r t 0x10fd

structure Stack (r : KernelRun) (t : Nat) : Prop where
  at1127 : ExecutesSite r t 0x1127
  at112b : ExecutesSite r t 0x112b
  at121c : ExecutesSite r t 0x121c
  at121d : ExecutesSite r t 0x121d
  at121e : ExecutesSite r t 0x121e

theorem range {r : KernelRun} {t : Nat}
    (logical : Logical r t)
    (control : Control r t)
    (memory : Memory r t)
    (move : Move r t)
    (arithmetic : Arithmetic r t)
    (product : Product r t)
    (carry : Carry r t)
    (stack : Stack r t) :
    SiteRange r t 0x1000 0x121f :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1002) logical.at1000 (by decide +kernel))
    (SiteRange.one (b := 0x1005) logical.at1002 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x100b) control.at1005 (by decide +kernel))
    (SiteRange.one (b := 0x100e) logical.at100b (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1014) control.at100e (by decide +kernel))
    (SiteRange.one (b := 0x1017) memory.at1014 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x101a) move.at1017 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x101e) logical.at101a (by decide +kernel))
    (SiteRange.one (b := 0x1020) logical.at101e (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1027) arithmetic.at1020 (by decide +kernel))
    (SiteRange.one (b := 0x102d) control.at1027 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x102f) move.at102d (by decide +kernel))
    (SiteRange.one (b := 0x1034) move.at102f (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1038) product.at1034 (by decide +kernel))
    (SiteRange.one (b := 0x103c) logical.at1038 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x103f) move.at103c (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1044) move.at103f (by decide +kernel))
    (SiteRange.one (b := 0x1047) move.at1044 (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x104a) logical.at1047 (by decide +kernel))
    (SiteRange.one (b := 0x1051) product.at104a (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1055) logical.at1051 (by decide +kernel))
    (SiteRange.one (b := 0x1058) arithmetic.at1055 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x105a) logical.at1058 (by decide +kernel))
    (SiteRange.one (b := 0x105c) logical.at105a (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x105f) arithmetic.at105c (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1062) logical.at105f (by decide +kernel))
    (SiteRange.one (b := 0x106a) move.at1062 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x106d) arithmetic.at106a (by decide +kernel))
    (SiteRange.one (b := 0x106f) arithmetic.at106d (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1072) arithmetic.at106f (by decide +kernel))
    (SiteRange.one (b := 0x1074) logical.at1072 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1077) memory.at1074 (by decide +kernel))
    (SiteRange.one (b := 0x107c) move.at1077 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1081) move.at107c (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1084) move.at1081 (by decide +kernel))
    (SiteRange.one (b := 0x1087) logical.at1084 (by decide +kernel))))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1089) control.at1087 (by decide +kernel))
    (SiteRange.one (b := 0x108c) logical.at1089 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1091) arithmetic.at108c (by decide +kernel))
    (SiteRange.one (b := 0x1093) control.at1091 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1095) control.at1093 (by decide +kernel))
    (SiteRange.one (b := 0x109c) product.at1095 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x109f) move.at109c (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x10a3) logical.at109f (by decide +kernel))
    (SiteRange.one (b := 0x10a7) product.at10a3 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x10ad) move.at10a7 (by decide +kernel))
    (SiteRange.one (b := 0x10b0) arithmetic.at10ad (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x10b3) arithmetic.at10b0 (by decide +kernel))
    (SiteRange.one (b := 0x10ba) arithmetic.at10b3 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x10be) control.at10ba (by decide +kernel))
    (SiteRange.one (b := 0x10c0) control.at10be (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x10c6) move.at10c0 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x10cb) arithmetic.at10c6 (by decide +kernel))
    (SiteRange.one (b := 0x10cd) control.at10cb (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x10cf) control.at10cd (by decide +kernel))
    (SiteRange.one (b := 0x10d3) logical.at10cf (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x10da) product.at10d3 (by decide +kernel))
    (SiteRange.one (b := 0x10dd) arithmetic.at10da (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x10e1) arithmetic.at10dd (by decide +kernel))
    (SiteRange.one (b := 0x10e7) move.at10e1 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x10ee) carry.at10e7 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x10f1) arithmetic.at10ee (by decide +kernel))
    (SiteRange.one (b := 0x10f3) control.at10f1 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x10f7) arithmetic.at10f3 (by decide +kernel))
    (SiteRange.one (b := 0x10fd) move.at10f7 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1100) carry.at10fd (by decide +kernel))
    (SiteRange.one (b := 0x1103) arithmetic.at1100 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1108) arithmetic.at1103 (by decide +kernel))
    (SiteRange.one (b := 0x110a) arithmetic.at1108 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x110c) arithmetic.at110a (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1111) control.at110c (by decide +kernel))
    (SiteRange.one (b := 0x1118) product.at1111 (by decide +kernel)))))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x111c) logical.at1118 (by decide +kernel))
    (SiteRange.one (b := 0x1120) product.at111c (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1123) arithmetic.at1120 (by decide +kernel))
    (SiteRange.one (b := 0x1127) control.at1123 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1128) stack.at1127 (by decide +kernel))
    (SiteRange.one (b := 0x112b) move.at1128 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x112c) stack.at112b (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x112f) memory.at112c (by decide +kernel))
    (SiteRange.one (b := 0x1136) product.at112f (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x113a) logical.at1136 (by decide +kernel))
    (SiteRange.one (b := 0x1141) product.at113a (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1144) arithmetic.at1141 (by decide +kernel))
    (SiteRange.one (b := 0x1148) control.at1144 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x114b) logical.at1148 (by decide +kernel))
    (SiteRange.one (b := 0x1152) move.at114b (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1159) move.at1152 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x115c) move.at1159 (by decide +kernel))
    (SiteRange.one (b := 0x1160) arithmetic.at115c (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1162) control.at1160 (by decide +kernel))
    (SiteRange.one (b := 0x1165) logical.at1162 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1168) control.at1165 (by decide +kernel))
    (SiteRange.one (b := 0x116e) memory.at1168 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1171) logical.at116e (by decide +kernel))
    (SiteRange.one (b := 0x1174) control.at1171 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1177) logical.at1174 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1179) logical.at1177 (by decide +kernel))
    (SiteRange.one (b := 0x117c) move.at1179 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x117f) arithmetic.at117c (by decide +kernel))
    (SiteRange.one (b := 0x1182) arithmetic.at117f (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1185) move.at1182 (by decide +kernel))
    (SiteRange.one (b := 0x1187) arithmetic.at1185 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1189) control.at1187 (by decide +kernel))
    (SiteRange.one (b := 0x118b) control.at1189 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1190) move.at118b (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1196) arithmetic.at1190 (by decide +kernel))
    (SiteRange.one (b := 0x1199) memory.at1196 (by decide +kernel))))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x119c) memory.at1199 (by decide +kernel))
    (SiteRange.one (b := 0x119f) arithmetic.at119c (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x11a2) move.at119f (by decide +kernel))
    (SiteRange.one (b := 0x11a6) logical.at11a2 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x11b0) move.at11a6 (by decide +kernel))
    (SiteRange.one (b := 0x11b3) product.at11b0 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x11b6) move.at11b3 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x11ba) memory.at11b6 (by decide +kernel))
    (SiteRange.one (b := 0x11be) logical.at11ba (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x11c8) move.at11be (by decide +kernel))
    (SiteRange.one (b := 0x11cb) move.at11c8 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x11ce) product.at11cb (by decide +kernel))
    (SiteRange.one (b := 0x11d1) logical.at11ce (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x11d4) move.at11d1 (by decide +kernel))
    (SiteRange.one (b := 0x11d6) arithmetic.at11d4 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x11d9) memory.at11d6 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x11e3) move.at11d9 (by decide +kernel))
    (SiteRange.one (b := 0x11e6) move.at11e3 (by decide +kernel)))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x11e9) product.at11e6 (by decide +kernel))
    (SiteRange.one (b := 0x11ec) move.at11e9 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x11f0) logical.at11ec (by decide +kernel))
    (SiteRange.one (b := 0x11fa) move.at11f0 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x11fd) move.at11fa (by decide +kernel))
    (SiteRange.one (b := 0x1200) product.at11fd (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1203) logical.at1200 (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1206) product.at1203 (by decide +kernel))
    (SiteRange.one (b := 0x1209) product.at1206 (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x120b) arithmetic.at1209 (by decide +kernel))
    (SiteRange.one (b := 0x120e) memory.at120b (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1210) arithmetic.at120e (by decide +kernel))
    (SiteRange.one (b := 0x1212) memory.at1210 (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1219) memory.at1212 (by decide +kernel))
    (SiteRange.one (b := 0x121c) move.at1219 (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x121d) stack.at121c (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x121e) stack.at121d (by decide +kernel))
    (SiteRange.one (b := 0x121f) stack.at121e (by decide +kernel))))))))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Calendar
