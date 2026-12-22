import Kernel.Proofs.StackRules

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure CallPoint (pc ip ret : Addr) (disp : BitVec 32) : Prop where
  bytes : Encoded pc (Form.call disp).bytes
  jump : pc+5+disp.signExtend 64 = ip
  resume : pc+5 = ret
  entry : inText ip
  inside : inText ret

theorem point20ac01 : CallPoint 0x20ac01 0x206e60 0x20ac06 0xffffc25a :=
  ⟨by decide +kernel,by decide +kernel,by decide,by unfold inText; decide,by unfold inText; decide⟩

theorem point20ac75 : CallPoint 0x20ac75 0x206e90 0x20ac7a 0xffffc216 :=
  ⟨by decide +kernel,by decide +kernel,by decide,by unfold inText; decide,by unfold inText; decide⟩

theorem point20ac89 : CallPoint 0x20ac89 0x206e90 0x20ac8e 0xffffc202 :=
  ⟨by decide +kernel,by decide +kernel,by decide,by unfold inText; decide,by unfold inText; decide⟩

theorem point20ac9e : CallPoint 0x20ac9e 0x206e90 0x20aca3 0xffffc1ed :=
  ⟨by decide +kernel,by decide +kernel,by decide,by unfold inText; decide,by unfold inText; decide⟩

theorem point20ad23 : CallPoint 0x20ad23 0x206e60 0x20ad28 0xffffc138 :=
  ⟨by decide +kernel,by decide +kernel,by decide,by unfold inText; decide,by unfold inText; decide⟩

end Kernel.Proofs.Direct.PrepCopy
