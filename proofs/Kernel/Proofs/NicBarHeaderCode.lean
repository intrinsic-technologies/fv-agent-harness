import Kernel.Proofs.NicBarHeaderRead
import Kernel.Proofs.NicBarHeaderSites

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def indexByte (op : UInt8) : UInt8 := if op = 0xc3 then 0xdf else 0xc7
def phaseByte (op : UInt8) : UInt8 := if op = 0xc3 then 0xde else 0xc6

def ownerPc (p : Addr) := p+2+3+2+3
def checkPc (p : Addr) := ownerPc p+6
def jumpPc (p : Addr) := checkPc p+3+3+2+3+3+2
def markPc (p : Addr) := jumpPc p+2
def testPc (p : Addr) := markPc p+5+2
def busyPc (p : Addr) := jumpPc p+2+(0x12#8).signExtend 64
def groupPc (p : Addr) := busyPc p+2+3
def checkGroupPc (p : Addr) := groupPc p+5

structure Sites (p : Addr) (op : UInt8) : Prop where
  which : op = 0xc3 ∨ op = 0xc0
  copy : Site p (Form.move32 (indexByte op))
  index : Site (p+2) (PrepMap.and32Imm8 0xe7 15)
  move : Site (p+2+3) (Form.move32 0xfa)
  scale : Site (p+2+3+2) (PrepPci.shl32 0xe2 6)
  owner : NicAdmin.LoadSite (ownerPc p) ownerOp
  ownerSafe : ownerPc p ≠ KernelLinkMap.pinned.execCloexecPc
  flags : Site (checkPc p) (Form.move32X 0x44 0xc2)
  mask : Site (checkPc p+3) (PrepMap.and32Imm8 0xe2 1)
  count : Site (checkPc p+3+3) (Form.move32 (phaseByte op))
  shift : Site (checkPc p+3+3+2) (FsRecovery.Inode.shr32 0xee 4)
  phase : Site (checkPc p+3+3+2+3) (PrepMap.and32Imm8 0xe6 1)
  compare : Site (checkPc p+3+3+2+3+3) (PrepMap.cmpReg32 0xd6)
  branch : Site (jumpPc p) (Form.jcc 5 0x12)
  low : (busyPc p).toNat < 2^30
  empty : Site (markPc p) (Form.imm32 0xba 2)
  clear : Site (markPc p+5) (Form.xor32 0xf6)
  again : Site (busyPc p) (Form.move32 0xfa)
  repeatScale : Site (busyPc p+2) (PrepPci.shl32 0xe2 6)
  group : NicAdmin.LoadSite (groupPc p) groupOp
  groupSafe : groupPc p ≠ KernelLinkMap.pinned.execCloexecPc

theorem first : Sites 0x2091e9 0xc3 :=
  ⟨.inl rfl,ip2091e9,ip2091eb,ip2091ee,ip2091f0,NicAdmin.ip2091f3,by decide,
    ip2091f9,ip2091fc,ip2091ff,ip209201,ip209204,ip209207,ip209209,by decide,
    ip20920b,ip209210,ip20921d,ip20921f,NicAdmin.ip209222,by decide⟩

theorem second : Sites 0x209331 0xc0 :=
  ⟨.inr rfl,ip209331,ip209333,ip209336,ip209338,NicAdmin.ip20933b,by decide,
    ip209341,ip209344,ip209347,ip209349,ip20934c,ip20934f,ip209351,by decide,
    ip209353,ip209358,ip209365,ip209367,NicAdmin.ip20936a,by decide⟩

end Kernel.Proofs.Direct.NicBar.Header
