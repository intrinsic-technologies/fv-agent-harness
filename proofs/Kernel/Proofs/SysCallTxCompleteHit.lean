import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.SysCallTxCompleteForms

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.IngressFilter (Low)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {x : View} {z : View} {pc0 pc1 p : Addr} {op : Form}

theorem ea_off (hb : BitVec 8) (off : Nat) (h : off < 8) :
    ((0x1603000 : Addr) + ((hb.setWidth 64) <<< 3) + BitVec.ofNat 64 off).toNat =
      0x1603000 + hb.toNat * 8 + off := by
  have hh := hb.isLt
  have e1 : (0x1603000 : Addr).toNat = 0x1603000 := rfl
  have e3 : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]
    omega
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,e1,e3]
  omega

theorem entry_dma {hb : BitVec 8} {a : Addr} (off n : Nat) (h : off + n ≤ 8) (hn : 0 < n)
    (r15 : x.regs[15] = 0x1603000) (r12 : x.regs[12] = hb.setWidth 64)
    (ea : a = x.regs[15] + (x.regs[12] <<< 3) + BitVec.ofNat 64 off) :
    Inside FlowCert.Dma a n := by
  have v := ea_off hb off (by omega)
  have hh := hb.isLt
  rw [ea,r15,r12]
  refine ⟨by omega,by omega,fun q lo hi => ?_⟩
  change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
  omega

theorem cmpGuard {code : List UInt8} {kk bits : Nat} {am : AddrMode} {v : BitVec bits}
    (back : FlowCert.DmaBacked x.ram) (bound : Inside FlowCert.Dma p (bits/8))
    (atP : x.ea am kk = p) : (cmpProbe p code kk bits am v).guard x :=
  ⟨atP,bound.mono (fun _ hp => .inr (.inr (.inl hp))),fun j hj => back _ (bound.byte j hj)⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
