import Kernel.Proofs.NicBarAenqRegs
import Kernel.Proofs.NicBarAdminRegs
import Kernel.Proofs.ByteFrame
import Kernel.Proofs.ServiceInit
import Kernel.Proofs.Service

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

def ConfigBytes (p : Addr) : Prop :=
  Window 0xa8000010 28 p ∨ Window 0xa8000034 12 p ∨ Window 0xa800004c 4 p

variable {cfg : Ena.Config} {m n : Ram} {off : Nat} {a : Addr}

theorem ConfigBytes.bar (cfg : Ena.Config) (hit : ConfigBytes a) : cfg.bar0Range.contains a := by
  unfold Ena.Config.bar0Range
  rw [Service.bar_base]
  change 0xa8000000 ≤ a.toNat ∧ a.toNat < 0xa8002000
  unfold ConfigBytes Window at hit
  omega

private theorem kept_reg {len : Nat} (fr : Frame ConfigBytes m n)
    (fit : off + len ≤ 0x2c ∧ 0x10 ≤ off ∨ off + len ≤ 0x40 ∧ 0x34 ≤ off ∨
      off + len ≤ 0x50 ∧ 0x4c ≤ off) :
    regWord cfg n off len = regWord cfg m off len := by
  have same : readBytes n (cfg.mmioBase.toNat + off) len =
      readBytes m (cfg.mmioBase.toNat + off) len := by
    apply Service.read_agree
    intro i hi
    apply fr
    rw [Service.bar_base]
    change ConfigBytes (BitVec.ofNat 64 (0xa8000000 + off + i))
    unfold ConfigBytes Window
    rw [addr_nat (by omega)]
    omega
  rw [regWord,regWord,same]

theorem AdminRegs.keep (regs : AdminRegs cfg m) (fr : Frame ConfigBytes m n) :
    AdminRegs cfg n := by
  constructor <;> rw [kept_reg fr (by decide)]
  · exact regs.aq
  · exact regs.acq
  · exact regs.aqCaps
  · exact regs.acqCaps
  · exact regs.mask

theorem AenqRegs.keep (regs : AenqRegs cfg m) (fr : Frame ConfigBytes m n) :
    AenqRegs cfg n := by
  constructor <;> rw [kept_reg fr (by decide)]
  · exact regs.base
  · exact regs.caps

theorem AenqRegs.beforeService (regs : AenqRegs cfg m)
    (frame : Frame cfg.bar0Range.contains m n) : AenqRegs cfg n :=
  regs.keep (frame.mono fun _ hit => hit.bar cfg)

end Kernel.Proofs.Direct.NicBar
