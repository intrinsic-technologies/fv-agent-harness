import Kernel.Proofs.DwordCompareWriteRoom

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun.Create
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {p : Fin 16}

def readers (m : Ram) (p : Fin 16) := memLoad m (delta p.val + 0x212964) 32
def epipe : Addr := 0xffffffffffffffe0
def block : Addr := 0x4000000000000000

structure Branch (x : View) (dest : Addr) (y : View) : Prop where
  pc : y.pc = dest
  regs : y.regs = x.regs
  ram : y.ram = x.ram

theorem checkReaders (p : Fin 16) (pc : x.pc = 0x2027a6) (pipe : x.regs[14] = delta p.val) :
    Cert 2 x (Branch x (if readers x.ram p = 0 then 0x202849 else 0x2027b4)) := by
  apply Cert.atPc pc
  slot_step ip2027a6 with [Direct.DwordCompare.imm8X,Direct.DwordCompare.loadFlags,pipe]
  · exact pipeField p 0x212964 (by decide) (by decide)
  refine Cert.jcc32 ip2027ae 0x202849 0x2027b4 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]
  rfl

theorem checkLength (pc : x.pc = 0x2027b4) :
    Cert 2 x (Branch x (if x.regs[1] = 0 then 0x202852 else 0x2027bd)) := by
  apply Cert.atPc pc
  slot_step ip2027b4 with []
  refine Cert.jcc32 ip2027b7 0x202852 0x2027bd (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
  rfl

structure Early (x : View) (v : Addr) (y : View) : Prop where
  pc : y.pc = 0x2028b9
  ax : y.regs[0] = v
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem broken (pc : x.pc = 0x202849) : Cert 2 x (Early x epipe) := by
  apply Cert.atPc pc
  slot_step ip202849 with []
  refine Cert.jump ip202850 0x2028b9 (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,by simp [epipe],?_,rfl⟩
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem empty (pc : x.pc = 0x202852) : Cert 2 x (Early x 0) := by
  apply Cert.atPc pc
  slot_step ip202852 with []
  refine Cert.jump ip202854 0x2028b9 (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem full (pc : x.pc = 0x2027d2) : Cert 2 x (Early x block) := by
  apply Cert.atPc pc
  slot_step ip2027d2 with []
  refine Cert.jump ip2027dc 0x2028b9 (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,by simp [block],?_,rfl⟩
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
