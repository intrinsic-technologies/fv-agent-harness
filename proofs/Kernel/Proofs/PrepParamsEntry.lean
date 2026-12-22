import Kernel.Proofs.PrepParamsState
import Kernel.Proofs.PrepParamsExitSites
import Kernel.Proofs.PrepParamsTagsSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure Called (l : Loader) (x y : View) : Prop where
  ip : y.pc = 0x20aee0
  sp : y.regs[4] = 0x123fee8
  bp : y.regs[5] = 0x123fff0
  cmd : y.regs[3] = l.cmd
  dst : y.regs[7] = 0x123fef8
  arg : y.regs[6] = l.cmd
  len : y.regs[2] = bump l.command.size
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = bump l.command.size
  r15 : y.regs[15] = x.regs[15]
  ram : y.ram = memStore (lengthStack x.ram) 0x123fee8 (0x20a973#64)

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y z : View}

theorem call_parser (h : Entry w l e x) (s : Measured l x y) :
    PrepCert.Cert w l 6 y (Called l x) := by
  have bank : Bank y.ram := by
    rw [s.mem]; exact (length_slots x.ram).1.backed h.bank
  have small := h.valid.commandLine.2.1
  have test : condHolds 4#4 (cmpSpec ((bump l.command.size).setWidth 32) 256#32) = false :=
    (cmp_je _ _).trans (beq_eq_false_iff_ne.mpr
      (short_ne (j := 256) small (by decide) (Nat.ne_of_lt small)))
  apply PrepCert.Cert.atPc s.pc
  prep_step ip20a954 with [PrepMap.cmpImm32X,s.len]
  prep_jcc_near ip20a95b to 0x20aad8 else 0x20a961
  prep_regs [test]
  prep_step ip20a961 with [s.bp]
  prep_step ip20a968 with [s.cmd]
  prep_step ip20a96b with [s.len,wide32 small]
  prep_call ip20a96e to 0x20aee0 return 0x20a973
  · rw [s.sp]
    exact PrepRam.stack_store bank (by decide) (by decide)
  · rw [s.sp]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  apply PrepCert.Cert.done
  have r12 := s.keep 12 (by decide) (by decide)
  have r13 := s.keep 13 (by decide) (by decide)
  have r15 := s.keep 15 (by decide) (by decide)
  constructor <;> simp [s.sp,s.bp,s.cmd,s.len,r12,r13,r15,s.mem]

def pushed (l : Loader) (x : View) :=
  parserStack (lengthStack x.ram) l.cmd x.regs[12] (bump l.command.size) x.regs[15]

theorem held_start (h : Entry w l e x) : Held l x (pushed l x) := by
  obtain ⟨writes,slots⟩ := parser_slots (lengthStack x.ram) l.cmd x.regs[12]
    (bump l.command.size) x.regs[15]
  have wr := (length_slots x.ram).1.trans writes
  exact ⟨wr.backed h.bank,wr.code h.code,wr,slots⟩

theorem cursor_start (h : Entry w l e x) (ip : z.pc = 0x20aef9)
    (sp : z.regs[4] = 0x123fec0) (bp : z.regs[5] = 0x123fee0)
    (dst : z.regs[3] = 0x123fef8) (other : z.regs[13] = x.regs[13])
    (src : z.regs[14] = l.cmd) (len : z.regs[15] = bump l.command.size)
    (mem : z.ram = pushed l x) :
    Cursor l x 0x20aef9 l.cmd l.command.data.toList z := by
  have held : Held l x z.ram := mem.symm ▸ held_start h
  have size : l.command.data.toList.length = l.command.size := Array.length_toList
  refine ⟨ip,⟨held,sp,bp,dst,other⟩,src,by rw [size]; exact len,
    held.writes.bytes (command_bytes h.valid).left,?_,(command h.valid).length h.seed⟩
  rw [size]
  exact h.valid.commandLine.2.1

theorem parser_entry (h : Entry w l e x) (s : Called l x y) :
    PrepCert.Cert w l 11 y (Cursor l x 0x20aef9 l.cmd l.command.data.toList) := by
  have bank : Bank y.ram := by
    rw [s.ram]
    exact LoaderSpan.backed_store ((length_slots x.ram).1.backed h.bank) _ _
  have small := h.valid.commandLine.2.1
  apply PrepCert.Cert.atPc s.ip
  prep_step ip20aee0 with [s.sp,s.bp]
  · exact PrepRam.stack_store bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20aee1
  prep_step ip20aee4 with [s.r15]
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    apply LoaderSpan.backed_store
    exact bank
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20aee6 with [s.r14]
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    repeat apply LoaderSpan.backed_store
    exact bank
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20aee8 with [s.r12]
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    repeat apply LoaderSpan.backed_store
    exact bank
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20aeea with [s.cmd]
  · refine PrepRam.stack_store ?_ (by decide) (by decide)
    repeat apply LoaderSpan.backed_store
    exact bank
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20aeeb with [s.len,wide32 small]
  prep_step ip20aeee with [s.arg]
  prep_step ip20aef1 with [s.dst]
  have long := (command h.valid).length h.seed
  rw [Array.length_toList] at long
  have test : condHolds 2#4 (cmpSpec ((bump l.command.size).setWidth 32) 17#32) = false :=
    short_jb (j := 17) small (Nat.le_trans (by decide : 17 ≤ 69) long)
  prep_step ip20aef4 with [s.len]
  prep_jcc ip20aef7 to 0x20af0f else 0x20aef9
  simp only [test,Bool.false_eq_true,ite_false]
  apply PrepCert.Cert.done
  apply cursor_start h
  · rfl
  · simp
  · simp
  · simp
  · simp [s.r13]
  · simp
  · simp
  · rw [s.ram]
    rfl

end Kernel.Proofs.Direct.PrepParams
