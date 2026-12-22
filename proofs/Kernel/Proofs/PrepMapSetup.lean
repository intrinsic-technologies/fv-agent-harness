import Kernel.Proofs.PrepMapUnpack

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

structure ScanRegs (l : Loader) (rs : Regs) : Prop where
  sp : rs[4] = 0x123fef0
  bp : rs[5] = 0x123fff0
  info : rs[15] = l.info
  stop : rs[2] = cursor l l.entries.length
  high : rs[8] = 0x100000001
  pci : rs[13] = 0x22fffd000001

structure Head (l : Loader) (m : Ram) (i : Nat) (s : Scan) (x : View) : Prop where
  pc : x.pc = 0x20a7b0
  regs : ScanRegs l x.regs
  len : x.regs[1].setWidth 32 = remaining l i
  si : x.regs[6] = cursor l i
  prev : x.regs[3] = bump s.last
  locals : Locals l m s x.ram

namespace Setup

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}

theorem start (h : l.Valid w env m) (stack : Stack m) (p : Spilled l m x) :
    PrepCert.Cert w l 14 x (Head l m 0 Scan.start) := by
  have stk := spill_stack stack l
  have mp : (spanLo (mapRange l)).setWidth 64 = l.map := spanLo_wide (LoaderSpan.map_ok h).1
  have hd : (spanLo (infoRange l)).setWidth 64 = l.info := spanLo_wide (LoaderSpan.info_ok h).1
  have cursor0 : cursor l 0 = l.map := by simp [cursor,bump]
  have len : x.regs[1].setWidth 32 = remaining l 0 := p.len
  apply PrepCert.Cert.atPc p.pc
  prep_step ip20a760 with [p.mapWord,packed_lo,mp]
  prep_step ip20a763 with [p.bp,p.mem]
  · exact stk.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a76a with [p.infoWord,packed_lo,hd]
  prep_step ip20a76d with [p.bp]
  · exact (stk.store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  have saved : Stack (cache l m) := (stk.store _ _).store _ _
  prep_step ip20a774 with [PrepCert.Form.immByteX,PrepParams.byteWrite]
  prep_step ip20a777
  prep_step ip20a779
  prep_step ip20a783
  prep_step ip20a78d with [p.mapWord,packed_lo,mp]
  prep_step ip20a790 with [PrepCert.Form.storeImm32Legacy,p.bp]
  · exact saved.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a797 with [PrepCert.Form.storeImm32Legacy,p.bp]
  · exact (saved.store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a79e
  prep_step ip20a7a0 with [p.bp]
  · exact ((saved.store _ _).store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a7a4
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,initial_locals stack l⟩
  · prep_regs [p.sp]
  · prep_regs [p.bp]
  · prep_regs [p.info]
  · prep_regs [p.stop]
  · prep_regs []
  · prep_regs []
  · prep_regs [len]
  · prep_regs [cursor0]
  · prep_regs [Scan.start,bump]

def cost (l : Loader) := 11 + (11 + Fields.windowCost (mapRange l)) + (10 + (5 + 14))

theorem run (h : l.Valid w env x.ram) (stack : Stack x.ram)
    (ip : x.pc = 0x20a533) (sp : x.regs[4] = 0x123fef0)
    (bp : x.regs[5] = 0x123fff0) (info : x.regs[15] = l.info)
    (pair : Stored x.ram 0x123ff30 (infoRange l)) :
    PrepCert.Cert w l (cost l) x (Head l x.ram 0 Scan.start) :=
  (Fields.run h stack ip sp bp info).bind fun _ fields =>
    (unpack h stack pair fields).bind fun _ words =>
      (save h stack words).bind fun _ ready => start h stack ready

end Setup
end Kernel.Proofs.Direct.PrepMap
