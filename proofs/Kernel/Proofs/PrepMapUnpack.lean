import Kernel.Proofs.PrepMapSetupSites
import Kernel.Proofs.PrepMapWindows
import Kernel.Proofs.PrepMapLocals

namespace Kernel.Proofs.Direct.PrepMap.Setup
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {m : Ram} {x : View}

structure Unpacked (l : Loader) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20a5ec
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  info : x.regs[15] = l.info
  len : x.regs[1].setWidth 32 = spanLen (mapRange l)
  stop : x.regs[2] = cursor l l.entries.length
  top : x.regs[8] = l.info + 52
  infoWord : x.regs[9] = packed (infoRange l)
  mapWord : x.regs[10] = packed (mapRange l)
  mem : x.ram = Fields.saved l m

theorem unpack (h : l.Valid w env m) (stack : Stack m)
    (pair : Stored m 0x123ff30 (infoRange l)) (p : Fields.Post l m x) :
    PrepCert.Cert w l 10 x (Unpacked l m) := by
  have stk : Stack x.ram := p.mem.symm ▸ Fields.saved_stack stack l
  have infoWord : memLoad x.ram 0x123ff30#64 64 = packed (infoRange l) := by
    rw [p.mem]; exact (Fields.saved_info pair).word (by decide)
  have mapWord : memLoad x.ram 0x123ff38#64 64 = packed (mapRange l) := by
    rw [p.mem]; exact (Fields.saved_map l m).word (by decide)
  have pos : condHolds 6 (subSpec (spanHi (mapRange l)) (spanLo (mapRange l))).2 =
      false := map_positive h
  have diff : spanHi (mapRange l) - spanLo (mapRange l) = spanLen (mapRange l) := map_diff l
  apply PrepCert.Cert.atPc p.pc
  prep_step ip20a5c3 with [p.bp,infoWord]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a5ca with [p.bp,mapWord]
  · exact (stk.slot (by decide) (by decide)).1
  prep_step ip20a5d1
  prep_step ip20a5d4 with [packed_hi]
  prep_step ip20a5d8
  prep_step ip20a5db with [packed_hi]
  prep_step ip20a5df
  prep_step ip20a5e1
  prep_step ip20a5e3 with [sub32X,packed_lo,diff]
  refine branchNear ip20a5e6 false 0x20a5ec rfl ?_ (by decide +kernel)
    (by unfold inText; decide) ?_
  · prep_regs [StatusFlags.ofRFLAGS_store]
    exact pos
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,p.mem⟩
  · prep_regs [p.sp]
  · prep_regs [p.bp]
  · prep_regs [p.info]
  · prep_regs [diff]
  · prep_regs []
    exact cursor_end h
  · prep_regs []
    exact spanHi_wide (LoaderSpan.info_ok h).1
  · prep_regs []
  · prep_regs []

structure Spilled (l : Loader) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x20a760
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  info : x.regs[15] = l.info
  len : x.regs[1].setWidth 32 = spanLen (mapRange l)
  stop : x.regs[2] = cursor l l.entries.length
  infoWord : x.regs[9] = packed (infoRange l)
  mapWord : x.regs[10] = packed (mapRange l)
  mem : x.ram = spill l m

theorem save (h : l.Valid w env m) (stack : Stack m) (p : Unpacked l m x) :
    PrepCert.Cert w l 5 x (Spilled l m) := by
  have stk := Fields.saved_stack stack l
  apply PrepCert.Cert.atPc p.pc
  prep_step ip20a5ec with [p.bp,p.top,p.mem]
  · exact stk.slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a5f0 with [p.len]
  prep_step ip20a5f3 with [p.bp,p.infoWord]
  · exact (stk.store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20a5f7 with [p.bp,p.mapWord]
  · exact ((stk.store _ _).store _ _).slot (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  refine branchNear ip20a5fb true 0x20a760 rfl ?_ (by decide +kernel)
    (by unfold inText; decide) ?_
  · prep_regs [StatusFlags.ofRFLAGS_store]
    exact map_first_record h
  exact .done ⟨rfl,p.sp,p.bp,p.info,p.len,p.stop,p.infoWord,p.mapWord,rfl⟩

end Kernel.Proofs.Direct.PrepMap.Setup
