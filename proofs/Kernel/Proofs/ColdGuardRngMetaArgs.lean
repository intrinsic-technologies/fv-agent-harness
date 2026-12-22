import Kernel.Proofs.PrepMapCallsSites
import Kernel.Proofs.PrepMapHeader
import Kernel.Proofs.PrepMapNear
import Kernel.Proofs.PrepRamGuards

namespace Kernel.Proofs.Direct.PrepMap.Meta
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {env : PlatformEnv} {x : View}

def mods (l : Loader) : PhysRange := ⟨l.mods,16*l.sources.length⟩
def cmd (l : Loader) : PhysRange := ⟨l.cmd,256⟩

structure RegsOK (l : Loader) (bound : Addr) (y : View) : Prop where
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  count : y.regs[12] = bump l.sources.length
  conv : y.regs[14] = bound
  info : y.regs[15] = l.info

structure Args (l : Loader) (bound : Addr) (m : Ram) (pc a : Addr)
    (r : PhysRange) (y : View) : Prop where
  pcEq : y.pc = pc
  regs : RegsOK l bound y
  ram : y.ram = m
  dx : y.regs[2] = a
  di : y.regs[7] = r.base
  si : y.regs[6] = bump r.size

theorem narrow (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  bv_kernel

theorem argMods (h : l.Valid w env x.ram) (ip : x.pc = 0x20a6ce)
    (sp : x.regs[4] = 0x123fef0) (bp : x.regs[5] = 0x123fff0)
    (info : x.regs[15] = l.info) :
    PrepCert.Cert w l 11 x (Args l x.regs[6] x.ram 0x20a6fe 0x123ff40 (mods l)) := by
  have cnt : (memLoad x.ram (l.info + 20#64) 32).setWidth 64 = bump l.sources.length :=
    (header h).count
  have addr : (memLoad x.ram (l.info + 24#64) 32).setWidth 64 = l.mods := (header h).mods
  apply PrepCert.Cert.atPc ip
  prep_step ip20a6ce with [info,cnt]
  · exact PrepRam.read_sub (PrepRam.info_read h) 20 4 (by decide)
  prep_step ip20a6d2 with [lea32X,leaSpec,cnt]
  map_flag_near ip20a6d7 ip20a6da false to 0x20a6e0
  · prep_regs [cnt,narrow]
    exact count_check h
  prep_step ip20a6e0 with [info,addr]
  · exact PrepRam.read_sub (PrepRam.info_read h) 24 4 (by decide)
  map_flag_near ip20a6e4 ip20a6e8 false to 0x20a6ee
  · prep_regs [addr]
    exact mods_align h _
  prep_step ip20a6ee
  prep_step ip20a6f1
  prep_step ip20a6f4 with [PrepPci.shl32,shlSpec,narrow]
  prep_step ip20a6f7 with [bp]
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_⟩
  all_goals prep_regs [sp,bp,info,cnt,addr,mods]
  rw [count h] <;> decide +kernel

theorem tested (af : Bool) : condHolds 4 (testSpec af (1#32) (1#32)) = false := rfl

theorem argCmd {bound : Addr} (h : l.Valid w env x.ram)
    (ip : x.pc = 0x20a703) (regs : RegsOK l bound x) (ax : x.regs[0] = 1) :
    PrepCert.Cert w l 6 x (fun y =>
      Args l bound x.ram 0x20a71d 0x123ff48 (cmd l) y ∧ y.regs[3] = l.cmd) := by
  have addr : (memLoad x.ram (l.info + 16#64) 32).setWidth 64 = l.cmd := (header h).cmd
  apply PrepCert.Cert.atPc ip
  map_flag_near ip20a703 ip20a705 false to 0x20a70b
  · prep_regs [ax]
    exact tested _
  prep_step ip20a70b with [regs.info,addr]
  · exact PrepRam.read_sub (PrepRam.info_read h) 16 4 (by decide)
  prep_step ip20a70f with [regs.bp]
  prep_step ip20a716
  prep_step ip20a718
  refine .done ⟨⟨rfl,⟨?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_⟩,?_⟩
  all_goals prep_regs [regs.sp,regs.bp,regs.count,regs.conv,regs.info,addr,cmd,narrow]
  exact spanLo_wide h.commandLine.1
  rfl

end Kernel.Proofs.Direct.PrepMap.Meta
