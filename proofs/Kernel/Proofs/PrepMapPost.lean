import Kernel.Proofs.PrepMapFields
import Kernel.Proofs.PrepParamsLengthState
import Kernel.Proofs.PrepRamKeep

namespace Kernel.Proofs.Direct.PrepMap
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Post (l : Loader) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20a93d
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  cmd : y.regs[3] = l.cmd
  count : y.regs[12] = bump l.sources.length
  info : y.regs[15] = l.info
  bank : Backed y.ram ⟨0x100000,0x3ff00000⟩
  ret : memLoad y.ram 0x123fff8 64 = 0x20034b
  frame : Frame OutsideStack m y.ram
  infoSpan : Stored y.ram 0x123ff30 (infoRange l)
  mapSpan : Stored y.ram 0x123ff38 (mapRange l)
  modsSpan : Stored y.ram 0x123ff40 (modsRange l)
  cmdSpan : Stored y.ram 0x123ff48 (cmdRange l)

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {y : View} {m : Ram}

theorem Post.loader (p : Post l m y) (h : l.Valid w e m) : l.Valid w e y.ram :=
  valid_stack h p.frame

theorem Post.off (p : Post l m y) : Frame (Outside 0x1220000 0x1240000) m y.ram := by
  apply p.frame.mono
  intro addr hp
  unfold Outside at hp
  unfold OutsideStack Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Post.code (p : Post l m y) (im : Immutable m) : Immutable y.ram := by
  apply im.frame
  apply p.off.mono
  intro addr hp
  unfold imm inRO inText at hp
  unfold Outside
  omega

theorem Post.entry (p : Post l m y) (h : l.Valid w e m) (im : Immutable m)
    (seed : e.bootSeed.size = 32) : PrepParams.Entry w l e y :=
  ⟨p.pc,p.sp,p.bp,p.cmd,p.bank,p.code im,p.loader h,seed⟩

end Kernel.Proofs.Direct.PrepMap
