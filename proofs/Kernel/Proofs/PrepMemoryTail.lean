import Kernel.Proofs.PrepMemoryGapArgs
import Kernel.Proofs.PrepMemorySeed
import Kernel.Proofs.PrepMemoryRoleFrame

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r : Ram}

def gapCost (w : InitialWorld) : Nat :=
  5 + ((Fill.cost (0x803000-0x20d210)+1) +
  (3 + ((Fill.cost (0x900000-0x804000)+1) +
  (5 + ((Fill.cost (0xb00000-(0x900000+w.elfService.size))+1) +
  (5 + ((Fill.cost (0xd00000-(0xb00000+w.elfTools.size))+1) +
  (5 + (Fill.cost (0x1200000-(0xd00000+w.elfController.size))+1)))))))))

theorem gaps_run (hw : valid w) (ip : x.pc = 0x20aca3)
    (start : GapState w e r (bump w.elfTools.size) (bump w.elfService.size) x) :
    PrepCert.Cert w l (gapCost w) x (fun y =>
      y.pc = 0x20ad12 ∧ Ends w y ∧ Saved w e (clearGaps w r) y.ram) := by
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have bc := hw.1.controllerElfValid.2.1
  unfold gapCost
  refine (image_args ip start).bind fun _ arg1 => ?_
  refine (arg1.run ip20acb7 (by decide) (by decide) (by decide)).bind fun _ out1 => ?_
  refine (stage_args out1.1 out1.2.1).bind fun _ arg2 => ?_
  refine (arg2.run ip20acc8 (by decide) (by decide) (by decide)).bind fun _ out2 => ?_
  refine (service_args hw out2.1 out2.2.1).bind fun _ arg3 => ?_
  refine (arg3.1.run ip20ace0 (by omega) (by omega) (by decide)).bind fun _ out3 => ?_
  refine (tools_args hw out3.1 out3.2.1 (out3.2.2.trans arg3.2)).bind fun _ arg4 => ?_
  refine (arg4.run ip20acf4 (by omega) (by omega) (by decide)).bind fun _ out4 => ?_
  refine (controller_args hw out4.1 out4.2.1).bind fun _ arg5 => ?_
  exact (arg5.run ip20ad0d (by omega) (by omega) (by decide)).weaken fun _ out5 =>
    ⟨out5.1,out5.2.1.ends,out5.2.1.saved⟩

structure RoleStart (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram)
    (x : View) : Prop where
  input : PrepCopy.RoleInput w l x
  service : x.regs[3] = bump (0x900000+w.elfService.size)
  slot : memLoad x.ram 0x123ffc0 64 = bump (0xb00000+w.elfTools.size)
  saved : Saved w e (clearWorkspace (consumeKey l w m)) x.ram

theorem RoleStart.moved (start : RoleStart w l e m x) (hw : valid w) (h : l.Valid w e m)
    (post : PrepCopy.RolePost w l x y) :
    GapState w e (moveRoles l w (clearWorkspace (consumeKey l w m)))
      (bump w.elfTools.size) (bump w.elfService.size) y := by
  refine ⟨post.sp,post.bp,(post.regs 3 (by decide) (by decide)).trans start.service,
    post.toolsLen,post.controllerLen,post.serviceLen,?_,start.saved.roles hw h post⟩
  refine (top_load (a := 0x123ffc0) ((role_stack hw post).mono ?_) (by decide)
    (by decide)).trans start.slot
  intro p hp
  unfold topFrame Window at hp
  unfold Window
  omega

def tailCost (w : InitialWorld) (l : Loader) : Nat :=
  PrepCopy.roleCost w l + (gapCost w + finishCost)

theorem tail_run (hw : valid w) (h : l.Valid w e m) (start : RoleStart w l e m x) :
    PrepCert.Cert w l (tailCost w l) x (Written w l e m) := by
  unfold tailCost
  refine (PrepCopy.roles hw h start.input).bind fun _ moved => ?_
  refine (gaps_run hw moved.pc (start.moved hw h moved)).bind fun _ out => ?_
  exact finish hw h out.1 out.2.1 out.2.2

end Kernel.Proofs.Direct.PrepMemory
