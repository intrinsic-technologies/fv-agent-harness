import Kernel.Proofs.NicExecFeatureBranch
import Kernel.Proofs.NicExecFeatures
import Kernel.Proofs.NicExecAttrFailed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Features
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {r : Regs}

structure Tested (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (dest : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) :
    Prop extends SpanAt w e sig r i b j c where
  pc : c.cpu.RIP = dest
  sp : c.cpu.GPR[4] = 0x123fd60
  bp : c.cpu.GPR[5] = 0x123fe80
  base : c.cpu.GPR[12] = b.cpu.GPR[12]
  zero : c.cpu.GPR[14] = 0
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem afterGet (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x209b05) (sp : b.cpu.GPR[4] = 0x123fd60)
    (bp : b.cpu.GPR[5] = 0x123fe80) (saved : NicAdmin.Attr.Saved r b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 3 i b
      (Tested w e sig r (Queue.resultPC (view b) 0x209c19 0x209b10) i b) := by
  have cert := LoaderBoundary.Direction.Checked.NicExec.Features.getResult (x := view b) ip
  apply (StringStep.guarded (i := i) (sig := sig) he ready.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,str,live,y,out,mt,fr⟩
  rw [out.ram] at fr
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  have frame : Frame (Kept w) b.cpu.external c.cpu.external := fr.mono fun _ hp => hp.1
  have post := readyAfter ready quiet live (frame.mono fun _ => Kept.tables live.cpu.world)
  have regs : c.cpu.GPR = y.regs := mt.regs
  refine ⟨⟨post,path,str,frame,saved.frame (frame.mono fun _ => Kept.saved live.cpu.world)⟩,
    mt.pc.trans out.pc,?_,?_,?_,?_,fr⟩
  · rw [regs]; exact (out.keep 4 (by decide) (by decide)).trans sp
  · rw [regs]; exact (out.keep 5 (by decide) (by decide)).trans bp
  · rw [regs]; exact out.keep 12 (by decide) (by decide)
  · rw [regs,out.zero]

theorem afterSet (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x209b96) (sp : b.cpu.GPR[4] = 0x123fd60)
    (bp : b.cpu.GPR[5] = 0x123fe80) (saved : NicAdmin.Attr.Saved r b.cpu.external)
    (zero : b.cpu.GPR[14] = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i b
      (Tested w e sig r (Queue.resultPC (view b) 0x209c19 0x209b9a) i b) := by
  have cert := LoaderBoundary.Direction.Checked.NicExec.Features.setResult (x := view b) ip
  apply (Queue.branchString (i := i) (sig := sig) he ready cert).history.weaken
  rintro j c ⟨path,_,str,out⟩
  have frame : Frame (Kept w) b.cpu.external c.cpu.external := out.frame.mono fun _ hp => hp.1
  exact ⟨⟨out.ready,path,str,frame,saved.frame (frame.mono fun _ => Kept.saved ready.cpu.world)⟩,
    out.pc,(out.regs 4 (by decide) (by decide)).trans sp,(out.regs 5 (by decide) (by decide)).trans bp,
    out.regs 12 (by decide) (by decide),(out.regs 14 (by decide) (by decide)).trans zero,out.frame⟩

theorem Tested.reject (out : Tested w e sig r 0x209c19 i b j c) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 10 j c
      (AttrReturn.Down w e sig r j c) := by
  have plan := AttrReturn.epilogue (sig := sig) (i := j) he out.ready out.pc out.sp out.saved
  rw [out.zero,show (0 : Addr).setWidth 32 = 0 from rfl] at plan
  exact plan.bind (m := 2) fun {_ _} done => done.down he

structure Masked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) :
    Prop extends SpanAt w e sig r i b j c where
  pc : c.cpu.RIP = 0x209b2a
  sp : c.cpu.GPR[4] = 0x123fd60
  bp : c.cpu.GPR[5] = 0x123fe80
  base : c.cpu.GPR[12] = b.cpu.GPR[12]
  zero : c.cpu.GPR[14] = 0
  value : c.cpu.GPR[0] = 31
  groups : memLoad c.cpu.external 0x62a9ec 32 = 31

theorem Tested.mask (out : Tested w e sig r 0x209b10 i b j c) (he : EnvValid c6iMetalLayout e)
    (mask : memLoad b.cpu.external 0x123fd68 32 = 0xff) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 6 j c (Masked w e sig r j c) := by
  have hw := out.ready.cpu.world
  have input : Inside Inputs 0x123fd68 4 := by direct_guard []
  have word := (out.stable.load (n := 32)
    (input.mono fun _ hp => Inputs.stable hw hp)).trans mask
  have cert := LoaderBoundary.Direction.Checked.NicExec.Features.enable (x := view c) out.pc out.bp word
  apply (StringStep.guarded (i := j) (sig := sig) he out.ready.toReady cert.direction).history.weaken
  rintro k d ⟨path,_,str,live,y,done,mt,fr⟩
  rw [done.ram] at fr
  have quiet : Span e sig (Quiet w e sig) j c k d := path.map fun _ _ _ _ _ q => q.1.1
  have update : Frame (Kept w) c.cpu.external (memStore c.cpu.external 0x62a9ec 31#32) :=
    Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩)
  have frame := update.trans (fr.mono fun _ hp => hp.1)
  have post := readyAfter out.ready quiet live (frame.mono fun _ => Kept.tables hw)
  have regs : d.cpu.GPR = y.regs := mt.regs
  refine ⟨⟨post,path,str,frame,out.saved.frame (frame.mono fun _ => Kept.saved hw)⟩,
    mt.pc.trans done.pc,?_,?_,?_,?_,?_,?_⟩
  · rw [regs]; exact (done.keep 4 (by decide) (by decide)).trans out.sp
  · rw [regs]; exact (done.keep 5 (by decide) (by decide)).trans out.bp
  · rw [regs]; exact done.keep 12 (by decide) (by decide)
  · rw [regs]; exact (done.keep 14 (by decide) (by decide)).trans out.zero
  · rw [regs,done.ax]
  · have hit : Inside Inputs 0x62a9ec 4 := by direct_guard []
    rw [fr.load (n := 32) (hit.mono fun _ hp => Inputs.stable hw hp)]
    exact memLoad_memStore_of_le _ _ rfl (by decide) _

theorem Tested.submitSet (out : Tested w e sig r 0x209b10 i b j c)
    (he : EnvValid c6iMetalLayout e) (tail : memLoad b.cpu.external 0x62a9e0 16 = 3)
    (reply : FlowCert.GroupsReply b.cpu.external)
    (copy : ∀ l, l < 64 → peek b.cpu.external (0x123fd60 + bump l) =
      peek b.cpu.external (bump (NicAdmin.slot 2) + bump l)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 23 j c (fun k d =>
      ∃ l z, Masked w e sig r j c l z ∧ Sent w e sig r 3 FlowCert.setGroupsReq l z k d) := by
  refine (out.mask he (supported reply copy)).bind (m := 17) ?_
  intro l z mid
  have count := (tailFrame out.ready.cpu.world mid.frame).trans
    ((tailFrame out.ready.cpu.world out.frame).trans tail)
  exact (setGroups he mid.ready mid.pc mid.sp mid.bp mid.saved count mid.value).weaken fun {_ _} next =>
    ⟨l,z,mid,next⟩

end Kernel.Proofs.Direct.NicExec.Features
