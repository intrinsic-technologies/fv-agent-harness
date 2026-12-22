import Kernel.Proofs.NicExecFeaturePlan
import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.NicBarControlSpan
import Kernel.Proofs.ColdGuardPagingNicReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Features
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i j k : Nat} {r : Regs}

structure Paid (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (j : Nat) (c : PlatformState) (k : Nat) (d : PlatformState) : Prop where
  credit : NicBar.Credit w e sig 0x209ba6 (.imm 16) 0 j c k d
  pc : d.cpu.RIP = 0x209ba6
  sp : d.cpu.GPR[4] = 0x123fd60
  bp : d.cpu.GPR[5] = 0x123fe80
  saved : NicAdmin.Attr.Saved r d.cpu.external
  tail : memLoad d.cpu.external 0x62a9e0 16 = 4
  path : Span e sig (PC.protect (NicBar.Checked w e sig)) j c k d
  strings : StringStep c d
  frame : Frame (NicAdmin.Protected w) c.cpu.external d.cpu.external
  control : NicBar.ControlRun 0 false e sig j c k d
  credits : d.nic.dev.ctrl.credits = 16

theorem Tested.pay (out : Tested w e sig r 0x209b9a i b j c) (he : EnvValid c6iMetalLayout e)
    (base : b.cpu.GPR[12] = 0xb2d05e00) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4)
    (state : NicBar.EventState 0 false c) (active : c.nic.dev.resetting = false)
    (groups : c.nic.dev.ctrl.groups = 0x1f) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) 1 j c (Paid w e sig r j c) := by
  have hx : (view c).reg 12 = 0xb2d05e00 := out.base.trans base
  apply (NicBar.ip209b9a.planPC (i := j) (sig := sig) he out.ready out.pc hx).history.weaken
  rintro k d ⟨path,_,post⟩
  have credit : NicBar.Credit w e sig 0x209ba6 (.imm 16) 0 j c k d := post.credit (by decide) rfl
  obtain ⟨ctrl,paid⟩ := credit.control state active (.inl (by rw [groups]; decide)) (by decide)
  obtain ⟨_,_,_,_,_,_,stable,_,ret⟩ := post.last
  have frame : Frame (NicAdmin.Protected w) c.cpu.external d.cpu.external :=
    (stable.mono fun _ hp => hp.1).trans (ret.frame.mono fun _ hp => hp.2)
  have hw := post.ready.cpu.world
  have keep : ∀ p, Inputs p → NicAdmin.Protected w p :=
    fun p hp => ⟨Inputs.stable hw hp,NicBar.regionOutside hw p (.inl (.inr (.inr hp)))⟩
  have hit : Inside Inputs 0x62a9e0 2 := by direct_guard []
  refine ⟨credit,post.pc,by rw [post.regs,out.sp],by rw [post.regs,out.bp],
    out.saved.frame (frame.mono ?_),
    (frame.load (n := 16) (hit.mono keep)).trans ((tailFrame hw out.frame).trans tail),
    path,StringStep.through path (fun _ _ _ _ h => .bar h.1),frame,ctrl,paid⟩
  intro p hp
  apply keep
  left
  unfold Window at hp
  unfold Workspace
  omega

theorem Tested.submitMtu (out : Tested w e sig r 0x209b9a i b j c) (he : EnvValid c6iMetalLayout e)
    (base : b.cpu.GPR[12] = 0xb2d05e00) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4)
    (state : NicBar.EventState 0 false c) (active : c.nic.dev.resetting = false)
    (groups : c.nic.dev.ctrl.groups = 0x1f) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 18 j c (fun k d =>
      ∃ l z, Paid w e sig r j c l z ∧ Sent w e sig r 4 FlowCert.setMtuReq l z k d) := by
  have bar := out.pay he base tail state active groups
  refine Resume.PlanCost.bind (n := 1) (m := 17)
    (bar.map (Q := PC.protect (NicAdmin.ReadCheck w e sig)) fun _ _ _ _ _ chk =>
      ⟨.inr (.inr (.inr chk.1)),chk.2⟩) ?_
  intro l z mid
  have req := setMtu (i := l) (sig := sig) he mid.credit.result.ready mid.pc mid.sp mid.bp mid.saved mid.tail
  exact (req.map (Q := PC.protect (NicAdmin.ReadCheck w e sig)) fun _ _ _ _ _ chk =>
    ⟨.inl chk.1,chk.2⟩).weaken fun next => ⟨l,z,mid,next⟩

end Kernel.Proofs.Direct.NicExec.Features
