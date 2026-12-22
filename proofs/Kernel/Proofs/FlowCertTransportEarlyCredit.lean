import Kernel.Proofs.FlowCertTransportEarlyMask
import Kernel.Proofs.NicExecFeatureCredit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec
open NicExec.Features (Sent tailFrame)
open NicExec.Features (Tested Paid)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {r : Regs}

theorem payKept (out : Tested w e sig r 0x209b9a i b j c) (he : EnvValid c6iMetalLayout e)
    (base : b.cpu.GPR[12] = 0xb2d05e00) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4)
    (state : NicBar.EventState 0 false c) (active : c.nic.dev.resetting = false)
    (groups : c.nic.dev.ctrl.groups = 0x1f) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) 1 j c (Paid w e sig r j c) := by
  have hx : (view c).reg 12 = 0xb2d05e00 := out.base.trans base
  have p := NicBar.ip209b9a.plan (i := j) (sig := sig) he out.ready out.pc hx
  apply (pcHistory (Bar.protectCost p out.ready.cpu.world out.ready.cpu.free
    (fun eq => NicBar.ip209b9a.notExec (out.pc.symm.trans eq))
    (fun eq => Bar.firstNotRx NicBar.ip209b9a (out.pc.symm.trans eq)))).weaken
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

theorem submitMtuKept (out : Tested w e sig r 0x209b9a i b j c) (he : EnvValid c6iMetalLayout e)
    (base : b.cpu.GPR[12] = 0xb2d05e00) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4)
    (state : NicBar.EventState 0 false c) (active : c.nic.dev.resetting = false)
    (groups : c.nic.dev.ctrl.groups = 0x1f) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 18 j c (fun k d =>
      ∃ l z, Paid w e sig r j c l z ∧ Sent w e sig r 4 FlowCert.setMtuReq l z k d) := by
  have bar := payKept out he base tail state active groups
  refine Resume.PlanCost.bind (n := 1) (m := 17)
    (bar.map (Q := Kept (NicAdmin.ReadCheck w e sig)) fun _ _ _ _ _ chk =>
      chk.relabel (.inr (.inr (.inr chk.logged.1)))) ?_
  intro l z mid
  have req := setMtuKept (i := l) (sig := sig) he mid.credit.result.ready mid.pc mid.sp mid.bp mid.saved mid.tail
  exact (req.map (Q := Kept (NicAdmin.ReadCheck w e sig)) fun _ _ _ _ _ chk =>
    chk.relabel (.inl chk.logged.1)).weaken fun next => ⟨l,z,mid,next⟩

end Kernel.Proofs.Direct.NetRun.Early
