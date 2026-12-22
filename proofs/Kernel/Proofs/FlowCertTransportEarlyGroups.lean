import Kernel.Proofs.NicExecFeatures
import Kernel.Proofs.FlowCertTransportEarlyHost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec
open NicExec.Features (Sent tailFrame)
open FlowCert (FeatureCall FeatureEntry getGroupsReq setGroupsReq setMtuReq)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

early_guard FlowCert.getGroupsGuard
early_guard FlowCert.setGroupsGuard
early_guard FlowCert.setMtuGuard

variable {q : FlowCert.FeatureReq} {r : Regs}

theorem featureEntryKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : Guard n (view b) (FeatureCall q (view b)))
    (lo : 0x1220000 ≤ q.sp) (sep : q.sp + 8 ≤ q.src) (hi : q.src + 64 ≤ 0x123fff8) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) n i b (fun _ c => FeatureEntry w e q b c) := by
  apply (followGuard (sig := sig) (i := i) he h cert).weaken
  rintro _ c ⟨live,y,done,hc,kept⟩
  exact FeatureEntry.ofCall live done hc kept lo sep hi

theorem getGroupsEntryKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209a8e) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 15 i b
      (fun _ c => FeatureEntry w e getGroupsReq b c) :=
  featureEntryKept he h (Checked.FlowCert.getGroupsGuard pc sp bp) (by decide) (by decide) (by decide)

theorem setGroupsEntryKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209b2a) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (ax : b.cpu.GPR[0] = 0x1f) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 17 i b
      (fun _ c => FeatureEntry w e setGroupsReq b c) :=
  featureEntryKept he h (Checked.FlowCert.setGroupsGuard pc sp bp ax) (by decide) (by decide) (by decide)

theorem setMtuEntryKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209ba6) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 17 i b
      (fun _ c => FeatureEntry w e setMtuReq b c) :=
  featureEntryKept he h (Checked.FlowCert.setMtuGuard pc sp bp) (by decide) (by decide) (by decide)

theorem featureSendKept (ready : NicBar.Ready w e b) (saved : NicAdmin.Attr.Saved r b.cpu.external)
    (tail : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h)
    (bound : h < 13) (stack : q.sp = 0x123fd58) (bp : q.bp = 0x123fe80)
    (lo : 0x123fd60 ≤ q.src) (hi : q.src+64 ≤ 0x123fe60)
    (plan : Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b
      (fun _ c => FlowCert.FeatureEntry w e q b c)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) n i b (Sent w e sig r h q i b) := by
  apply (pcHistory plan).weaken
  rintro j c ⟨path,_,entry⟩
  have hw := ready.cpu.world
  have frame : Frame (NicExec.Features.Kept w) b.cpu.external c.cpu.external := by
    apply entry.frame.mono
    intro a hp
    refine ⟨hp.1,?_⟩
    have outside := hp.2.1
    unfold Window at outside
    unfold FlowCert.FeatureReq.outside Window
    omega
  have guards : Span e sig (Guarded w e sig) i b j c := path.map fun _ _ _ _ _ edge => edge.1
  have post := readyAfter ready (guards.map fun _ _ _ _ _ edge => edge.1) entry.live
    (frame.mono fun _ => NicExec.Features.Kept.tables hw)
  have s : bump q.sp = 0x123fd58 := by rw [stack] <;> rfl
  have a : (bump q.src).toNat = q.src := addr_nat (by omega)
  refine ⟨⟨post,path,StringStep.feature guards entry,frame,
    saved.frame (frame.mono fun _ => NicExec.Features.Kept.saved hw)⟩,entry,
    ⟨post,.inl rfl,entry.pc,entry.sp.trans s,entry.rdi,?_,?_,
      (tailFrame hw frame).trans tail,bound,?_,?_⟩,
    entry.rsi,entry.dx,entry.cx,entry.bp.trans bp,
    entry.regs 12 (by decide) (by decide),entry.regs 14 (by decide) (by decide)⟩
  · rw [a]; omega
  · rw [a]; exact lo
  · rw [← s]; exact entry.ret.read
  · intro k hk
    have di : (view c).reg 7 = bump q.src := entry.rdi
    rw [← di]
    exact entry.command k hk

theorem getGroupsKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209a8e) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) (tail : memLoad b.cpu.external 0x62a9e0 16 = 2) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 15 i b
      (Sent w e sig r 2 FlowCert.getGroupsReq i b) :=
  featureSendKept ready saved tail (by decide) rfl rfl (by decide) (by decide)
    (getGroupsEntryKept he ready.toReady pc sp bp)

theorem setGroupsKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209b2a) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) (tail : memLoad b.cpu.external 0x62a9e0 16 = 3)
    (ax : b.cpu.GPR[0] = 0x1f) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 17 i b
      (Sent w e sig r 3 FlowCert.setGroupsReq i b) :=
  featureSendKept ready saved tail (by decide) rfl rfl (by decide) (by decide)
    (setGroupsEntryKept he ready.toReady pc sp bp ax)

theorem setMtuKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209ba6) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : NicAdmin.Attr.Saved r b.cpu.external) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 17 i b
      (Sent w e sig r 4 FlowCert.setMtuReq i b) :=
  featureSendKept ready saved tail (by decide) rfl rfl (by decide) (by decide)
    (setMtuEntryKept he ready.toReady pc sp bp)

end Kernel.Proofs.Direct.NetRun.Early
