import Kernel.Proofs.FlowCertProtected
import Kernel.Proofs.RegistryPCFlowSites
import Kernel.Proofs.RegistryPCGuard
import Kernel.Proofs.FlowCertGuardCalls
import Kernel.Proofs.FlowCertHostScheduled
import Kernel.Proofs.FlowCertScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {sig : SignalSchedule}
variable {i head : Nat} {src : Addr}

theorem nicPagesProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (start : DmaCold.Ready b) (back : DmaBacked b.cpu.external)
    (pc : b.cpu.RIP = 0x208dcb) (sp : b.cpu.GPR[4] = 0x123fe90) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (1+2065*32) i b (fun _ c => Cleared w e b c) := by
  have init : Reset b b := ⟨start,rfl,rfl⟩
  apply (followProtected (sig := sig) (i := i) (reset w b) he h init back
    (PC.Checked.FlowCert.nicPagesPath (x := view b) pc sp)).weaken
  rintro j c ⟨post,next,back',y,done,matchView,kept⟩
  have result : Reset b c := next
  have regs : c.cpu.GPR = y.regs := matchView.regs
  obtain ⟨f,hf⟩ := done.flags
  refine ⟨post,result.ready,back',result.nic,result.cursor,matchView.pc.trans done.pc,
    by rw [regs]; exact done.bx,by rw [regs]; exact done.sp,by rw [regs]; exact done.regs,
    ⟨f,matchView.flags.trans hf⟩,?_,?_⟩
  · intro p hp
    have outside : ¬ NmiFrameBytes awsInterruptProfile p := by
      rw [InterruptFrame.inside]
      unfold Window at hp
      omega
    exact (kept p outside).trans (done.clear p hp)
  · exact fun p hp => (kept p hp.1).trans (done.frame p hp.2)

theorem hostSetupProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cold : DmaCold.Ready b) (back : DmaBacked b.cpu.external)
    (pc : b.cpu.RIP = 0x2098e2) (sp : b.cpu.GPR[4] = 0x123fd60)
    (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 208 i b (fun _ c => HostEntry w e b c) := by
  have init : Reset b b := ⟨cold,rfl,rfl⟩
  apply (followProtected (sig := sig) (i := i) (reset w b) he h init back
    (PC.Checked.FlowCert.hostPath (x := view b) h.cpu.code pc sp bp)).weaken
  rintro _ c ⟨live,next,back',y,done,hc,kept⟩
  have result : Reset b c := next
  have regs : c.cpu.GPR = y.regs := hc.regs
  refine ⟨live,result.ready,back',result.nic,result.cursor,hc.pc.trans done.pc,
    by rw [regs]; exact done.sp,by rw [regs]; exact done.bp,
    by rw [regs]; exact done.rdi,by rw [regs]; exact done.rsi,
    by rw [regs]; exact done.dx,by rw [regs]; exact done.cx,
    by rw [regs]; exact done.regs,?_,?_,?_,?_⟩
  · apply done.cmd.frame hc.mem (by decide)
    intro p hp
    left
    unfold Workspace
    unfold Window at hp
    omega
  · apply done.ret.frame hc.mem
    intro j hj
    left
    unfold Workspace
    rw [addr_sum _ _ (by simp; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · exact done.host.frame (kept.mono fun _ hp => AdminInput.scratch (.inr (.inr hp)))
  · exact fun p hp => (kept p hp.1).trans (done.frame p hp.2)

theorem adminCopyAt (stage : Phase w) (keeps : stage.kept = AdminKept w)
    (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (quiet : stage.pre b) (back : DmaBacked b.cpu.external) (pc : b.cpu.RIP = 0x209de0)
    (ax : b.cpu.GPR[0] = Tx.adminSqEntryAddr head) (cx : b.cpu.GPR[1] = 1)
    (di : b.cpu.GPR[7] = src) (safe : Inside Workspace src 64) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (5*15) i b
      (fun _ c => AdminCopied w e src head b c) := by
  apply (followProtected (sig := sig) (i := i) stage he h quiet back
    (PC.Checked.FlowCert.adminCopyPath (x := view b) pc ax cx di safe)).weaken
  rintro _ c ⟨live,_,back',y,done,hc,kept⟩
  rw [keeps] at kept
  have regs : c.cpu.GPR = y.regs := hc.regs
  obtain ⟨f,hf⟩ := done.flags
  refine ⟨live,back',hc.pc.trans done.pc,by rw [regs]; exact done.index,
    by rw [regs]; exact done.regs,⟨f,hc.flags.trans hf⟩,?_,?_,?_⟩
  · exact fun j lo hi => (kept _ (.inr (adminInput head hi))).trans
      (done.byte safe h.cpu.present lo hi)
  · exact (done.mem.stable (adminInside head)).trans (kept.mono fun _ hp => .inl hp)
  · exact fun p hp => (kept p (.inr hp.1)).trans (done.mem.frame p hp.2)

theorem adminCopyProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (quiet : AdminQuiet b) (back : DmaBacked b.cpu.external) (pc : b.cpu.RIP = 0x209de0)
    (ax : b.cpu.GPR[0] = Tx.adminSqEntryAddr head) (cx : b.cpu.GPR[1] = 1)
    (di : b.cpu.GPR[7] = src) (safe : Inside Workspace src 64) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (5*15) i b
      (fun _ c => AdminCopied w e src head b c) :=
  adminCopyAt (adminPhase w) rfl he h quiet back pc ax cx di safe

theorem queueClearProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (quiet : AdminQuiet b) (back : DmaBacked b.cpu.external) (pc : b.cpu.RIP = 0x209fb0)
    (ax : b.cpu.GPR[0] = 0) (cx : b.cpu.GPR[1] = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (4*128) i b
      (fun _ c => QueueCleared w e b c ∧ AdminQuiet c) := by
  apply (followProtected (sig := sig) (i := i) (adminPhase w) he h quiet back
    (PC.Checked.FlowCert.queueClearPath (x := view b) pc ax cx)).weaken
  rintro _ c ⟨live,post,back',y,done,hc,kept⟩
  refine ⟨?_,post⟩
  have regs : c.cpu.GPR = y.regs := hc.regs
  obtain ⟨f,hf⟩ := done.flags
  refine ⟨live,back',hc.pc.trans done.pc,by rw [regs]; exact done.index,
    by rw [regs]; exact done.regs,⟨f,hc.flags.trans hf⟩,?_,?_,?_⟩
  · exact fun j hj => (kept _ (.inr (queueInput hj))).trans (done.byte hj)
  · exact (done.mem.stable queueInside).trans (kept.mono fun _ hp => .inl hp)
  · exact fun p hp => (kept p (.inr hp.1)).trans (done.mem.frame p hp.2)

theorem attributesProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x208e20) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 13 i b (fun _ c => AttributeEntry w e b c) := by
  apply (PC.followGuard (sig := sig) (i := i) he h
    (PC.Checked.FlowCert.setupAttributesGuard (x := view b) pc sp bp)).weaken
  rintro _ c ⟨live,y,done,hc,kept⟩
  exact attributeEntry live done hc kept

theorem queueSetupProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (quiet : AdminQuiet b) (back : DmaBacked b.cpu.external) (pc : b.cpu.RIP = 0x209fc3)
    (sp : b.cpu.GPR[4] = 0x123fdf0) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 19 i b (fun _ c =>
      QueueEntry w e b c ∧ DmaBacked c.cpu.external ∧ Frame AdminInput b.cpu.external c.cpu.external) := by
  apply (followProtected (sig := sig) (i := i) (adminPhase w) he h quiet back
    (.ofGuard (PC.Checked.FlowCert.queueSetupGuard (x := view b) pc sp bp))).weaken
  rintro _ c ⟨live,_,back',y,done,hc,kept⟩
  refine ⟨queueEntry live done hc (kept.mono fun _ hp => .inl hp),back',?_⟩
  intro p hp
  refine (kept p (.inr hp)).trans ?_
  rw [done.ram]
  apply queueStackFrame
  unfold AdminInput Window at hp
  unfold queueOutside Window
  omega

theorem queueClearSetupProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (quiet : AdminQuiet b) (back : DmaBacked b.cpu.external) (pc : b.cpu.RIP = 0x209fb0)
    (ax : b.cpu.GPR[0] = 0) (cx : b.cpu.GPR[1] = 0)
    (sp : b.cpu.GPR[4] = 0x123fdf0) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (4*128+19) i b (fun _ c =>
      RssZero c.cpu.external ∧ DmaBacked c.cpu.external ∧
      ∃ d, QueueCleared w e b d ∧ QueueEntry w e d c ∧ Frame AdminInput d.cpu.external c.cpu.external) := by
  apply (queueClearProtected (sig := sig) (i := i) he h quiet back pc ax cx).bind (m := 19)
  rintro j d ⟨cleared,post⟩
  have ds := (cleared.regs 4 (by decide) (by decide)).trans sp
  have db := (cleared.regs 5 (by decide) (by decide)).trans bp
  apply (queueSetupProtected (sig := sig) (i := j) he cleared.live post cleared.backed cleared.pc ds db).weaken
  rintro _ c ⟨call,back',kept⟩
  exact ⟨RssZero.frame cleared.zero kept,back',d,cleared,call,kept⟩

end Kernel.Proofs.Direct.FlowCert
