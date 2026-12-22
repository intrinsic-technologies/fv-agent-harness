import Kernel.Proofs.FlowCertTransportEarlySetup
import Kernel.Proofs.FlowCertTransportEarlyFlow
import Kernel.Proofs.FlowCertProtectedCalls

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert (Dma dmaImm PageLoop pageInside)
open ZeroPage
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

nic_direction FlowCert.nicPagesPath

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.dmaEntryGuard
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.dmaRestoreGuard
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.pagesStartGuard
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.pageCallGuard
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.pageReturnGuard
early_guard FlowCert.setupAttributesGuard

variable {x y : View} {Q : View → Prop} {pc a : Addr} {n i k : Nat}

theorem GuardPath.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {j y}, j < limit → I j y → GuardPath cost y (I (j+1)))
    {j} (left : Nat) (count : j + left = limit) (h : I j x) :
    GuardPath (cost * left) x (I limit) := by
  induction left generalizing j x with
  | zero =>
    have eq : j = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem GuardPath.branch {cc : BitVec 4} {d : BitVec 8}
    (site : Site (LoaderBoundary.Direction.Marked Direct.Site) pc (Form.jcc cc d)) (dst fall : Addr)
    (hd : pc+2+d.signExtend 64 = dst) (hf : pc+2 = fall) (low : dst.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : GuardPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags)
      then dst else fall} Q) : GuardPath (n+1) x Q := by
  refine .noStore site ip ?_ (fun _ => rfl) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change GuardPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem dmaCyclePathKept (safe : Inside Dma a 4096) (hi : i < 512)
    (h : Loop a x i y) : GuardPath 4 y (Loop a x (i+1)) := by
  have pc : y.pc = 0x206f70 := h.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have bounds := safe.1
  have write : Inside Dma (a + BitVec.ofNat 64 (8*i)) 8 := safe.sub _ _ (by omega)
  apply GuardPath.atPc pc
  refine GuardPath.issue (.inr (ProbeSetup.atSite
    LoaderBoundary.Direction.Checked.FlowCert.dma206f70 (by decide))) rfl ?_ fun _ => ?_
  · simp [dmaImm,View.ea,View.reg,Disp.value,h.arg,h.index,scaled]
    exact write
  simp only [dmaImm]
  direct_normalize
  refine GuardPath.noStore (ProbeSetup.atSite LoaderBoundary.Direction.Checked.ZeroPage.ip206f78
    (by decide)) rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [h.index,bump_next]
  refine GuardPath.noStore (ProbeSetup.atSite LoaderBoundary.Direction.Checked.ZeroPage.ip206f7b
    (by decide)) rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [h.index,bump_next]
  refine GuardPath.branch (ProbeSetup.atSite LoaderBoundary.Direction.Checked.ZeroPage.ip206f82
    (by decide)) 0x206f70 0x206f84 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply GuardPath.done
  simp only [h.arg,scaled]
  obtain ⟨f,fl⟩ := h.flags
  have addr : (offset a i).toNat = a.toNat + 8*i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [h.arg]
  · simp
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (offset a j).toNat = a.toNat + 8*j := addr_sum _ _ (by omega)
      exact (h.filled j lt).past (offset a i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (offset a i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold Window; omega)

theorem dmaZeroPagePathKept (pc : x.pc = 0x206f40) (arg : x.regs[7] = a)
    (safe : Inside Dma a 4096) (st : x.regs[4] = 0x123fe88)
    (fetch : memLoad x.ram 0x123fe88 64 = 0x208ddf) :
    GuardPath 2060 x (Post 0x123fe80 0x208ddf a x) :=
  (GuardPath.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.dmaEntryGuard pc arg safe st)).bind (m := 2050) fun y en =>
    (GuardPath.iterate (Loop a y) (fun hi => dmaCyclePathKept safe hi) 512 rfl en.start).bind
      (m := 2) fun _ loop => .ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.dmaRestoreGuard safe st fetch en loop)

theorem pageStepPathKept (hk : k < 32) (h : PageLoop x k y) :
    GuardPath 2065 y (PageLoop x (k+1)) := by
  refine (GuardPath.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.pageCallGuard hk h)).bind (m := 2062) ?_
  intro z c
  have fetch : memLoad z.ram 0x123fe88 64 = 0x208ddf := by rw [c.ram,word64_at]; rfl
  exact (dmaZeroPagePathKept c.pc c.arg (pageInside hk) c.sp fetch).bind (m := 2) fun _ ret =>
    .ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.pageReturnGuard hk h c ret)

theorem nicPagesPathKept (pc : x.pc = 0x208dcb) (sp : x.regs[4] = 0x123fe90) :
    GuardPath (1+2065*32) x (PageLoop x 32) :=
  (GuardPath.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.pagesStartGuard pc sp)).bind fun _ h =>
    GuardPath.iterate (PageLoop x) (fun lt => pageStepPathKept lt) 32 rfl h

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {sig : SignalSchedule}

open FlowCert (DmaBacked Cleared Reset reset AttributeEntry attributeEntry)

variable [Kernel.Proofs.NetworkConfig]

theorem nicPagesKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (start : DmaCold.Ready b) (back : DmaBacked b.cpu.external)
    (pc : b.cpu.RIP = 0x208dcb) (sp : b.cpu.GPR[4] = 0x123fe90) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) (1+2065*32) i b (fun _ c => Cleared w e b c) := by
  have init : Reset b b := ⟨start,rfl,rfl⟩
  apply (followFlow (sig := sig) (i := i) (reset w b) he h init back
    (nicPagesPathKept (x := view b) pc sp)).weaken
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

theorem attributesKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x208e20) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 13 i b (fun _ c => AttributeEntry w e b c) := by
  apply (followGuard (sig := sig) (i := i) he h
    (Checked.FlowCert.setupAttributesGuard (x := view b) pc sp bp)).weaken
  rintro _ c ⟨live,y,done,hc,kept⟩
  exact attributeEntry live done hc kept

end Kernel.Proofs.Direct.NetRun.Early
