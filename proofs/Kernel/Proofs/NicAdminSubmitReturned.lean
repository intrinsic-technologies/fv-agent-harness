import Kernel.Proofs.NicAdminSubmitSaved
import Kernel.Proofs.NicAdminReturn
import Kernel.Proofs.NicExecDirectionBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000
boundary_direction NicAdmin.Submit.timeout
boundary_direction NicAdmin.Submit.finish
end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {s a ret dst : Addr} {i j h : Nat} {u : View}

structure CallReturned (w : InitialWorld) (e : PlatformEnv) (s a dst ret : Addr) (h : Nat)
    (b y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  pc : y.cpu.RIP = ret
  sp : y.cpu.GPR[4] = s+(8 : Addr)
  keep : KeepsRegs [0,1,2,4,6,7,8] b.cpu.GPR y.cpu.GPR
  tail : memLoad y.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 (h+1)
  strings : StringStep b y
  frame : Frame (ReturnKept w s a dst) b.cpu.external y.cpu.external
  ok : y.cpu.GPR[0].setWidth 32 ≠ 0 → Accepted y.cpu.external dst h ∧
    ∀ j < 64, peek y.cpu.external (dst + bump j) = peek y.cpu.external (bump (slot h) + bump j)
  answer : y.cpu.GPR[0].setWidth 32 ≠ 0 → DmaRun.Answer h y.nic.dev y.cpu.external

theorem CallReturned.accepted (out : CallReturned w e s a dst ret h b y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) : Accepted y.cpu.external (bump (slot h)) h :=
  (out.ok ax).1.copied fun j hj => (out.ok ax).2 j (by omega)

theorem CallReturned.clean (out : CallReturned w e s a dst ret h b y)
    (hh : h < 13) (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) :
    y.nic.dev.adminHead = h+1 ∧ y.nic.dev.ctrl.failed = false ∧
      y.nic.dev.ctrl.adminTail = none :=
  (out.answer ax).accepted hh (out.accepted ax)

theorem PollSaved.close (pre : PollSaved w e s a dst ret h b x)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y)
    (str : StringStep x y) (live : Live.Ready w e y)
    (out : Result s ret b.cpu.GPR (view x) u) (mt : Matches u (view y))
    (fr : Frame (Resume.StableByte w) u.ram y.cpu.external)
    (success : u.regs[0].setWidth 32 ≠ 0 → Accepted y.cpu.external dst h ∧
      (∀ n < 64, peek y.cpu.external (dst + bump n) =
        peek y.cpu.external (bump (slot h) + bump n)) ∧ DmaRun.Answer h y.nic.dev y.cpu.external) :
    CallReturned w e s a dst ret h b y := by
  have regs : y.cpu.GPR = u.regs := mt.regs
  have stable : Frame (Resume.StableByte w) x.cpu.external y.cpu.external := by
    rw [out.ram] at fr
    exact fr
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1.1
  have ready := ready_quiet pre.ready live quiet
    (stable.mono fun _ hp => Inputs.stable live.cpu.world (Inputs.tables hp))
  have mem : Inside Workspace 0x62a9e0 2 := by direct_guard []
  refine ⟨ready,mt.pc.trans out.pc,by rw [regs]; exact out.sp,by rw [regs]; exact out.keep,
    (stable.load (n := 16) (mem.mono fun _ hp => Inputs.stable live.cpu.world (.inl hp))).trans
      pre.tail,pre.strings.trans str,pre.frame.trans (stable.mono fun _ hp => hp.1.1),?_,?_⟩
  · rw [regs]
    exact fun yes => ⟨(success yes).1,(success yes).2.1⟩
  · rw [regs]
    exact fun yes => (success yes).2.2

theorem PollSaved.timeoutPlan (pre : PollSaved w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (low : ret.toNat < 2^30)
    (ip : x.cpu.RIP = 0x209f16) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 9 i x
      (fun _ y => CallReturned w e s a dst ret h b y ∧ y.cpu.GPR[0] = 0) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.timeout (x := view x)
    hs low ip pre.sp pre.saved pre.keep
  have plan := StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).weaken
  rintro j y ⟨path,_,str,live,u,⟨done,zero⟩,mt,fr⟩
  have regs : y.cpu.GPR = u.regs := mt.regs
  refine ⟨pre.close path str live done mt fr ?_,by rw [regs,zero]⟩
  exact fun nz => (nz (by rw [zero]; rfl)).elim

theorem PollSaved.finishPlan (pre : PollSaved w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (low : ret.toNat < 2^30)
    (ip : x.cpu.RIP = 0x209eef) (si : x.cpu.GPR[6] = dst) (buf : ReplyBuffer s dst)
    (tag : x.cpu.GPR[8] = bump h) (hh : h < 13) (answer : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (copy : ∀ n < 64, peek x.cpu.external (dst + bump n) =
      peek x.cpu.external (bump (slot h) + bump n)) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) (Check.cost x.cpu.external dst h + 8) i x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  have area := buf.inside hs
  have ident : x.cpu.GPR[8].setWidth 32 = BitVec.ofNat 32 h := by
    rw [tag,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  have bx : x.cpu.GPR[3].setWidth 32 = 1 := by rw [pre.owner]; rfl
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.finish (x := view x)
    hs low ip pre.sp pre.saved pre.keep si (area.mono fun _ hp => .inl hp) bx ident hh
  have plan := StringStep.guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).weaken
  rintro j y ⟨path,_,str,live,u,⟨done,ok⟩,mt,fr⟩
  refine pre.close path str live done mt fr ?_
  intro yes
  have steps := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ q => .inl q.1
  obtain ⟨post,acq⟩ := answer.through pre.ready.dma (pollSpan pre.ready.dma steps) poll
  have stack : Frame Workspace x.cpu.external y.cpu.external := by
    rw [done.ram] at fr
    exact fr.mono fun _ hp => Inputs.stable live.cpu.world (.inl hp)
  have good : Accepted x.cpu.external dst h := by
    have checked := ok yes
    rw [done.ram] at checked
    exact checked
  refine ⟨good.copied (fun n hn => (stack _ (area.byte n (by omega))).symm),?_,post⟩
  have whole : Inside DmaRun.AcqArea (bump (slot h)) 64 := by
    simpa [bump] using DmaRun.acq_inside h 0 64 (by decide)
  intro n hn
  exact (stack _ (area.byte n hn)).trans ((copy n hn).trans (acq _ (whole.byte n hn)).symm)

end Kernel.Proofs.Direct.NicAdmin.Submit
