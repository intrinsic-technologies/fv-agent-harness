import Kernel.Proofs.DmaRunPublish
import Kernel.Proofs.DmaRunReport
import Kernel.Proofs.ConsoleRunFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {r : Regs} {p : Addr}

theorem ReadyBoot.guarded (a : ReadyBoot e sig b k x) (hb : Booted pin w e b)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k true)
    (path : Span e sig (NicExec.Guarded w e sig) k x j y)
    (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external) :
    ReadyBoot e sig b j y ∧ Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) j true := by
  have flag := Console.Report.flagFrame (fr.mono fun p hp => (Console.Report.fieldsStable hb.1 p hp).1)
  exact ⟨a.quiet hb (path.map fun _ _ _ _ _ hit => hit.1)
    (fr.mono fun _ hp => Inputs.stable hb.1 (RunService.counter_input hp)),
    status.through a.tx.state a.tx.cover a.active.scheduled.dma path
      (fun _ _ _ _ _ hit => Console.quiet_bar hit.1) flag⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem saved_stable (hw : valid w) (hp : Window 0x123ffa8 56 p) : Resume.StableByte w p := by
  apply Inputs.stable hw
  unfold Window at hp
  unfold Inputs Workspace
  omega

theorem ReadyBoot.afterJump (a : ReadyBoot e sig b k x) (hb : Booted pin w e b)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) k true)
    (path : Span e sig (NicExec.Guarded w e sig) k x j y)
    (live : Live.Ready w e y) (pc : y.cpu.RIP = 0x208ed0) (regs : y.cpu.GPR = x.cpu.GPR)
    (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (NicExec.Guarded w e sig) 5 j y (fun l z =>
      NicExec.AtReport w e sig b x r true 5 l z ∧ ReadyBoot e sig b l z) := by
  obtain ⟨ready,online⟩ := a.guarded hb status path fr
  have fields : Frame Console.Report.NicFields x.cpu.external y.cpu.external :=
    fr.mono fun p hp => (Console.Report.fieldsStable hb.1 p hp).1
  have count : memLoad y.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 :=
    fields.load (n := 16) (Console.Report.fieldsArea.sub 26 2 (by decide))
  have stack := saved.frame (fr.mono fun _ hp => saved_stable hb.1 hp)
  apply (ready.reportOnline hb.2.1 hb live pc (by rw [regs]; exact sp)
    online stack (by rw [count]; exact bound)).weaken
  rintro l z ⟨out,done⟩
  have prev : Frame (NicExec.Preserved w) x.cpu.external y.cpu.external :=
    fr.mono fun _ hp => hp.1
  exact ⟨⟨out.live,out.pc,out.sp,out.ret,out.code,out.count,out.status,out.before,out.saved,
    prev.trans out.frame⟩,done⟩

theorem published_inputs (out : NicExec.FlagResult w e sig 0x209407 0x209411 1 k x j y)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    y.cpu.GPR[4] = 0x123fe90 ∧ NicExec.Saved r y.cpu.external ∧
    (memLoad y.cpu.external 0x62a9e0 16).toNat ≤ 11 := by
  have hw := out.ready.cpu.world
  have stable : Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x62a9d8 4 p)
      x.cpu.external y.cpu.external :=
    ((NicExec.flagKeep x.cpu.external 1).mono fun _ hp => hp.2).trans
      (out.stable.mono fun _ hp => hp.1)
  refine ⟨by rw [out.regs,sp],saved.frame (stable.mono ?_),?_⟩
  · intro p hp
    refine ⟨saved_stable hw hp,?_⟩
    unfold Window at *
    omega
  · have count : memLoad y.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 := by
      apply stable.load
      refine ⟨by decide,by decide,?_⟩
      intro p lo hi
      simp only [BitVec.reduceToNat] at lo hi
      have field : Console.Report.NicFields p := by unfold Console.Report.NicFields Window; omega
      refine ⟨(Console.Report.fieldsStable hw _ field).1,?_⟩
      unfold Window
      omega
    rw [count]
    exact bound

end Kernel.Proofs.Direct.DmaRun
