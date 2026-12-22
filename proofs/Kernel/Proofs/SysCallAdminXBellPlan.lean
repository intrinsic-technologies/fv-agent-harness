import Kernel.Proofs.DmaRunBellActive
import Kernel.Proofs.DmaRunPollCheck
import Kernel.Proofs.DmaRunPolling
import Kernel.Proofs.NicBarSlotKernel
import Kernel.Proofs.RunServiceUser
import Kernel.Proofs.RunServiceRuntime
import Kernel.Proofs.LiveSamplePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k : Nat} {o : StepObs}

inductive AqBellTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {a c : PlatformState} {o : StepObs} :
      a.cpu.RIP = 0x209e14 → NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 i a c o →
      AqBellTick w e sig i a c o
  | enter {i : Nat} {a d c : PlatformState} {o r : StepObs} :
      a.cpu.RIP = 0x209e14 → KernelPause w e sig i a d c o r → AqBellTick w e sig i a d o
  | leave {i : Nat} {a d c : PlatformState} {o r : StepObs} :
      a.cpu.RIP = 0x209e14 → KernelPause w e sig i a d c o r → AqBellTick w e sig (i+1) d c r

theorem AqBellTick.kernel (s : AqBellTick w e sig i a c o) : NicBar.KernelChecked w e sig i a c o := by
  cases s with
  | issue _ done => exact .inr ⟨_,_,_,done⟩
  | enter _ p => exact .inl (.enter p)
  | leave _ p => exact .inl (.leave p)

theorem aqBellPlanAt (handler : KernelHandler w e sig) (high : HighCert.Ready w e c)
    (state : KernelState c) (maps : NicBar.Tables c.cpu.external c.cpu.CR3)
    (mem : NicBar.Backed c.cpu.external) (ip0 : c.cpu.RIP = 0x209e14)
    (reg0 : (view c).reg 1 = NicBar.ptr Reg.aqDb) :
    Resume.PlanCost e sig (fun k u v obs => AqBellTick w e sig k u v obs ∧
      (KernelInterruption w e sig k u v obs ∨
        Span e sig (KernelInterruption w e sig) i c k u ∧ Matches (view c) (view u) ∧
        NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k u v obs)) 1 i c
      (NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 i c) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k u => Span e sig (KernelInterruption w e sig) i c k u ∧
      HighCert.Ready w e u ∧ KernelState u ∧ Kept c u ∧ DataKept c u ∧
      Matches (view c) (view u) ∧ Frame (Resume.StableByte w) c.cpu.external u.cpu.external)
    ⟨.zero _ _,high,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k u _ _ ⟨pauses,rd,kd,kp,dk,mt,fr⟩ blocked
    have hu : NicBar.SlotReady w e u := ⟨rd.toReady,kd.segments,maps.kept kp,
      mem.through high.world pauses (fun _ _ _ _ irq => irq.live)⟩
    let x := raiseSignal (sig k) u
    have hx := hu.raise (sig k)
    have raised := rd.raise (sig k)
    have clear : ¬ Resume.Pending x := fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have ip : u.cpu.RIP = 0x209e14 := mt.pc.trans ip0
    have reg : (view u).reg 1 = NicBar.ptr Reg.aqDb := by
      rw [View.reg,mt.regs]
      exact reg0
    have atPc : x.cpu.RIP = 0x209e14 := (congrArg View.pc (view_raise (sig k) u)).trans ip
    have atReg : (view x).reg 1 = NicBar.ptr Reg.aqDb := by rw [view_raise]; exact reg
    obtain ⟨t,issue⟩ := NicBar.slot209e14.issue hx.live clear hx.maps hx.mem atPc atReg
    have edge : Edge e sig k u (complete e x t).1 (complete e x t).2 := issue.step.retire
    have done : NicBar.SlotRetirement w e sig 0x209e16 Reg.aqDb 0 k u
        (complete e x t).1 (complete e x t).2 :=
      ⟨hu,clear,⟨_,_,NicBar.slot209e14,ip,reg⟩,t,issue,rfl,rfl⟩
    have same : Matches (view c) (view x) := by rw [view_raise]; exact mt
    have ev : (complete e x t).1.cpu.Current_Event = x.cpu.Current_Event :=
      congrArg (·.Current_Event) issue.fixed
    have post := issue.readySlot hx
    have result : NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 i c (k+1) (complete e x t).1 :=
      ⟨issue.highSlot raised post,(kd.raise _).fixed issue.fixed,
       kp.trans ((Kept.raise u _).trans (issue.keptSlot hx.live)),
       dk.trans ((DataKept.raise u _).trans (.fixed issue.fixed)),post.maps,post.mem,
       issue.raw.pc,issue.raw.regs.trans same.regs,issue.raw.flags.trans same.flags,
       k,u,_,rfl,pauses,mt,fr,edge,done⟩
    exact ⟨_,_,edge,⟨.issue ip done,.inr ⟨pauses,mt,done⟩⟩,result,fun pending => ev.symm.trans pending⟩
  · rintro k u _ _ ⟨pauses,rd,kd,kp,dk,mt,fr⟩ go
    have ip : u.cpu.RIP = 0x209e14 := mt.pc.trans ip0
    obtain ⟨d,v,o,r,p⟩ := handler rd.toReady kd.segments (ip.symm ▸ NicBar.slot209e14.text) go
    obtain ⟨post,keep,res⟩ := (HighCert.phase p).resume rd kd.segments
    exact ⟨_,v,p.trip.detour ⟨.enter ip p,.inl (.enter p)⟩
      ⟨.leave ip p,.inl (.leave p)⟩,
      ⟨pauses.trans p.kernelDetour.span,post,p.kernel kd,kp.trans keep,dk.trans p.data,
        mt.trans res.direct,fr.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunService (Active Held Reading)
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x : PlatformState} {k h : Nat} {live : List RxCompletion} {cmd : DestroyCommand}

theorem Idle.aqBellPlan (pre : Idle (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (cover : CoveredPrefix e sig b k)
    (a : Active e sig b h live k x) (ready : NicBar.SlotReady w e x)
    (handler : SlotModel.KernelHandler w e sig) (high : SlotModel.HighCert.Ready w e x)
    (state : SlotModel.KernelState x)
    (ip : x.cpu.RIP = 0x209e14) (reg : (view x).reg 1 = NicBar.ptr Reg.aqDb)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index + 1))
    (pending : Pending cmd (post x.nic.dev cmd)) (data : NetRun.Destroy.Bytes cmd x.cpu.external) :
    Resume.PlanCost e sig (fun t u v o => SlotModel.NetRow.AqBellTick w e sig t u v o ∧
      RunService.Preserves e sig t u v o) 1 k x
      (NicBar.KernelResult w e sig 0x209e16 Reg.aqDb 0 k x) := by
  apply (SlotModel.NetRow.aqBellPlanAt (i := k) handler high state ready.maps ready.mem ip reg).map
  rintro l z y o edge ⟨tick,evidence⟩
  refine ⟨tick,?_⟩
  rcases evidence with irq | ⟨path,mt,slot⟩
  · exact .interrupt irq.interruption irq.replays
  have start := a.scheduled.actual
  have normal := path.map (Q := KernelData) (fun _ _ _ _ _ irq => by
    refine ⟨irq.priv.1,?_⟩
    rw [irq.live.quiet.2.2]
    intro _ mem
    contradiction)
  obtain ⟨before,same⟩ := pre.through hb start cover normal
  have scheduled := a.scheduled.through path
  have empty : x.nic.dev.ctrl.adminTail = none := by rw [← start]; exact pre.empty
  have current := LivePoll.idle empty a.programmed a.rxReady.toProgrammed a.rxReady.cqId
  have checks := path.map (Q := AcqCheck e sig) fun _ _ _ _ _ irq =>
    AcqCheck.replayed (w := w) ⟨irq.interruption,irq.replays⟩
  have inputs := (acq_through a.scheduled.dma empty checks (.live current)).2.2
  have read : z.nic.dev.ctrl.readRequest = none := by
    rw [← scheduled.actual]
    exact before.history.read
  have viewEq := congrArg (fun d => adminView (post d cmd)) same
  have progress : Progress (post x.nic.dev cmd) (post z.nic.dev cmd) := ⟨read,fun _ _ => viewEq⟩
  have now := progress_pending progress pending (tail := cmd.index + 1) rfl
  have val : (NicBar.Source.reg 0).value (view z) = BitVec.ofNat 32 (cmd.index+1) := by
    simp only [NicBar.Source.value,View.reg,mt.regs]
    exact tail
  have store := slot.ram
  rw [val] at store
  exact scheduled.teardown edge cmd store (by rw [← scheduled.actual]; exact before.empty)
    now.head (now.owed scheduled.dma (data.frame inputs))

end Kernel.Proofs.Direct.DmaRun
