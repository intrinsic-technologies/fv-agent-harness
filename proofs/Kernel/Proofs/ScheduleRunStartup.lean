import Kernel.Proofs.ScheduleRunFxSelected
import Kernel.Proofs.ScheduleRunIretReady
import Kernel.Proofs.RegistryReturnPlan
import Kernel.Proofs.ScheduleRunSwitchCall
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry (LaunchStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

structure StartCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  launch : LaunchStep w e sig k b c o
  log : MacLog.Replays e (raiseSignal (sig k) b)
  priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {o : StepObs} {pc ret : Addr} {n : Nat}

theorem StartCheck.kernel (s : SlotModel.KernelChecked w e sig k b c o) :
    StartCheck w e sig k b c o :=
  ⟨.inl s,s.replays,s.priv⟩

theorem StartCheck.control (s : Control w e sig k b c o)
    (log : MacLog.Replays e (raiseSignal (sig k) b)) (post : SlotModel.Ready w e c) :
    StartCheck w e sig k b c o :=
  ⟨.inr s,log,s.ready.core.priv,post.core.priv⟩

theorem StartCheck.run (s : StartCheck w e sig k b c o) : RunEdge w e sig k b c o :=
  .live s.launch.live

theorem StartCheck.outside (s : StartCheck w e sig k b c o) :
    Frame (SlotModel.NanoTime.outside w) b.cpu.external c.cpu.external := by
  rcases s.launch with (pause | ⟨_,ret⟩) | ctrl
  · exact pause.stable.mono fun _ hp => hp.1
  · obtain ⟨_,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig k) b).2.2.2.2.1] at cpu
    exact (cpu.mono fun _ hp => hp.2).trans (svc.frame.mono fun _ hp => hp.1.2)
  · exact ctrl.frame.mono fun _ hp => hp.1.2

theorem start_issue_at {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → P j x y r)
    {R : Resume.Post}
    (env : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (text : inText b.cpu.RIP) (skip : Registry.PC.skip b)
    (step : ∀ {j a}, SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Matches (view b) (view a) → a.cpu.MXCSR = b.cpu.MXCSR →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig j) a) →
      ∃ c o, Edge e sig j a c o ∧ P j a c o ∧
        R (j+1) c ∧ Resume.Carries sig j a c) :
    Resume.PlanCost e sig (Registry.PC.protect P) 1 k b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,state,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,edge,check,post,carry⟩ := step ha sa keep data mt mx fr clear
    exact ⟨c,o,edge,⟨check,fun eq => skip (mt.pc.symm.trans eq)⟩,post,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have no : Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments (ip.symm ▸ text) go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have fp : c.cpu.MXCSR = a.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have before : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have entered : RunControl d := by
      refine ⟨?_,?_⟩
      · intro _
        rw [p.trip.delivery.rip]
        exact ⟨by decide,by decide⟩
      · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
        exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
    exact ⟨_,c,Registry.PC.detour p.trip no (pause (.enter p) before) (pause (.leave p) entered),
      ⟨p.ready,p.kernel sa,keep.trans kept,data.trans p.data,mt.trans res,fp.trans mx,
        fr.trans p.trip.restore.frame⟩,p.consumes⟩

structure StartRet (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (ret : Addr)
    (c : PlatformState) : Prop where
  ready : SlotModel.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  data : SlotModel.DataKept b c
  mxcsr : c.cpu.MXCSR = b.cpu.MXCSR
  pc : c.cpu.RIP = ret
  sp : c.cpu.GPR[4] = b.cpu.GPR[4] + 8
  keep : KeepsRegs [4] b.cpu.GPR c.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem start_ret_at {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → P j x y r)
    (retired : ∀ {j x y r}, SlotModel.Retirement w e sig j x y r Form.ret → P j x y r)
    (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Registry.PC.protect P) 1 k b
      (fun _ c => StartRet w e b ret c) := by
  refine start_issue_at pause env h state (ip.symm ▸ inst.bytes.1) (fun eq => skip (ip.symm.trans eq)) ?_
  intro j a ha sa ka da mt mx fr clear
  have loc : a.cpu.RIP = pc := mt.pc.trans ip
  have site : SlotModel.Site a.cpu.RIP Form.ret := loc.symm ▸ inst
  have guard : Form.ret.guard (view b) := ⟨stack,word.symm ▸ low⟩
  obtain ⟨g,eq⟩ := site.stable mt guard
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary ha clear site g
  have r : SlotModel.Retirement w e sig j a c o Form.ret :=
    ⟨ha,sa.segments,clear,site,g,tracked,t,issue,svc⟩
  rw [eq] at res
  have out := (mt.apply _).trans res
  have regs : c.cpu.GPR = (view b).put 4 ((view b).sp + 8) := out.regs
  refine ⟨c,o,edge,retired r,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,(r.mxcsrOf (fun _ => rfl)).trans mx,
      out.pc.trans word,?_,?_,out.flags,fr.trans (ret_stable r)⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

theorem start_ret_for {P : Check}
    (kernel : ∀ {j x y r}, SlotModel.KernelChecked w e sig j x y r → P j x y r)
    (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Registry.PC.protect P) 1 k b
      (fun _ c => StartRet w e b ret c) :=
  start_ret_at (fun p _ => kernel (.inl p)) (fun r => kernel (.inr ⟨_,r⟩))
    env h state inst ip skip stack word low

end Kernel.Proofs.Direct.Schedule
