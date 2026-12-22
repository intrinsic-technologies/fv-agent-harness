import Kernel.Proofs.ScheduleRunParkInstallLog

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {pc ret : Addr}

theorem parkInstallIssue {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → Recorded e sig P j x y r)
    {R : Resume.Post}
    (env : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (text : inText b.cpu.RIP) (skip : Registry.PC.skip b)
    (rx : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (step : ∀ {j a}, SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Matches (view b) (view a) → a.cpu.MXCSR = b.cpu.MXCSR →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig j) a) →
      a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc →
      ∃ c o, Edge e sig j a c o ∧ Recorded e sig P j a c o ∧ ParkInstallEffect e sig j a c o ∧
        R (j+1) c ∧ Resume.Carries sig j a c) :
    Resume.PlanCost e sig (ParkInstallTick e sig P) 1 k b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,state,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,edge,check,effect,post,carry⟩ := step ha sa keep data mt mx fr clear
      (fun eq => rx (mt.pc.symm.trans eq))
    exact ⟨c,o,edge,⟨⟨check,fun eq => skip (mt.pc.symm.trans eq)⟩,effect⟩,post,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have no : Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments (ip.symm ▸ text) go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have fp : c.cpu.MXCSR = a.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have before : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => rx (ip.symm.trans eq)
    refine ⟨_,c,p.trip.detour ⟨⟨pause (.enter p) before,no⟩,.pause h.world (.enter p) away⟩
        ⟨⟨pause (.leave p) (Registry.PC.Journal.entered p),?_⟩,.pause h.world (.leave p) ?_⟩,
      ⟨p.ready,p.kernel sa,keep.trans kept,data.trans p.data,mt.trans res,fp.trans mx,
        fr.trans p.trip.restore.frame⟩,p.consumes⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem parkInstallRet {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → Recorded e sig P j x y r)
    (retired : ∀ {j x y r}, SlotModel.Retirement w e sig j x y r Form.ret → Recorded e sig P j x y r)
    (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (rx : pc ≠ FsRun.lm.rxCopyEntryPc)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ParkInstallTick e sig P) 1 k b
      (fun _ c => StartRet w e b ret c) := by
  refine parkInstallIssue pause env h state (ip.symm ▸ inst.bytes.1)
    (fun eq => skip (ip.symm.trans eq)) (fun eq => rx (ip.symm.trans eq)) ?_
  intro j a ha sa ka da mt mx fr clear away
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
  refine ⟨c,o,edge,retired r,.clean ha clear away (ret_stable r) issue.log,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,(r.mxcsrOf (fun _ => rfl)).trans mx,
      out.pc.trans word,?_,?_,out.flags,fr.trans (ret_stable r)⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl other
    simp at other
    rw [regs]
    simp [View.put,Ne.symm other,view]

end Kernel.Proofs.Direct.RunGuardCold
