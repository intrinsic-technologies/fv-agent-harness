import Kernel.Proofs.NicBarNetAudit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.VisitProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k : Nat} {o : StepObs} {pc ret : Addr} {P : Check}

theorem pauseStep (irq : SlotModel.KernelInterruption w e sig k a c o)
    (hw : valid w) (p : P k a c o) (no : Registry.PC.skip a)
    (other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : Audited P k a c o :=
  ⟨⟨p,no⟩,other,irq.stable.mono fun _ hp => Inputs.stable hw (BudgetBytes.input hp)⟩

theorem start_issue_at {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → P j x y r)
    {R : Resume.Post}
    (env : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (text : inText b.cpu.RIP) (skip : Registry.PC.skip b)
    (other : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (step : ∀ {j a}, SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Matches (view b) (view a) → a.cpu.MXCSR = b.cpu.MXCSR →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig j) a) →
      ∃ c o, Edge e sig j a c o ∧ P j a c o ∧ Frame BudgetBytes a.cpu.external c.cpu.external ∧
        R (j+1) c ∧ Resume.Carries sig j a c) :
    Resume.PlanCost e sig (Audited P) 1 k b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,state,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,edge,check,counts,post,carry⟩ := step ha sa keep data mt mx fr clear
    exact ⟨c,o,edge,⟨⟨check,fun eq => skip (mt.pc.symm.trans eq)⟩,
      fun eq => other (mt.pc.symm.trans eq),counts⟩,post,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have no : Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments (ip.symm ▸ text) go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have fp : c.cpu.MXCSR = a.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have before : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have suspended : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    exact ⟨_,c,p.trip.detour
      (pauseStep (.enter p) h.world (pause (.enter p) before) no (fun eq => other (ip.symm.trans eq)))
      (pauseStep (.leave p) h.world (pause (.leave p) (Registry.PC.Journal.entered p))
        suspended.1 suspended.2),
      ⟨p.ready,p.kernel sa,keep.trans kept,data.trans p.data,mt.trans res,fp.trans mx,
        fr.trans p.trip.restore.frame⟩,p.consumes⟩

theorem start_ret_at {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → P j x y r)
    (retired : ∀ {j x y r}, SlotModel.Retirement w e sig j x y r Form.ret → P j x y r)
    (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (inst : SlotModel.Site pc Form.ret) (ip : b.cpu.RIP = pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (other : pc ≠ FsRun.lm.rxCopyEntryPc)
    (stack : Inside Inputs b.cpu.GPR[4] 8) (word : memLoad b.cpu.external b.cpu.GPR[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (Audited P) 1 k b
      (fun _ c => StartRet w e b ret c) := by
  refine start_issue_at pause env h state (ip.symm ▸ inst.bytes.1) (fun eq => skip (ip.symm.trans eq))
    (fun eq => other (ip.symm.trans eq)) ?_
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
  refine ⟨c,o,edge,retired r,(ret_stable r).mono (fun _ hp => Inputs.stable h.world (BudgetBytes.input hp)),
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,(r.mxcsrOf (fun _ => rfl)).trans mx,
      out.pc.trans word,?_,?_,out.flags,fr.trans (ret_stable r)⟩,carry⟩
  · rw [regs]; simp [View.put,View.sp,View.reg,view]
  · intro l hl away
    simp at away
    rw [regs]
    simp [View.put,Ne.symm away,view]

end Kernel.Proofs.Direct.NetRun.VisitProof
