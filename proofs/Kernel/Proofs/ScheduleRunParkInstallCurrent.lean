import Kernel.Proofs.ScheduleRunParkInstallSpecial

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

open Schedule (StartDetail StartLog)
open SlotModel.Schedule (AtRestore Locals owner current setCurrent ip201fba)
open SlotModel.SysTransition (slotNum)
open NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i : Fin 16}

abbrev parkCurrentOp := SlotModel.Form.store32X 0x44 6 (.rip 0xb22f)

theorem parkCurrentEffect {x : View} (pc : x.pc = 0x201fba) (src : x.regs[14] = slotNum i) :
    parkCurrentOp.guard x ∧ ∀ s, parkCurrentOp.eval x s =
      ⟨0x201fc1,x.regs,x.flags,.store 0x20d1f0 ((slotNum i).setWidth 32)⟩ := by
  obtain ⟨ip,regs,flags,m⟩ := x
  change ip = 0x201fba at pc
  subst ip
  refine ⟨SlotModel.currentSlot,?_⟩
  intro _
  rw [← src]
  rfl

theorem parkCurrentFrame {m n : Ram} (fr : Frame Inputs (setCurrent m i) n) :
    Frame ParkAccounts m n := by
  refine Frame.trans ?_ (fr.mono fun _ hp => PassiveBytes.input (.inr hp))
  unfold setCurrent
  apply Frame.afterWrite _ _ _ (.refl _) (by decide)
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold ParkAccounts SlotModel.NanoTime.Sys.clockBytes NetRun.BudgetBytes Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem parkWriteCurrent (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x201fba) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (owned : owner b.cpu.external = (slotNum i).setWidth 32) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, AtRestore i (setCurrent b.cpu.external i) y ∧
          Matches y (view c)) := by
  refine parkInstallIssue StartLog.pause env h s (pc.symm ▸ ip201fba.bytes.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; decide
  intro j a ha sa ka da mt _ _ clear away
  have atSite : a.cpu.RIP = 0x201fba := mt.pc.trans pc
  have idx : a.cpu.GPR[14] = slotNum i := (congrArg (·[14]) mt.regs).trans saved.idx
  have site : SlotModel.Site a.cpu.RIP parkCurrentOp := atSite.symm ▸ ip201fba
  obtain ⟨guard,eff⟩ := parkCurrentEffect (x := view a) atSite idx
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary ha clear site guard
  have r : SlotModel.Retirement w e sig j a c o parkCurrentOp :=
    ⟨ha,sa.segments,clear,site,guard,tracked,t,issue,svc⟩
  rw [eff] at issue res
  have free := SlotModel.Schedule.Journal.control
    (a := 0x20d1f0) (v := (slotNum i).setWidth 32) (by decide)
  have kept := SlotModel.SysTransition.issueFrame issue ha.world svc
    (fun _ hp => Registry.PC.Journal.kept_input hp) free.2
  have fr : Frame Inputs (setCurrent a.cpu.external i) c.cpu.external := res.mem
  have after : current c.cpu.external = (slotNum i).setWidth 32 :=
    (fr.load (n := 32) (SlotModel.currentSlot.mono fun _ hp => hp.input)).trans
      (read_back _ _ _ rfl (by decide))
  have mem : Frame Inputs (setCurrent b.cpu.external i) c.cpu.external :=
    (mt.mem.storeBoth 0x20d1f0 ((slotNum i).setWidth 32)).trans fr
  refine ⟨c,o,edge,⟨.kernel (.inr ⟨_,r⟩),⟨⟨fun _ => site.bytes.1,ha.masked⟩,
    ?_,kept.mono (fun _ hp => .inl hp),kept.mono (fun _ hp => .inr hp),?_⟩⟩,
    ⟨⟨kept.mono (fun _ row => .inr (NetRun.DenialVisit.rowFileBytes row)),
      fun _ pc _ _ => by rw [atSite] at pc; exact absurd pc (by decide)⟩,
      away,parkCurrentFrame fr,.inr ⟨i,atSite,idx,issue.log,after⟩⟩,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,
      ⟨0x201fc1,b.cpu.GPR,b.cpu.RFLAGS,setCurrent b.cpu.external i⟩,
      ⟨rfl,sp,saved,rfl,read_back _ _ _ rfl (by decide),?_⟩,
      ⟨res.pc,res.regs.trans mt.regs,res.flags.trans mt.flags,mem⟩⟩,carry⟩
  · rw [issue.log]
    exact free.1
  · rw [r.mxcsrOf (fun _ => rfl)]
    exact id
  · unfold owner setCurrent
    rw [read_past _ _ _ _ _ (by decide)]
    exact owned

end Kernel.Proofs.Direct.RunGuardCold
