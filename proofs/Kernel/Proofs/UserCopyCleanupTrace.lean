import Kernel.Proofs.UserCopyReleaseTrace
import Kernel.Proofs.UserCopyParkSwitch
import Kernel.Proofs.RunGuardPhysicalCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.UserMap (ReloadWrite ReloadEvent reload_issue reload_write trap_reload_step)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16}

open Kernel.Proofs.Direct.CopyGuard (WithNoEntry NoEntry)
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)

theorem reloadOnceU (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Direct.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (WithNoEntry (Event w e sig)) 1 k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Direct.Matches {x with pc := 0x2074ef} (view c)) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Direct.Matches x (view a))
    ⟨ready,back,seg,.refl _,.refl _,.refl _,mt⟩ ?_ ?_
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ blocked
    have hz := ha.raise (sig t)
    have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have ar : a.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) ma.regs).trans arg
    obtain ⟨c,o,edge,checked,hc,bc,kc,dc,cs,ss,mc,carry⟩ :=
      trap_reload_step ha ba (.refl (view a)) ip ar (keep.root.trans root) clear
    have caches : Trap.Caches a c :=
      ⟨fun h => cs.trans h,fun h => ss.trans h,fun _ h => ss.trans h⟩
    have out : Direct.Matches {x with pc := 0x2074ef} (view c) :=
      ⟨mc.pc,mc.regs.trans ma.regs,mc.flags.trans ma.flags,ma.mem.trans mc.ordinary.mem⟩
    exact ⟨c,o,edge,⟨.reload (reload_write ha ip ar (keep.root.trans root) clear edge checked),
      by rw [ip]; unfold NoEntry; decide⟩,
      ⟨hc,bc,sa.transfer cs ss,keep.trans kc,data.trans dc,cache.trans caches,out⟩,carry⟩
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have text : inText a.cpu.RIP := ip.symm ▸ Direct.Schedule.encoded_cr3.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have enter := Trap.Interruption.enter p
    have leave := Trap.Interruption.leave p
    have stableBytes := stable ha.world
    refine ⟨_,c,p.trip.detour
      ⟨.regular ?_,by rw [ip]; unfold NoEntry; decide⟩
      ⟨.regular ?_,by rw [p.trip.delivery.rip]; unfold NoEntry; decide⟩,
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView.ordinary⟩,p.consumes⟩
    · refine ⟨⟨⟨⟨enter.guarded stableBytes,⟨fun _ => text,ha.masked⟩⟩,enter.mxcsr⟩,?_⟩,?_,.inl enter⟩
      · unfold Registry.PC.skip; rw [ip]; decide
      · rw [ip]; decide
    · refine ⟨⟨⟨⟨leave.guarded stableBytes,FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩
      · unfold Registry.PC.skip; rw [p.trip.delivery.rip]; decide
      · rw [p.trip.delivery.rip]; decide

theorem clearOnceU (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) :
    Resume.PlanCost e sig (WithNoEntry (ClearTick w e sig)) 1 k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        Direct.Matches ⟨0x200ff7,b.cpu.GPR,(view b).flags,
          memStore b.cpu.external 0x20d1f0 0xffffffff#32⟩ (view c)) := by
  let x : View := {view b with pc := 0x200fed}
  have start : Direct.Matches x (view b) := ⟨pc,rfl,rfl,.refl _⟩
  have fixed : ∀ p, ClearBytes p → Resume.StableByte w p :=
    fun _ hp => Direct.Inputs.stable h.ready.world hp.input
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Direct.Matches x (view a))
    ⟨h.ready,h.memory.trap,h.seg,.refl _,.refl _,.refl _,start⟩ ?_ ?_
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ blocked
    have hz := ha.raise (sig t)
    have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    have ip : a.cpu.RIP = 0x200fed := ma.pc
    obtain ⟨guard',eq⟩ := ip200fed.stable ma SlotModel.currentSlot
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      Trap.ordinary (op := Form.legacyStoreImm32 (.rip 0xc1f9) 0xffffffff) ha ba clear
        (ip.symm ▸ Trap.Site.ofSlot ip200fed) guard'
    have same := ret.mxcsrOf Registry.PC.Mx.unchanged
    obtain ⟨_,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    have ctrl : RunControl a := ⟨fun _ => ip.symm ▸ ip200fed.bytes.1,ha.masked⟩
    have log : storesAt e (raiseSignal (sig t) a) = (Write.store 0x20d1f0 0xffffffff#32).journal :=
      issue.log
    have logSafe : Avoids ClearBytes (storesAt e (raiseSignal (sig t) a)) := log.symm ▸ clearStore
    refine ⟨c,o,edge,⟨⟨⟨⟨⟨⟨⟨.inr ⟨_,ret⟩,issue.guarded svc fixed clearStore⟩,ctrl⟩,same⟩,
      ?_⟩,?_,.inr logSafe⟩,.inr ⟨ip,log,res.ordinary.mem⟩⟩,by rw [ip]; unfold NoEntry; decide⟩,
      ⟨post,after,ret.segments sa,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        ⟨res.pc,res.regs,res.flags,
          (ma.mem.storeBoth 0x20d1f0 0xffffffff#32).trans res.ordinary.mem⟩⟩,carry⟩
    · unfold Registry.PC.skip
      rw [ip]
      decide
    · rw [ip]
      decide
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x200fed := ma.pc
    have text : inText a.cpu.RIP := ip.symm ▸ ip200fed.bytes.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have enter := Trap.Interruption.enter p
    have leave := Trap.Interruption.leave p
    have inputs : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
      fun _ hp => Direct.Inputs.stable ha.world hp
    refine ⟨_,c,p.trip.detour
      ⟨?_,by rw [ip]; unfold NoEntry; decide⟩
      ⟨?_,by rw [p.trip.delivery.rip]; unfold NoEntry; decide⟩,
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView.ordinary⟩,p.consumes⟩
    · refine ⟨⟨⟨⟨⟨enter.guarded fixed,⟨fun _ => text,ha.masked⟩⟩,enter.mxcsr⟩,?_⟩,
        ?_,.inl enter⟩,.inl ⟨enter,enter.stable.mono inputs⟩⟩
      · unfold Registry.PC.skip
        rw [ip]
        decide
      · rw [ip]
        decide
    · refine ⟨⟨⟨⟨⟨leave.guarded fixed,FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,
        ?_,.inl leave⟩,.inl ⟨leave,leave.stable.mono inputs⟩⟩
      · unfold Registry.PC.skip
        rw [p.trip.delivery.rip]
        decide
      · rw [p.trip.delivery.rip]
        decide

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

copy_no_replay Kernel.Proofs.CopyExit [
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.otherSites => Kernel.Proofs.Direct.CopyGuard.otherSites,
  Kernel.Proofs.Direct.RunGuardCold.ScanLog.followTrap => Kernel.Proofs.Direct.CopyGuard.followTrap,
  Kernel.Proofs.Direct.RunGuardCold.parkSwitchTrace => Kernel.Proofs.Direct.CopyGuard.parkSwitchTrace,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.reloadOnce => Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.reloadOnceU,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.clearOnce => Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.clearOnceU
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c : PlatformState} {s i : Fin 16} {a ad ret : Addr}

theorem orphanTrace (h : SlotModel.ReleaseVisit w e sig i i ad ret k b j c)
    (he : EnvValid c6iMetalLayout e) (ha : ExitStack ad) (old : UserState.Image b.cpu.external)
    (field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (WithNoEntry (CleanupEvent w e sig)) (cleanupCost b.cpu.external i i) j c
      (fun l d => Span e sig (CleanupStep w e sig) k b l d ∧ Span e sig (Tick w e sig) j c l d ∧
        j + cleanupCost b.cpu.external i i ≤ l ∧ SlotModel.ProcessRun.OrphanEntry w e i ad ret b d) :=
  Kernel.Proofs.CopyExit.Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical.orphanTrace
    h he ha old field

end Kernel.Proofs.Direct.CopyGuard
