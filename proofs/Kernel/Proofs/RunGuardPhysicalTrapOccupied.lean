import Kernel.Proofs.RunGuardPhysicalReclaimOccupied
import Kernel.Proofs.RunGuardPhysicalTrapWaiting

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.FaultDispatch (Context Resources ExitStack ExitMachine CleanupStep cleanupCost
  IdleControl idle_scan exitLive)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.FaultDispatch.PrepCleanup.Physical (CleanupEvent orphanTrace)
open SlotModel.FaultDispatch.OrphanScan
open SlotModel.ProcessRun (releaseCost exitStatus OrphanEntry)
open SlotModel.SysTransition (BadStart)
open SlotModel.Schedule (scanFirst)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

open NetRun.DenialVisit (Waiting)
open SlotModel.Schedule (stateWord IdleOutside)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y f g z u c : PlatformState} {k l m t : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

abbrev TrapReapOccupied (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (g : PlatformState) (i : Fin 16) :=
  WithOccupied e sig (TrapReapEvent w e sig g i)

theorem TrapReapOccupied.release (tick : ReleaseTraceTick w e sig g i k x y o) :
    TrapReapOccupied w e sig g i k x y o :=
  ⟨.release tick,.ofRoles (tick.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))⟩

theorem TrapReapOccupied.unmap (hw : valid w) (tick : CleanupEvent w e sig k x y o) :
    TrapReapOccupied w e sig g i k x y o :=
  ⟨.unmap tick,.ofRoles ((tick.frame hw).mono fun _ hp => .inl (.inl hp))⟩

theorem TrapReapOccupied.orphan (tick : Occupied.SafeTrapTick w e sig k x y o) :
    TrapReapOccupied w e sig g i k x y o :=
  ⟨.orphan tick.physical,tick.action.zombieBefore tick.parents⟩

theorem TrapReapOccupied.pop (tick : ScanLog.TrapTick Registry.PC.ReapJournal.kept w e sig k x y o) :
    TrapReapOccupied w e sig g i k x y o :=
  ⟨.pop tick,.ofRoles (tick.control.1.1.1.2.2.mono fun _ hp => .inl (.inl hp))⟩

theorem TrapReapOccupied.scan (hw : valid w) (tick : ParkScanTick w e sig (some 0) k x y o) :
    TrapReapOccupied w e sig g i k x y o :=
  ⟨.scan tick,.ofRoles ((tick.frame hw).mono fun _ hp => .inl (.inl hp))⟩

theorem trapRejectReleaseOccupied (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (exit : BadStart i (view f) (view g)) (sel : SlotModel.Trap.Selected w e i g)
    (res : Resources i g.cpu.external)
    (field : memLoad g.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (TrapReapOccupied w e sig g i)
      (releaseCost (view g) i 0x123ff00 + cleanupCost g.cpu.external i i) m g
      (TrapSweep w e sig i m g) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have release := SlotModel.ProcessRun.releaseTrace (k := m) (sig := sig)
    (ad := 0x123ff00) (ret := 0x200dc1) he sel exit.pc exit.sp exit.proc stack exit.ret res exit.current
  refine (release.history.map (Q := TrapReapOccupied w e sig g i)
    fun _ _ _ _ _ hit => TrapReapOccupied.release hit).bind (m := cleanupCost g.cpu.external i i) ?_
  rintro j c ⟨_,lo,visit,kept,span,used⟩
  apply ((orphanTrace visit he stack
    sel.image (visit.entry.cr3.trans field)).map (Q := TrapReapOccupied w e sig g i)
    fun _ _ _ _ _ hit => TrapReapOccupied.unmap hw hit).weaken
  rintro t z ⟨path,ticks,len,out⟩
  exact ⟨⟨j,c,visit,lo,kept,span,used,ticks,len⟩,path,out⟩

theorem trapScanOccupied (out : OrphanEntry w e i 0x123ff00 ret g z)
    (live : Transport.live ProcessRun.lm g i)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Occupied.SafeTrapTick w e sig)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) t z
      (fun _ u => ExitMachine w e u ∧ SlotModel.Trap.Caches z u ∧
        u.cpu.CR3 = c6iMetalLayout.kernelPml4 ∧ u.cpu.RIP = 0x201077 ∧
        u.cpu.GPR[4] = 0x123ff00 ∧ Frame Inputs
          (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g))) u.cpu.external) := by
  have src := out.machine
  have plan := Occupied.followTrapSafe (k := t) (sig := sig) (i := i) (code := exitStatus (view g))
    (SlotModel.Trap.handler he) src.ready src.memory.trap src.seg out.pc out.regs.proc
    out.regs.statusWord (orphanLive live out.roles)
  apply plan.history.weaken
  rintro n u ⟨path,_,ready,back,seg,keep,data,cache,_,y,⟨pc,regs,ram⟩,mt⟩
  have checked := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.physical.logged.1.1.1
  have mem : Frame Inputs
      (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g))) u.cpu.external := by
    have fr := mt.ordinary.mem
    rw [ram] at fr
    exact fr
  have tables := SlotModel.ProcessRun.Orphan.final_tables mem
  have eq : u.cpu.GPR = y.regs := mt.regs
  refine ⟨src.ordinary checked ready back seg keep data tables,cache,keep.root.trans out.root,
    mt.pc.trans pc,?_,mem⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans out.sp

theorem TrapSweep.returnOccupied (h : TrapSweep w e sig i m g t z)
    (hb : Booted pin w e b) (ctx : Context w e g) (exit : BadStart i (view f) (view g))
    (live : Transport.live ProcessRun.lm f i) :
    Resume.PlanCost e sig (TrapReapOccupied w e sig g i)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5) + 11) t z
      (TrapReaped w e sig i m g) := by
  have roles : Frame ProcessRun.RoleBytes f.cpu.external g.cpu.external :=
    exit.guards.mono fun _ hp => .inr hp
  have active : Transport.live ProcessRun.lm g i :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := g) roles i).mpr
      ((SlotModel.ProcessRun.Orphan.frame_live (c := f) (.refl _) i).mp live)
  refine ((trapScanOccupied (t := t) (sig := sig) h.out active hb.2.1).history.map (Q := TrapReapOccupied w e sig g i)
    fun _ _ _ _ _ hit => TrapReapOccupied.orphan hit).bind (m := 11) ?_
  rintro n u ⟨raw,lo,src,cache,root,pc,sp,mem⟩
  have scan := raw.map (Q := TrapScanStep w e sig) fun _ _ _ _ _ hit => hit.physical.logged
  have path := h.path.trans (scan.map fun _ _ _ _ _ hit => TrapScanStep.cleanup hit)
  have here := src.context ctx (h.out.caches.trans cache) (CleanupStep.dataBlock path)
  have cert := trapRejectPopTrace (u := u) exit h.out pc sp mem
  have plan := ScanLog.followTrap (P := Registry.PC.ReapJournal.kept) (sig := sig) (k := n) (SlotModel.Trap.handler hb.2.1)
    here.ready here.back here.segments
    (fun p hp => Inputs.stable hb.1 (NetRun.DenialVisit.Widen.input
      (fun _ => Registry.PC.Journal.kept_input) p hp)) (ScanLog.otherSites cert) (.refl _)
  apply (plan.history.map (Q := TrapReapOccupied w e sig g i) fun _ _ _ _ _ hit =>
    TrapReapOccupied.pop hit).weaken
  rintro q d ⟨steps,len,ready,back,_,keep,data,caches,_,y,⟨res,same⟩,mt⟩
  have tail := steps.map (Q := IdleControl w e sig) fun _ _ _ _ _ hit => hit.reapControl
  have pop := mt.mem
  rw [same] at pop
  have tables : Frame BootPT.area u.cpu.external d.cpu.external :=
    pop.mono fun _ hp => Inputs.tables hp
  have final := here.transfer ready back keep data (caches.cs here.cs) (caches.stack here.ss) tables
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  exact ⟨⟨t,z,n,u,h,scan,lo,mem,tail,len,pop⟩,final,keep.root.trans root,
    exitRestoreRoot (d := d) stack h.out (mem.trans pop),
    ⟨mt.pc.trans res.pc,by rw [mt.regs,res.sp],by rw [mt.regs,res.tf],
      (mt.mem.load (by direct_bounds)).trans res.ret⟩,
    exitLive (u := u) (f := d) h.out mem pop⟩

theorem TrapFailure.roundOccupied (h : TrapFailure w e sig b x i ret l f m g) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (TrapReapOccupied w e sig g i) n m g
      (ReapRound w e sig x i m g) := by
  have hb := h.src.boot
  have initial := (trapRejectReleaseOccupied (sig := sig) (m := m)
    hb.1 hb.2.1 h.exit h.selected h.releaseInput h.field)
  let cost := releaseCost (view g) i 0x123ff00 + cleanupCost g.cpu.external i i
  suffices ∃ extra, Resume.PlanCost e sig (TrapReapOccupied w e sig g i) (cost + extra) m g
      (ReapRound w e sig x i m g) by
    obtain ⟨extra,plan⟩ := this
    have pos := SlotModel.ProcessRun.positiveRelease (view g) i 0x123ff00
    exact ⟨cost + extra,by unfold cost; omega,plan⟩
  refine Cost.bindVariable initial ?_
  intro t z sweep
  have tail := sweep.returnOccupied hb h.ctx h.exit h.live
  obtain ⟨_,plan⟩ := Cost.bindVariable (S := ReapRound w e sig x i m g) tail (by
    intro q d reaped
    have round := trapRoundTrace (k := q) (sig := sig) hb.2.1 hb.1 reaped.ctx reaped.entry
      (scanFirst.none reaped.root.cur)
    refine ⟨_,(round.map (Q := TrapReapOccupied w e sig g i)
      fun _ _ _ _ _ hit => TrapReapOccupied.scan hb.1 (.inl hit)).weaken ?_⟩
    rintro k c ⟨steps,len,ctx,kept,data,caches,fr,tried⟩
    have le : alive c ≤ alive d :=
      ParkOutside.alive (fr.mono fun _ hp => idle_scan (ParkOutside.idle hp))
    exact ⟨q,d,reaped,steps,len,ctx,kept,data,caches,fr,Nat.lt_of_le_of_lt le (h.decrease reaped),
      tried⟩)
  exact ⟨_,plan⟩

theorem TrapFailure.afterRoundOccupied (h : TrapFailure w e sig b x i ret l f m g)
    (result : ReapRound w e sig x i m g k c) :
    ∃ cost, Resume.PlanCost e sig (TrapReapOccupied w e sig g i) cost k c
      (fun t z => RejectNext w e sig b x t z ∧
        Frame ParkOutside c.cpu.external z.cpu.external ∧ z.cpu.CPL = 0) := by
  obtain ⟨_,_,s,steps,_,ctx,keep,data,_,fr,smaller,tried⟩ := result
  have scan := (h.scan s).trapAt rfl (.inr rfl) steps ctx keep data (fr.mono fun _ hp => idle_scan hp)
  have facts := scan.parkFacts (fun _ no => nomatch no)
  rcases waitingEnd tried (fun _ lt => by omega) with
    ⟨n,_,retry⟩ | ⟨parked,pc,sp,stack⟩ | ⟨v,run,pop⟩
  · have plan := facts.retryTrace retry rfl
    refine ⟨_,(plan.map (Q := TrapReapOccupied w e sig g i) fun _ _ _ _ _ step =>
      TrapReapOccupied.scan scan.boot.1 step).weaken ?_⟩
    rintro _ _ ⟨mem,le,entry,before⟩
    exact ⟨.inl (.inr ⟨none,0x2071d0,false,0,n,_,entry,before,
      .inl (Nat.lt_of_le_of_lt le smaller)⟩),mem,entry.facts.ready.core.priv⟩
  · have plan := facts.pollTrace parked pc sp stack
    refine ⟨_,(plan.map (Q := TrapReapOccupied w e sig g i)
      fun _ _ _ _ _ step => TrapReapOccupied.scan scan.boot.1 step).weaken ?_⟩
    rintro _ _ ⟨mem,again⟩
    exact ⟨.inl (.inl again.visit),mem,again.ready.core.priv⟩
  have plan := trapPopTrace (k := k) (sig := sig) scan.boot.2.1 scan.boot.1 ctx pop
  refine ⟨9+13,(plan.map (Q := TrapReapOccupied w e sig g i)
    fun _ _ _ _ _ step => TrapReapOccupied.scan scan.boot.1 (.inl step)).bind (m := 13) ?_⟩
  rintro t z ⟨path,_,post,kept,dk,_,mem,pick⟩
  have frame : Frame IdleOutside c.cpu.external z.cpu.external := mem.mono fun _ hp => hp.1
  have next := scan.trapAt rfl (.inr rfl) path post kept dk frame
  have lt := Nat.lt_of_le_of_lt (rejectedFrameBound frame) smaller
  have approach := next.toFaultLoadTrace (cost := 13) (.inr rfl) post
    ((stateWord.frame mem v).trans run) pick.outer
    (ScanLog.Checked.SlotModel.Schedule.owner_empty pick next.owner)
  apply (approach.map (Q := TrapReapOccupied w e sig g i)
    fun _ _ _ _ _ step => TrapReapOccupied.scan scan.boot.1 (.inl step)).weaken
  intro j y out
  exact ⟨RejectNext.loaded lt out,
    (frame.trans out.1.frame).mono fun _ hp => ParkOutside.idle hp,out.1.state.ready.core.priv⟩

end Kernel.Proofs.Direct.RunGuardCold
