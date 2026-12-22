import Kernel.Proofs.RunGuardPhysicalUnmapJournal
import Kernel.Proofs.RunGuardPhysicalReleasePlan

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

inductive Event (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop
  | regular : ScanLog.TrapTick UnmapJournal.kept w e sig k a c o → Event w e sig k a c o
  | reload : ReloadWrite w e sig k a c o → Event w e sig k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem stable (hw : valid w) (p : Addr) (hp : UnmapJournal.kept p) : Resume.StableByte w p :=
  Trap.Inputs.stable hw hp.input

theorem Event.frame (h : Event w e sig k b c o) :
    Frame UnmapJournal.kept b.cpu.external c.cpu.external := by
  cases h with
  | regular hit => exact hit.control.1.1.1.2.2
  | reload wr => exact wr.frame.mono (stable wr.world)

theorem Event.rx (h : Event w e sig k b c o) : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases h with
  | regular hit => exact hit.rx
  | reload wr => rw [wr.pc]; decide

theorem Event.event (h : Event w e sig k b c o) : ReloadEvent w e sig k b c o := by
  cases h with
  | regular hit => exact .trap hit.control.1.1.1.1
  | reload wr => exact .write wr

theorem Event.unmap (h : Event w e sig k b c o) (edge : Edge e sig k b c o) :
    UnmapTick w e sig model k b c o := by
  have frame := h.frame.mono (Q := Registry.PC.Journal.kept) fun _ hp => .inl (.inl hp)
  cases h with
  | regular hit =>
    obtain ⟨⟨step,safe,_⟩,ctrl⟩ := hit.control.1.1
    exact ⟨Direct.UserMap.CheckedUnmap.trap step ctrl,frame,safe,hit.control.2⟩
  | reload wr =>
    obtain ⟨ready,s,arg,root⟩ := wr.source
    let z := raiseSignal (sig k) b
    have ipZ : z.cpu.RIP = 0x2074ec := (congrArg View.pc (view_raise (sig k) b)).trans wr.pc
    have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s :=
      (congrArg (fun v : View => v.regs[7]) (view_raise (sig k) b)).trans arg
    have rootZ := (SlotModel.Kept.raise b (sig k)).root.trans root
    have issue := reload_issue (ready.raise (sig k)) wr.clear ipZ argZ rootZ
    exact ⟨Direct.UserMap.CheckedUnmap.write ready wr.pc arg root wr.clear edge wr.toReloadChecked,
      frame,SlotModel.LoaderBoundary.beforeStore issue NicExec.SafeJournal.nil,fun eq => absurd (wr.pc.symm.trans eq) (by decide)⟩

theorem reloadOnce (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Direct.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (Event w e sig) 1 k b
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
    exact ⟨c,o,edge,.reload (reload_write ha ip ar (keep.root.trans root) clear edge checked),
      ⟨hc,bc,sa.transfer cs ss,keep.trans kc,data.trans dc,cache.trans caches,out⟩,carry⟩
  · rintro t a _ _ ⟨ha,ba,sa,keep,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have text : inText a.cpu.RIP := ip.symm ▸ Direct.Schedule.encoded_cr3.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    have enter := Trap.Interruption.enter p
    have leave := Trap.Interruption.leave p
    have stableBytes := stable ha.world
    refine ⟨_,c,p.trip.detour (.regular ?_) (.regular ?_),
      ⟨p.ready,p.backing ba,p.segments,keep.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView.ordinary⟩,p.consumes⟩
    · refine ⟨⟨⟨⟨enter.guarded stableBytes,⟨fun _ => text,ha.masked⟩⟩,enter.mxcsr⟩,?_⟩,?_,.inl enter⟩
      · unfold Registry.PC.skip; rw [ip]; decide
      · rw [ip]; decide
    · refine ⟨⟨⟨⟨leave.guarded stableBytes,FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,?_,.inl leave⟩
      · unfold Registry.PC.skip; rw [p.trip.delivery.rip]; decide
      · rw [p.trip.delivery.rip]; decide

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
