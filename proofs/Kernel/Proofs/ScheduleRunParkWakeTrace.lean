import Kernel.Proofs.ScheduleRunParkSwitchTrace
import Kernel.Proofs.ScheduleRunParkWakePair
import Kernel.Proofs.AssemblyPidVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (Rechecked roundSlot stateWord ip2085ea wakeOp wake_guard
  wake_eval wake_before wake_outside wakeRam WakeOutside wake_role wake_free
  ip2085e3 retry_rax_free stride)
open SlotModel.SysTransition (raxCell rax_nat rax_cell rax_inside)
open SlotModel.ProcessRun.Orphan (frame_live)
open Registry.PC.Journal (kept_input)
open ProcessRun (fieldAddr field_nat RoleStep lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def ParkWakeStore (v : Fin 16) (pc : Addr) (result : Addr) (d : Write) : Prop :=
  (pc = 0x2085e3 ∧ d = .store (raxCell v) result) ∨
  (pc = 0x2085ea ∧ d = .store (fieldAddr v 688) 1#32)

structure ParkWakeTick (v : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  step : ParkWake.Tick w e sig k a c o
  rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  outside : Frame (WakeOutside v) a.cpu.external c.cpu.external
  source : SlotModel.Trap.Interruption w e sig k a c o ∨
    (stateWord a.cpu.external v = 2 ∧ ∃ d, ParkWakeStore v a.cpu.RIP a.cpu.GPR[0] d ∧
      storesAt e (raiseSignal (sig k) a) = d.journal)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c x : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k first n : Nat} {v : Fin 16} {o : StepObs} {idle : Bool}

theorem ParkWakeTick.pause (hw : valid w) (pause : SlotModel.Trap.Interruption w e sig k a c o)
    (ctrl : RunControl a) (no : Registry.PC.skip a) (rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    ParkWakeTick v w e sig k a c o := by
  have h := ParkSwitchTick.pause (i := none) pause ctrl no rx
  have fr := h.root.1.2.1
  exact ⟨⟨.inl pause,ctrl,pause.beforeStore,RoleStep.frame (fr.mono fun _ hp => .inl hp),
    fr.mono (fun _ hp => .inr hp),no⟩,rx,
    pause.stable.mono (fun _ hp => Inputs.stable hw hp.1),.inl pause⟩

theorem ParkWakeTick.survives (hit : ParkWakeTick v w e sig k a c o)
    (hw : valid w) (q : Fin 16) (live : Transport.live lm c q) : Transport.live lm a q := by
  rw [frame_live (c := c) (.refl _) q] at live
  rw [frame_live (c := a) (.refl _) q]
  change stateWord c.cpu.external q = 1 ∨ stateWord c.cpu.external q = 2 at live
  change stateWord a.cpu.external q = 1 ∨ stateWord a.cpu.external q = 2
  rcases hit.source with irq | ⟨blocked,_⟩
  · have fr : Frame Inputs a.cpu.external c.cpu.external :=
      irq.stable.mono fun _ hp => Inputs.stable hw hp
    rw [stateWord.frame fr] at live
    exact live
  by_cases eq : q = v
  · subst q
    exact .inr blocked
  have same : stateWord c.cpu.external q = stateWord a.cpu.external q :=
    (ParkWake.other hit.outside eq).state
  rw [same] at live
  exact live

theorem ParkWakeTick.pid (hw : valid w)
    (hit : ParkWakeTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o)
    (old : NetRun.PidRun (traceWith e sig b) k) :
    NetRun.PidRun (traceWith e sig b) (k+1) := by
  refine old.kept hit.step.2.2.2.1 (hit.outside.mono ?_) (hit.survives hw) ?_
  · intro p hp
    unfold Window at hp
    exact ParkWake.low v (by omega) (by omega)
  apply ProcessParent.Step.of_fields
  · apply ChildBirth.Step.of_kept
    intro q used
    have held : Inside (WakeOutside v) (fieldAddr q 692) 4 := by
      have area := ProcessRun.role_inside q (off := 692) (by decide) (by decide)
      refine ⟨area.1,area.2.1,fun p lo hi =>
        ⟨.inl (ProcessRun.role_workspace (area.2.2 p lo hi)),?_⟩⟩
      have := field_nat q (off := 692) (by decide)
      have := rax_nat v
      have := field_nat v (off := 688) (by decide)
      unfold Window
      by_cases eq : q.val = v.val <;> omega
    refine ⟨?_,hit.outside.load (n := 32) held⟩
    rcases hit.source with irq | ⟨blocked,_⟩
    · have fr : Frame Inputs (traceWith e sig b k).cpu.external
          (traceWith e sig b (k+1)).cpu.external :=
        irq.stable.mono fun _ hp => Inputs.stable hw hp
      exact fun zero => used ((stateWord.frame fr q).trans zero)
    by_cases eq : q = v
    · subst q
      exact fun zero => (by decide : (2 : BitVec 32) ≠ 0) (blocked.symm.trans zero)
    exact fun zero => used ((ParkWake.other hit.outside eq).state.trans zero)
  intro q _ _
  have held : Inside (WakeOutside v) (fieldAddr q 696) 4 := by
    have area := ProcessRun.role_inside q (off := 696) (by decide) (by decide)
    refine ⟨area.1,area.2.1,fun p lo hi =>
      ⟨.inl (ProcessRun.role_workspace (area.2.2 p lo hi)),?_⟩⟩
    have := field_nat q (off := 696) (by decide)
    have := rax_nat v
    have := field_nat v (off := 688) (by decide)
    unfold Window
    by_cases eq : q.val = v.val <;> omega
  exact UInt32.toBitVec_inj.mp
    ((ProcessRun.field_load _ q (off := 696) (by decide)).symm.trans
      ((hit.outside.load (n := 32) held).trans (ProcessRun.field_load _ q (off := 696) (by decide))))

theorem ParkWakeTick.issued {d : Write} (step : SlotModel.Trap.Checked w e sig k a c o)
    (ctrl : RunControl a) (wait : stateWord a.cpu.external v = 2)
    (write : ParkWakeStore v a.cpu.RIP a.cpu.GPR[0] d)
    (before : RunMac.BeforeStore e (raiseSignal (sig k) a))
    (log : storesAt e (raiseSignal (sig k) a) = d.journal)
    (mem : Frame Inputs (d.ram a.cpu.external) c.cpu.external) :
    ParkWakeTick v w e sig k a c o := by
  have frame : Frame (WakeOutside v) a.cpu.external c.cpu.external := by
    refine Frame.trans ?_ (mem.mono fun _ hp => hp.1)
    rcases write with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · have := rax_nat v
      exact Frame.afterWrite _ (raxCell v) a.cpu.GPR[0] (.refl _) (by omega) (fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩)
    have := field_nat v (off := 688) (by decide)
    exact Frame.afterWrite _ (fieldAddr v 688) 1#32 (.refl _) (by omega) (fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩)
  have files : Frame Registry.fileBytes a.cpu.external c.cpu.external := by
    refine Frame.trans ?_ (mem.mono fun _ hp => kept_input (.inr hp))
    rcases write with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact SlotModel.SysTransition.journalFrame (z := .store (raxCell v) a.cpu.GPR[0]) _
        (fun p b h hp => (retry_rax_free v a.cpu.GPR[0]).2 p b h (.inr hp))
    exact SlotModel.SysTransition.journalFrame (z := .store (fieldAddr v 688) 1#32) _ (wake_free v).2
  have roles : RoleStep a c := by
    rcases write with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · apply RoleStep.frame
      refine Frame.trans ?_ (mem.mono fun _ hp => kept_input (.inl hp))
      exact SlotModel.SysTransition.journalFrame (z := .store (raxCell v) a.cpu.GPR[0]) _
        (fun p b h hp => (retry_rax_free v a.cpu.GPR[0]).2 p b h (.inl hp))
    exact wake_role wait mem
  refine ⟨⟨step,ctrl,before,roles,files,?_⟩,?_,frame,.inr ⟨wait,d,write,log⟩⟩
  all_goals
    rcases write with ⟨pc,_⟩ | ⟨pc,_⟩ <;> exact fun eq => absurd (pc.symm.trans eq) (by decide)

theorem parkWakeOne (h : SlotModel.Ready w e x)
    (back : UserRun.TrapBacked x.cpu.external) (seg : SlotModel.Trap.Segments x)
    {pc dest : Addr} {op : Form} {d : Write}
    (site : SlotModel.Site pc op) (ip : x.cpu.RIP = pc)
    (g : op.guard (view x))
    (mx : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR)
    (eff : ∀ s, op.eval (view x) s = ⟨dest,x.cpu.GPR,x.cpu.RFLAGS,d⟩)
    (src : ParkWakeStore v pc x.cpu.GPR[0] d)
    (wait : stateWord x.cpu.external v = 2) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (ParkWakeTick v w e sig) 1 k x (fun _ y =>
      SlotModel.Ready w e y ∧ UserRun.TrapBacked y.cpu.external ∧ SlotModel.Trap.Segments y ∧
      SlotModel.Kept x y ∧ SlotModel.DataKept x y ∧ SlotModel.Trap.Caches x y ∧ y.cpu.MXCSR = x.cpu.MXCSR ∧
      y.cpu.RIP = dest ∧ y.cpu.GPR = x.cpu.GPR ∧
      Frame Inputs (d.ram x.cpu.external) y.cpu.external) := by
  have skip : pc ≠ KernelLinkMap.pinned.execCloexecPc ∧ pc ≠ FsRun.lm.rxCopyEntryPc := by
    rcases src with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have safe : NicExec.SafeJournal d.journal := by
    rcases src with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (retry_rax_free v x.cpu.GPR[0]).1
    exact (wake_free v).1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun j a => Span e sig (SlotModel.Trap.Interruption w e sig) k x j a ∧ SlotModel.Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ SlotModel.Trap.Segments a ∧ SlotModel.Kept x a ∧
        SlotModel.DataKept x a ∧ SlotModel.Trap.Caches x a ∧ SlotModel.Trap.Matches (view x) (view a))
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨path,ha,ba,sa,ka,da,ca,mt⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans ip
    have guard := site.stable mt.ordinary g
    obtain ⟨c,obs,edge,retired,post,bc,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) ha ba clear (atSite.symm ▸ SlotModel.Trap.Site.ofSlot site) guard.1
    obtain ⟨_,issue,_⟩ := retired.bus
    rw [guard.2,eff] at issue res
    have mem : Frame Inputs (d.ram a.cpu.external) c.cpu.external := res.ordinary.mem
    have old := (stateWord.frame mt.ordinary.mem v).trans wait
    have value : ParkWakeStore v a.cpu.RIP a.cpu.GPR[0] d := by
      have same : a.cpu.GPR = x.cpu.GPR := mt.regs
      rw [same,atSite]
      exact src
    have ctrl : RunControl a := ⟨fun _ => atSite.symm ▸ site.bytes.1,ha.masked⟩
    refine ⟨c,obs,edge,ParkWakeTick.issued (.inr ⟨_,retired⟩) ctrl old value
      (issue.beforeStore safe) issue.log mem,
      ⟨post,bc,retired.segments sa,ka.trans retired.kept,da.trans retired.data,ca.trans retired.caches,
        (retired.mxcsrOf mx).trans (Schedule.trap_pauses_mxcsr path),res.pc,res.regs,?_⟩,carry⟩
    refine Frame.trans ?_ mem
    cases d with
    | none => exact mt.ordinary.mem
    | store addr val => exact mt.ordinary.mem.storeBoth addr val
  · rintro j a _ _ ⟨path,ha,ba,sa,ka,da,ca,mt⟩ go
    have atSite : a.cpu.RIP = pc := mt.pc.trans ip
    have text : inText a.cpu.RIP := atSite.symm ▸ site.bytes.1
    obtain ⟨_,z,c,r,t,p⟩ := SlotModel.Trap.handler he ha sa text go
    exact ⟨_,c,p.trip.detour
      (ParkWakeTick.pause h.world (.enter p) ⟨fun _ => text,ha.masked⟩
        (fun eq => skip.1 (atSite.symm.trans eq)) (fun eq => skip.2 (atSite.symm.trans eq)))
      (ParkWakeTick.pause h.world (.leave p) (SlotModel.FaultDispatch.Journal.mid p)
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide))
        (fun eq => absurd (p.trip.delivery.rip.symm.trans eq) (by decide))),
      ⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,ka.trans p.kept,
        da.trans p.data,ca.trans p.caches,mt.trans p.matchesView⟩,p.consumes⟩

theorem parkWakeSave (h : SlotModel.Ready w e x)
    (back : UserRun.TrapBacked x.cpu.external) (seg : SlotModel.Trap.Segments x)
    (pc : x.cpu.RIP = 0x2085e3) (off : x.cpu.GPR[14] = stride v)
    (wait : stateWord x.cpu.external v = 2) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (ParkWakeTick v w e sig) 1 k x (fun _ y =>
      SlotModel.Ready w e y ∧ UserRun.TrapBacked y.cpu.external ∧ SlotModel.Trap.Segments y ∧
      SlotModel.Kept x y ∧ SlotModel.DataKept x y ∧ SlotModel.Trap.Caches x y ∧ y.cpu.MXCSR = x.cpu.MXCSR ∧
      y.cpu.RIP = 0x2085ea ∧ y.cpu.GPR = x.cpu.GPR ∧
      Frame Inputs (memStore x.cpu.external (raxCell v) x.cpu.GPR[0]) y.cpu.external) := by
  have addr : (view x).regs[14] + 0x20d480#64 = raxCell v := by
    rw [show (view x).regs[14] = stride v from off,rax_cell]
  refine parkWakeOne (d := .store (raxCell v) x.cpu.GPR[0]) (dest := 0x2085ea)
    h back seg ip2085e3 pc ?_ (fun _ => rfl) ?_ (.inl ⟨rfl,rfl⟩) wait he
  · change Inside SlotModel.Workspace ((view x).regs[14] + 0x20d480#64) 8
    rw [addr]
    exact rax_inside v
  intro s
  change (⟨(view x).pc + 7#64,x.cpu.GPR,x.cpu.RFLAGS,
    .store ((view x).regs[14] + 0x20d480#64) x.cpu.GPR[0]⟩ : Direct.Effect) = _
  rw [show (view x).pc = 0x2085e3 from pc,addr] <;> rfl

theorem ParkFacts.wakeTrace (h : ParkFacts w e sig b u ret false k x)
    (hit : Rechecked idle first n ret 0x2085e3 (view x))
    (wait : stateWord x.cpu.external (roundSlot first n) = 2) :
    Resume.PlanCost e sig (ParkWakeTick (roundSlot first n) w e sig) 2 k x (fun l y =>
      ParkFacts w e sig b u ret false l y ∧
      Frame Inputs (wakeRam x.cpu.external (roundSlot first n) x.cpu.GPR[0]) y.cpu.external ∧
      Rechecked idle first n ret 0x2085f0 (view y)) := by
  have save := parkWakeSave (sig := sig) (k := k) h.ready h.back h.segments
    hit.pc hit.off wait h.boot.2.1
  refine save.history.bind (m := 1) ?_
  rintro j a ⟨path,_,ha,ba,sa,ka,da,ca,ma,pc,same,saved⟩
  have ptr : (view a).regs[2] = fieldAddr (roundSlot first n) 688 := by
    change a.cpu.GPR[2] = _
    rw [same]
    exact hit.state
  have prev : stateWord a.cpu.external (roundSlot first n) = 2 :=
    (stateWord.frame saved _).trans ((wake_before _ _ _).trans wait)
  have wake := parkWakeOne (sig := sig) (k := j) (dest := 0x2085f0)
    (d := .store (fieldAddr (roundSlot first n) 688) 1#32)
    ha ba sa ip2085ea pc (wake_guard ptr) (fun _ => rfl) (wake_eval ptr pc)
    (.inr ⟨rfl,rfl⟩) prev h.boot.2.1
  apply wake.history.weaken
  rintro l y ⟨last,_,hy,backY,sy,ky,dy,cy,my,done,gpr,mem⟩
  have fr : Frame Inputs (wakeRam x.cpu.external (roundSlot first n) x.cpu.GPR[0])
      y.cpu.external := (saved.storeBoth _ _).trans mem
  have steps := (path.trans last).map (Q := ParkWake.Tick w e sig)
    fun _ _ _ _ _ tick => tick.step
  refine ⟨h.woken steps hy backY sy (ka.trans ky) (da.trans dy) (ca.trans cy)
    (my.trans ma) wait fr,fr,hit.after done ?_
      ((wake_outside fr).mono fun _ hp => WakeOutside.stack _ idle hp)⟩
  change KeepsRegs [1] x.cpu.GPR y.cpu.GPR
  rw [gpr,same]
  exact KeepsRegs.refl _ _

end Kernel.Proofs.Direct.RunGuardCold
