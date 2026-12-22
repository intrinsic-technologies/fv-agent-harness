import Kernel.Proofs.NicBarSlotReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure SlotReady (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) : Prop where
  live : SlotModel.Ready w e a
  segments : SlotModel.Segments a
  maps : Tables a.cpu.external a.cpu.CR3
  mem : Backed a.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {a b c : PlatformState} {o : StepObs} {t : BusCpu}
  {next : Addr} {off : Nat} {src : Source}

omit [Kernel.Proofs.NetworkConfig] in
theorem mmioQuiet (quiet : CpuNoMmioReads w e a) (step : BusStep e a t) :
    Frame (MmioMemory w) a.cpu.external t.external.ram := by
  letI : Bindings := bindAt e a
  obtain ⟨_,_,_,vary⟩ := quiet
  obtain ⟨u,hu,_,_,same⟩ := vary (e.uartStatus a.stepNum) a.cpu.external
    (fun _ => Iff.rfl) (fun _ _ => rfl)
  have instr : Uart.instruction a.cpu (e.uartStatus a.stepNum) = some (.next t) := step
  change Uart.runCpu a.cpu (e.uartStatus a.stepNum) = _ at hu
  unfold Uart.runCpu at hu
  rw [instr] at hu
  have eq : {t with external := t.external.ram} = u :=
    StepResult.next.inj (Option.some.inj (congrArg Prod.fst hu))
  subst u
  exact same

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.tracked (h : Backed b.cpu.external) (hw : valid w)
    (edge : Edge e sig i b c o) (spec : Live.Tracked w e sig i b c o) :
    Backed c.cpu.external := by
  obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
  have frame := mmioQuiet spec.noMmio step
  rw [(raised_fields (sig i) b).2.2.2.2.1] at frame
  apply Backed.service
  intro p lo hi
  rw [frame p (by unfold MmioMemory; rw [nic_addr hw]; exact .inl ⟨lo,hi⟩)]
  exact h p lo hi

omit [Kernel.Proofs.NetworkConfig] in
theorem Backed.through {P : Check} (h : Backed b.cpu.external) (hw : valid w)
    (path : Span e sig P i b k c)
    (live : ∀ j x y obs, P j x y obs → Live.Tracked w e sig j x y obs) :
    Backed c.cpu.external :=
  path.fold (fun _ a => Backed a.cpu.external) h
    (fun _ _ _ _ pre edge spec => pre.tracked hw edge (live _ _ _ _ spec))

theorem SlotReady.raise (h : SlotReady w e b) (s : Option AsyncSignal) :
    SlotReady w e (raiseSignal s b) := by
  refine ⟨h.live.raise s,h.segments.raise s,h.maps.kept (.raise b s),?_⟩
  rw [(raised_fields s b).2.2.2.2.1]
  exact h.mem

namespace Issued
variable (issue : Issued w e a t next off src)
include issue

theorem safeSlot (h : SlotModel.Ready w e a) : Ring0StepSafe e a :=
  issue.step.safe h.core.rpl (.inl (Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.core.priv))

theorem frameSlot (h : SlotModel.Ready w e a) :
    Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) a.cpu.external (complete e a t).1.cpu.external := by
  refine Frame.trans ?_ (device_frame_on issue.step.retire issue.step.ram h.dma h.bar
    (fun _ hp => hp))
  rw [issue.ram]
  intro q outside
  exact memStore_getElem?_of_ne _ (ptr off) (src.value (view a)) q
    (fun i hi he => outside (he ▸ issue.word.byte h.world i hi))

theorem keptSlot (h : SlotModel.Ready w e a) : SlotModel.Kept a (complete e a t).1 :=
  SlotModel.Kept.ofFixed issue.fixed ((issue.frameSlot h).mono
    fun p hp => regionOutside h.world p (.inl (.inr (.inl hp.1))))

theorem readySlot (pre : SlotReady w e a) : SlotReady w e (complete e a t).1 := by
  let c := (complete e a t).1
  have h := pre.live
  have eq : fixedPart c.cpu = fixedPart a.cpu := issue.fixed
  have ev : c.cpu.Current_Event = a.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag a.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have region := (issue.frameSlot h).mono (regionOutside h.world)
  have kept : SlotModel.Kept a c := issue.keptSlot h
  have backed : Backed t.external.ram := by
    rw [issue.ram]
    exact pre.mem.store _ _
  have post := Service.after_mmio_backed (e := e) (t := t) h.world h.precise.dma (backed.tail _)
  have boundary : SlotModel.Boundary w e c := by
    refine ⟨h.world,h.code.frame (region.mono fun _ hp => .inl (.inl hp)),?_,?_,
      Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.aet,fi.trans h.masked,
      Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.free,
      Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.vmx,?_,
      h.tables.transfer (t := input e c) eq (region.mono fun _ hp => .inr (.inl hp)),
      h.backed.frame (region.mono fun _ hp => .inr (.inr hp)),
      (extractLsb'_rflags_of_fixedPart eq 14 (by decide) (by decide) (by decide)).trans h.nt,
      (extractLsb'_rflags_of_fixedPart eq 17 (by decide) (by decide) (by decide)).trans h.vm,
      post.2.1,h.dma,h.bar⟩
    · intro p hp
      rw [region p (.inl (.inr (.inr hp)))]
      exact h.present p hp
    · exact executionReady_of_fixedPart h.run
        (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
    · rw [ev]; exact h.event
  exact ⟨⟨boundary,fun tick => SlotModel.transfer (inst := mkStepBindings e.staticBindings tick)
    (t := input e c) (h.atTime tick) eq kept.tables⟩,
    pre.segments.transfer (congrArg (·.CS) eq) (congrArg (·.SS) eq),
    pre.maps.kept kept,backed.service e a⟩

end Issued

end Kernel.Proofs.Direct.NicBar
