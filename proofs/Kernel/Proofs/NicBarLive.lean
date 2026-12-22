import Kernel.Proofs.NicBarReplay
import Kernel.Proofs.FlowCertDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Ready (w : InitialWorld) (e : PlatformEnv) (a : PlatformState) : Prop
    extends Live.Ready w e a where
  root : a.cpu.CR3 = 0x1a00000
  boot : BootPT.Ready a.cpu.external
  slots : UcWalk.Slots a.cpu.external
  backed : Backed a.cpu.external
  dmaBacked : FlowCert.DmaBacked a.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState}
  {next : Addr} {off : Nat} {src : Source} {t : BusCpu} {p : Addr}

theorem Ready.raise (h : Ready w e a) (sig : Option AsyncSignal) : Ready w e (raiseSignal sig a) := by
  have eq := (raised_fields sig a).2.2.2.2
  refine ⟨Live.Ready.raise h.toReady sig,?_,?_,?_,?_,?_⟩
  · exact eq.2.2.2.1.trans h.root
  all_goals rw [eq.1]
  · exact h.boot
  · exact h.slots
  · exact h.backed
  · exact h.dmaBacked

omit [Kernel.Proofs.NetworkConfig] in
theorem Word.byte (h : Word p) (hw : valid w) (i : Nat) (hi : i < 4) :
    NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w (p + BitVec.ofNat 64 i) := by
  right
  rw [nic_addr hw]
  have := h.lo
  have := h.hi
  change 0xa8000000 ≤ (p + BitVec.ofNat 64 i).toNat ∧
    (p + BitVec.ofNat 64 i).toNat < 0xa8002000
  rw [addr_sum _ _ (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem regionOutside (hw : valid w) (p : Addr) (hp : InterruptReplay.Region p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  rcases hp with support | desc | saved
  · unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    unfold Support imm inText inRO Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at support
    omega
  · exact desc.off_nic hw
  · exact InterruptFrame.off_nic hw saved

omit [Kernel.Proofs.NetworkConfig] in
theorem servicePresent (step : BusStep e a t) {o : StepObs}
    (ret : Kernel.Proofs.Checked.Platform.step e a = .next c o) (present : (peek t.external.ram p).isSome) :
    (peek c.cpu.external p).isSome := by
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (ret.symm.trans step.retire)
  rw [Service.complete_byte]
  cases Service.lastStore (complete e a t).2.deviceJournal p with
  | none => exact present
  | some => rfl

namespace Issued
variable (issue : Issued w e a t next off src)
include issue

omit [Kernel.Proofs.NetworkConfig] in
theorem ram : t.external.ram = store a.cpu.external off (src.value (view a)) := by
  rw [issue.raw.bus,Write.projection]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem bus : t.external = { (input e a).external with
    ram := store a.cpu.external off (src.value (view a))
    storesRev := (BusMemory.entries (ptr off) (src.value (view a))).reverse } := by
  have eq : t.external = memStore (input e a).external (ptr off) (src.value (view a)) :=
    issue.raw.bus
  rw [eq,UcWalk.bar_store _ _ _ issue.word.hi]
  change { (input e a).external with
    ram := store a.cpu.external off (src.value (view a))
    storesRev := (BusMemory.entries (ptr off) (src.value (view a))).reverse ++ [] } = _
  rw [List.append_nil]

omit [Kernel.Proofs.NetworkConfig] in
theorem stores : storesAt e a = BusMemory.entries (ptr off) (src.value (view a)) := by
  rw [issue.step.stores,issue.bus]
  exact List.reverse_reverse _

omit [Kernel.Proofs.NetworkConfig] in
theorem uart : (complete e a t).2.uartWrites = [] := by
  change t.external.writesRev.reverse = _
  rw [issue.bus]
  rfl

theorem safe (h : Ready w e a) : Ring0StepSafe e a := by
  have cs : a.cpu.CS = kcs := h.cpu.core.cs
  exact issue.step.safe (by rw [cs]; rfl)
    (.inl (Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.cpu.core.priv))

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed : fixedPart (complete e a t).1.cpu = fixedPart a.cpu := issue.raw.fixed

theorem frame (h : Ready w e a) :
    Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) a.cpu.external (complete e a t).1.cpu.external := by
  refine Frame.trans ?_ (device_frame_on issue.step.retire issue.step.ram h.dma h.bar
    (fun _ hp => hp))
  rw [issue.ram]
  intro q outside
  exact memStore_getElem?_of_ne _ (ptr off) (src.value (view a)) q
    (fun i hi he => outside (he ▸ issue.word.byte h.cpu.world i hi))

theorem ready (h : Ready w e a) : Ready w e (complete e a t).1 := by
  let c := (complete e a t).1
  have hw := h.cpu.world
  have eq : fixedPart c.cpu = fixedPart a.cpu := issue.fixed
  have ev : c.cpu.Current_Event = a.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag a.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have region := (issue.frame h).mono (regionOutside hw)
  have tables : Frame BootPT.area a.cpu.external c.cpu.external :=
    region.mono fun _ hp => .inl (.inr (.inl hp))
  have cpu : CpuBoundary w e c := by
    refine ⟨hw,h.cpu.code.frame (region.mono fun _ hp => .inl (.inl hp)),?_,?_,?_,
      Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.cpu.aet,fi.trans h.cpu.masked,
      Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.cpu.free,
      Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.cpu.vmx,?_⟩
    · intro q hq
      rw [region q (.inl (.inr (.inr hq)))]
      exact h.cpu.present q hq
    · intro tick
      exact EntryCore.transfer (inst := mkStepBindings e.staticBindings tick) (t := input e c)
        (h.cpu.atTime tick) eq tables
    · exact executionReady_of_fixedPart h.cpu.run
        (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
    · rw [ev]; exact h.cpu.event
  have ctx : Nmi.ContextAt e c :=
    Nmi.Context.transfer (s := input e a) (t := input e c) h.context eq
      (region.mono fun _ hp => .inr (.inl hp))
      ((Nmi.Context.backed h.context).frame (region.mono fun _ hp => .inr (.inr hp)))
  have backed : Backed t.external.ram := by
    rw [issue.ram]
    exact h.backed.store _ _
  have post := Service.after_mmio_backed (e := e) (t := t) hw h.precise.dma (backed.tail _)
  refine ⟨⟨cpu,ctx,post.2.1,h.dma,h.bar⟩,Eq.trans (congrArg (·.CR3) eq) h.root,
    h.boot.frame tables,h.slots.frame tables,backed.service e a,?_⟩
  intro q hq
  apply servicePresent issue.step issue.step.retire
  rw [issue.ram]
  exact memStore_isSome _ _ _ _ (h.dmaBacked q hq)

end Issued

end Kernel.Proofs.Direct.NicBar
