import Kernel.Proofs.UserFaultSysDebug
import Kernel.Proofs.SlotModelReturn

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open UserFault (debugResult kernelFrame)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c d : PlatformState} {i : Fin 16}

private theorem ist_range (s : BusCpu) (w : Addr × Addr) (h : w ∈ (kernelFrame s).words) :
    Inside (fun p => 0x121ffd8 ≤ p.toNat ∧ p.toNat < 0x1220000) w.1 8 := by
  have old := (kernelFrame s).word_inside w h
  have range : 0x121ffd8 ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 0x1220000 := by
    simp only [kernelFrame,UserFault.Payload.words,UserFault.Payload.ofState,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [UserFault.Payload.pos] <;> decide
  exact ⟨old.1,old.2.1,fun _ lo hi => ⟨Nat.le_trans range.1 lo,Nat.lt_of_lt_of_le hi range.2⟩⟩

theorem kernel_inputs (s : BusCpu) (u : Uart.Bus) :
    Frame Inputs u.ram ((kernelFrame s).stores u).ram := by
  have good : ∀ w ∈ (kernelFrame s).words, Apart Inputs w.1 8 := by
    intro w hw
    apply (ist_range s w hw).apart
    intro p hp
    unfold Inputs Workspace InitialArg inData BootPT.area inBSS ModuleInput at hp
    omega
  unfold UserFault.Payload.stores
  generalize (kernelFrame s).words = ws at good ⊢
  induction ws generalizing u with
  | nil => exact Frame.refl _
  | cons w ws ih =>
    rw [List.foldl_cons]
    exact (bus_store_frame _ _ _ (good w (.head _))).trans
      (ih _ (fun x hx => good x (.tail _ hx)))

variable [Kernel.Proofs.NetworkConfig]

theorem KernelSaved.ready (saved : KernelSaved c d) (trap : Trap i d)
    (hw : valid w) (he : EnvValid c6iMetalLayout e) (code : Immutable d.cpu.external)
    (present : Present d.cpu.external) (post : Service.Precise w d)
    (dma : d.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : d.nic.cfg.mmioBase = w.nicMmioBase) :
    SlotModel.Ready w e d ∧ SlotModel.Segments d := by
  have q := trap.run
  have state : SlotModel.KernelState d := ⟨.inl trap.cs,saved.ss,trap.segments⟩
  have times (tick : Addr) : Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e d) := by
    have q' : Schedule.SlotCore (mkStepBindings e.staticBindings (BitVec.ofNat 64 tick.toNat))
        (input e d) := trap.atTime he tick.toNat
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using q'
  exact ⟨⟨⟨hw,code,present,
    ⟨rfl,q.active,saved.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,
    trap.aet,trap.masked,trap.free,trap.vmx,trap.event,trap.tables e,trap.memory.nmi,
    trap.nt,trap.vm,post,dma,bar⟩,times⟩,state.segments⟩

theorem SysDebug.serviced (h : SysDebug i c) (atK : RunSecurity.At I w e sig b k c)
    (code : Immutable c.cpu.external) (present : Present c.cpu.external)
    (pre : Service.Precise w c) :
    let a := raiseSignal (sig k) c
    let t := debugResult e a
    let d := (complete e a t).1
    SlotModel.Ready w e d ∧ SlotModel.Segments d ∧ Trap i d ∧ KernelSaved c d ∧
      Frame Inputs c.cpu.external d.cpu.external := by
  let a := raiseSignal (sig k) c
  let t := debugResult e a
  let d := (complete e a t).1
  obtain ⟨r,_,_,trap,saved⟩ := h.delivery atK
  have hw : valid w := atK.boot.1
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := by
    rw [show a.cpu.external = c.cpu.external from (raised_fields (sig k) c).2.2.2.2.1]
    exact r.writes.nic
  obtain ⟨f,_,post⟩ := Service.precise (e := e) (t := t) hw (pre.raise (sig k)) cpu
  have untouched : Frame Inputs a.cpu.external t.external.ram := by
    unfold t debugResult
    rw [UserFault.kernel_external]
    exact kernel_inputs (input e a) (input e a).external
  rw [show a.cpu.external = c.cpu.external from (raised_fields (sig k) c).2.2.2.2.1] at untouched
  have keep : Frame Inputs c.cpu.external d.cpu.external :=
    untouched.trans ((Nmi.liveRegion hw f).mono fun _ hp => .inl (.inr (.inr hp)))
  have after : Present d.cpu.external := by
    intro p hp
    rw [keep p hp]
    exact present p hp
  have image := Nmi.liveImmutable hw
    (code.frame ((r.preserved hw).frame.mono fun _ hp => .inl hp)) f
  have cfg : d.nic.cfg = b.nic.cfg :=
    (congrArg NicState.cfg (raised_fields (sig k) c).1).trans atK.cfg
  have boot := entry atK.boot
  have lifted := saved.ready trap hw atK.boot.2.1 image after post
    (cfg.symm ▸ boot.dma) (cfg.symm ▸ boot.bar)
  exact ⟨lifted.1,lifted.2,trap,saved,keep⟩

end Kernel.Proofs.Direct.UserRun
