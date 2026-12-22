import Kernel.Proofs.HighCertSlotReplay
import Kernel.Proofs.IngressRunBar
import Kernel.Proofs.RunNmiIngress

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b : PlatformState} {i : Nat} {I : Invariant} {J : Strengthening}

theorem Pair.barFrame (h : Pair J w e rx sig b i x y) :
    Frame x.nic.cfg.bar0Range.contains x.cpu.external y.cpu.external := by
  intro p hp
  have lo : x.nic.cfg.mmioBase.toNat ≤ p.toNat := hp.1
  rw [Service.bar_base] at lo
  change 0xa8000000 ≤ p.toNat at lo
  exact (h.ram.1 p (above_public (by omega))).symm

theorem Pair.otherPrecise (h : Pair J w e rx sig b i x y) (pre : Service.Precise w x) :
    Service.Precise w y := by
  have cfg : y.nic.cfg = x.nic.cfg := (congrArg NicState.cfg h.nic).symm
  have reset : y.nic.dev.resetting = x.nic.dev.resetting :=
    (congrArg (fun n : NicState => n.dev.resetting) h.nic).symm
  have ready := pre.ready.frame (h.barFrame.mono (Service.poll_bar _))
  constructor
  · rw [cfg]
    exact pre.dma
  · rw [cfg]
    refine ⟨ready.events,ready.fixed.frame (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) reset,ready.tail,?_⟩
    rw [Service.Shadow.tail_cur]
    exact (Service.Shadow.tail_cur _).mp ready.current

theorem Context.otherBoundary (ctx : Context I (Stage J) w e rx sig b i x y)
    (same : CpuEq x y) (pre : SlotModel.Boundary w e x) :
    SlotModel.Boundary w (withRx e rx) y := by
  have cfg : y.nic.cfg = x.nic.cfg := ctx.right.cfg.trans ctx.left.cfg.symm
  have fix : fixedPart (input (withRx e rx) y) = fixedPart (input e x) :=
    (congrArg fixedPart (same.bus e (withRx e rx))).symm
  have event : y.cpu.Current_Event = x.cpu.Current_Event := (congrArg (·.Current_Event) same).symm
  have flags : y.cpu.RFLAGS = x.cpu.RFLAGS := (congrArg (·.RFLAGS) same).symm
  refine ⟨pre.world,pre.code.frame (fun p hp => (ctx.pair.ram.1 p (support_public p (.inl hp))).symm),
    fun p hp => (ctx.pair.extra.backing p).mpr (pre.present p hp),?_,
    Eq.trans (congrArg (fun z => z.AET_EVENT_CTRL.ENABLE) same).symm pre.aet,ctx.right.intact.masked,
    Eq.trans (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) same).symm pre.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) same).symm pre.vmx,?_,
    pre.tables.transfer fix (fun p hp => RunNmi.publicTables ctx p (.inr hp)),
    fun p hp => (ctx.pair.extra.backing p).mpr (pre.backed p hp),?_,?_,
    ctx.pair.otherPrecise pre.precise,?_,?_⟩
  · exact executionReady_of_fixedPart pre.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) fix)
  · rw [event]
    exact pre.event
  · rw [flags]
    exact pre.nt
  · rw [flags]
    exact pre.vm
  · rw [cfg]
    exact pre.dma
  · rw [cfg]
    exact pre.bar

theorem Context.otherReady (ctx : Context I (Stage J) w e rx sig b i x y)
    (same : CpuEq x y) (pre : SlotModel.HighCert.Ready w e x) :
    SlotModel.HighCert.Ready w (withRx e rx) y := by
  have tables : Frame BootPT.area x.cpu.external y.cpu.external :=
    fun p hp => RunNmi.publicTables ctx p (.inl hp)
  have fix : fixedPart (input (withRx e rx) y) = fixedPart (input e x) :=
    (congrArg fixedPart (same.bus e (withRx e rx))).symm
  refine ⟨⟨ctx.otherBoundary same pre.toBoundary,fun tick => (pre.atTime tick).transfer (inst := mkStepBindings e.staticBindings tick) fix tables⟩,
    ?_,fun p hp => (ctx.pair.extra.backing p).mpr (pre.aperture p hp)⟩
  have cr : y.cpu.CR3 = x.cpu.CR3 := (congrArg (·.CR3) same).symm
  rw [cr]
  exact pre.root.frame (fun p hp => tables p hp.1)

end Kernel.Proofs.Direct.RunIngress
