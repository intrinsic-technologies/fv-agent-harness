import Kernel.Proofs.BootPairState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot (Suffix Joins)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State} {original : Ram}
  {x y model : PlatformState} {u v : BusCpu} {dev : BootNic} {sig : SignalSchedule} {k : Nat}

structure DevicePair (l r : PlatformState × StepObs) : Prop where
  nic : l.1.nic = r.1.nic
  cursor : l.1.rxCursor = r.1.rxCursor
  mmio : l.2.mmioWrites = r.2.mmioWrites
  tx : l.2.txFrames = r.2.txFrames
  rx : l.2.rxFrames = r.2.rxFrames
  log : l.2.deviceJournal = r.2.deviceJournal

omit [Kernel.Proofs.NetworkConfig] in
theorem device_pair (nic : x.nic = y.nic) (cur : x.rxCursor = y.rxCursor)
    (input : source.nicInput x.stepNum = tail.nicInput y.stepNum)
    (frame : source.rxFrames x.stepNum = tail.rxFrames y.stepNum)
    (ram : Service.Memory x.nic.cfg u.external.ram v.external.ram) :
    DevicePair (complete source x u) (complete tail y v) := by
  have io := Service.operation x.nic.dev (source.nicInput x.stepNum) ram
  let z := Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg x.nic.dev v.external.ram (source.nicInput x.stepNum)
  have rx := Service.asynchronous z.nic (source.rxFrames x.stepNum) (source.nicInput x.stepNum) io.mem
  constructor <;> simp only [complete,Kernel.Proofs.Checked.Platform.deviceJournal,← nic,← input,← frame]
  all_goals try dsimp only [NicState.checkedAfterInstruction,NicState.checkedDeliverAsyncRx]
  · rw [io.nic]
    exact congrArg (NicState.mk x.nic.cfg) rx.nic
  · rw [io.nic,rx.rx,cur]
  · exact io.mmio
  · exact io.tx
  · rw [io.nic]
    exact rx.rx
  · exact Service.journal _ _ _ ram

omit [Kernel.Proofs.NetworkConfig] in
theorem declared_nic {p : Addr} (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  .inr (.inr (.inr (.inr (.inr (.inl hp)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem BusPair.service (bus : BusPair w s original u v) (h : Rel w s original x y)
    (suffix : Suffix source tail s) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : x.nic.cfg.mmioBase = w.nicMmioBase) :
    DevicePair (complete source x u) (complete tail y v) :=
  device_pair h.nic h.cursor (h.nicInput suffix) (h.rxFrames suffix)
    (Service.memory_of_agree dma bar (fun p hp => bus.mem p (declared_nic hp)))

omit [Kernel.Proofs.NetworkConfig] in
theorem BusPair.outsideAfter (bus : BusPair w s original u v) (source : PlatformEnv)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : x.nic.cfg.mmioBase = w.nicMmioBase) :
    AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (complete source x u).1.cpu.external original := by
  have untouched := ena_frame x.nic.cfg x.nic.dev u.external.ram (source.rxFrames x.stepNum)
    (source.nicInput x.stepNum)
  intro p hp
  have off : ¬ x.nic.cfg.deviceWritable p := by
    intro wr
    have hw : x.nic.cfg.writable p := wr
    unfold Ena.Config.writable Ena.Config.bar0Range at hw
    rw [dma,bar] at hw
    exact hp (declared_nic hw)
  exact (untouched p off).trans (bus.outside p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem DevicePair.obs {l r : PlatformState × StepObs} (devs : DevicePair l r)
    (uart : l.2.uartWrites = r.2.uartWrites) (reads : l.2.portReads = r.2.portReads)
    (writes : l.2.portWrites = r.2.portWrites) : l.2 = r.2 := by
  rcases l with ⟨_,⟨_,_,_,_,_,_,_⟩⟩
  rcases r with ⟨_,⟨_,_,_,_,_,_,_⟩⟩
  dsimp only
  rw [StepObs.mk.injEq]
  exact ⟨uart,reads,writes,devs.mmio,devs.tx,devs.rx,devs.log⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem DevicePair.observed (devs : DevicePair (complete source x u) (complete tail y v))
    (h : Rel w s original x y) (bus : BusPair w s original u v) :
    (complete source x u).2 = (complete tail y v).2 := by
  have ports := h.ports bus
  exact devs.obs (congrArg List.reverse bus.uart) ports.1 ports.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.complete (h : Rel w s original x y) (suffix : Suffix source tail s)
    (bus : BusPair w s original u v) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : x.nic.cfg.mmioBase = w.nicMmioBase) :
    Rel w s original (complete source x u).1 (complete tail y v).1 ∧
      (complete source x u).2 = (complete tail y v).2 := by
  have devices := bus.service h suffix dma bar
  refine ⟨⟨?_,h.time suffix 1,devices.cursor,devices.nic,bus.trace,?_,
    Service.ram_agree devices.log bus.mem,bus.outsideAfter source dma bar⟩,devices.observed h bus⟩
  · change x.stepNum + 1 = s.index + (y.stepNum + 1)
    rw [h.index,Nat.add_assoc]
  · let ram := (Direct.complete source x u).1.cpu.external
    have eq := congrArg (fun c : BusCpu => ({c with external := ram} : X86.State Ram)) bus.cpu
    exact eq

end Kernel.Proofs.Direct.BootPair
