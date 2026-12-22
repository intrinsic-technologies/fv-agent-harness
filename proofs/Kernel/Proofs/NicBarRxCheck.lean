import Kernel.Proofs.NicBarRxPlan
import Kernel.Proofs.RunMacDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NicExec (SafeJournal)
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {a c : PlatformState} {o : StepObs} {p : Addr} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Word.safeJournal (h : Word p) (v : BitVec 32) :
    SafeJournal (BusMemory.entries p v) := by
  have lo := h.lo
  have hi := h.hi
  exact SafeJournal.store (a := p) (v := v)
    (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
    (by unfold Separate; simp only [BitVec.reduceToNat]; omega)

theorem Checked.safeJournal (h : Checked w e sig i a c o) :
    SafeJournal (storesAt e (raiseSignal (sig i) a)) := by
  rcases h with irq | ⟨_,_,_,write⟩
  · cases irq with
    | enter _ trip => exact .enter trip.trip.delivery
    | leave trip => exact .leave trip.trip.restore
  · obtain ⟨_,issue,_⟩ := write.bus
    rw [write.stores]
    exact issue.word.safeJournal _

namespace RxChecked

variable (h : RxChecked w e sig i a c o)
include h

theorem beforeStore : RunMac.BeforeStore e (raiseSignal (sig i) a) :=
  h.elim RunMac.BeforeStore.flow RunMac.BeforeStore.bar

theorem flagAfter (hw : valid w) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (edge : Edge e sig i a c o) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag := by
  apply MacLog.flag_frame
  intro j
  apply h.beforeStore.cpu.unchangedRead edge dma bar _
    (MacLog.select.empty.mpr (h.beforeStore.skip.flag j))
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ DeviceSafe (MacLog.flagAddr j)
  have bounds := MacLog.flag_bss j
  unfold inBSS at bounds
  unfold DeviceSafe
  omega

end RxChecked

theorem Checked.flagAfter (h : Checked w e sig i a c o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a c o) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag :=
  RxChecked.flagAfter (.inr h) hw dma bar edge

end Kernel.Proofs.Direct.NicBar
