import Kernel.Proofs.HighCopyStackTrack
import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.HighCopyScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.HighCopy (serviceBytes ServiceFrame CheckedStores RxLog TxLog)
open Kernel.Proofs.Direct.SlotModel.HighCert (Witness)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b c d : PlatformState} {o r : StepObs} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {slot : Fin 16} {m : Ram} {va a : Addr}

theorem highPause (p : KernelPause w e sig i b d c o r) :
    SlotModel.HighCert.Pause w e sig i b d c o r :=
  ⟨p.toPause,p.enterReplays,p.leaveReplays⟩

inductive Trace (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check where
  | issue {i : Nat} {b c : PlatformState} {o : StepObs} {x : View} {pc : Addr} {op : Form} : Witness D J w e sig i b c o x pc op →
      Recorded J x op → Trace D J w e sig i b c o
  | enter {i : Nat} {b d c : PlatformState} {o r : StepObs} : SlotModel.HighCert.Ready w e b → KernelPause w e sig i b d c o r →
      Trace D J w e sig i b d o
  | leave {i : Nat} {b d c : PlatformState} {o r : StepObs} : SlotModel.HighCert.Ready w e b → KernelPause w e sig i b d c o r →
      Trace D J w e sig (i+1) d c r

namespace Trace
variable (h : Trace D J w e sig i b c o)
include h

theorem trace : SlotModel.HighCert.Trace D J w e sig i b c o := by
  cases h with
  | issue witness _ => exact .issue witness
  | enter ready pause => exact .enter ready pause.start (highPause pause)
  | leave ready pause => exact .leave ready pause.start (highPause pause)

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  cases h with
  | issue witness _ =>
    obtain ⟨_,issue,svc⟩ := witness.bus
    exact ((Kept.raise b (sig i)).trans
      (issue.kept witness.ready.world (witness.segments.raise (sig i)) svc).1).root
  | enter _ pause => exact pause.enterRoot
  | leave _ pause => exact pause.leaveRoot

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  cases h with
  | issue witness _ =>
    obtain ⟨_,issue,svc⟩ := witness.bus
    exact ⟨witness.ready.core.priv,
      Eq.trans (congrArg (·.CPL) (issue.fixed svc)) (witness.ready.raise (sig i)).core.priv⟩
  | enter ready pause => exact ⟨ready.core.priv,pause.mid⟩
  | leave _ pause => exact ⟨pause.mid,pause.ready.core.priv⟩

theorem config : valid w ∧ b.nic.cfg.dma = c6iMetalLayout.nicDma ∧ b.nic.cfg.mmioBase = w.nicMmioBase := by
  cases h with
  | issue witness _ => exact ⟨witness.ready.world,witness.ready.dma,witness.ready.bar⟩
  | enter ready _ => exact ⟨ready.world,ready.dma,ready.bar⟩
  | leave ready pause =>
    rw [pause.enter.cfg]
    exact ⟨ready.world,ready.dma,ready.bar⟩

theorem journal {p : Addr} {v : UInt8} (hit : (p,v) ∈ storesAt e (raiseSignal (sig i) b))
    (stack : ¬ Workspace p) (ist : ¬ NmiFrameBytes awsInterruptProfile p) : J p v := by
  cases h with
  | issue witness recorded =>
    obtain ⟨_,issue,_⟩ := witness.bus
    rw [issue.log] at hit
    exact recorded _ _ _ hit stack
  | enter _ pause => exact (ist ((highPause pause).saved p v hit)).elim
  | leave _ pause =>
    rw [pause.trip.restore.stores] at hit
    exact (List.not_mem_nil hit).elim

theorem service (outside : ∀ p v, J p v → ¬ serviceBytes p) : ServiceFrame b c := by
  obtain ⟨hw,dma,bar⟩ := h.config
  apply ServiceFrame.of_log hw h.trace.replays h.trace.edge dma bar h.root
  intro p v hit role
  refine outside p v ?_ role
  apply h.journal hit (fun stack => stack.service role)
  unfold serviceBytes Window at role
  rw [InterruptFrame.inside]
  omega

theorem checked (outside : ∀ p v, J p v → ¬ serviceBytes p) :
    CheckedStores e sig J i b c o := ⟨h.service outside,h.trace.logged⟩

end Trace

theorem Trace.rx (h : Trace D (RxLog m slot va a n) w e sig i b c o) :
    CheckedStores e sig (RxLog m slot va a n) i b c o := by
  apply h.checked
  rintro p _ ⟨_,_,access,_⟩
  have low := Nat.le_trans (c6iMetalLayout_slotBounds slot).1 (userByteAddress_in_slot access).1
  unfold serviceBytes Window
  omega

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
