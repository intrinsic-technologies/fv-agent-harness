import Kernel.Proofs.ProcessRingsLocal
import Kernel.Proofs.FsSyscallAvoidFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRings (HeadSite)
open Kernel.Proofs.Registry.PC.Avoid (Logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {o : StepObs} {t : Nat} {P : Addr → Prop}
  {p : ProcessView.Rings.Pipe}

theorem interrupt_noHead (irq : KernelInterruption w e sig t a c o)
    (pc : a.cpu.RIP = 0x20265b) (next : c.cpu.RIP = 0x202660) : False := by
  cases irq with
  | enter pause =>
    rw [pause.trip.delivery.rip] at next
    exact absurd next (by decide)
  | leave pause =>
    rw [pause.trip.delivery.rip] at pc
    exact absurd pc (by decide)

theorem kernel_noHead (step : KernelChecked w e sig t a c o)
    (avoid : KernelInterruption w e sig t a c o ∨ StoresAvoid (BootRow p) e sig t a)
    (pc : a.cpu.RIP = 0x20265b)
    (ptr : a.cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat)
    (next : c.cpu.RIP = 0x202660) : False := by
  rcases avoid with irq | stores
  · exact interrupt_noHead irq pc next
  rcases step with irq | ⟨_,ret⟩
  · exact interrupt_noHead irq pc next
  obtain ⟨q,v,mem,row⟩ := head_logged (p := p) ret.before ret.clear pc ptr
  exact stores q v mem row

theorem RowsAt.ofLoggedLive (log : Logged P w e sig t (traceWith e sig b t)
    (traceWith e sig b (t+1)) o)
    (keep : ∀ k n, k+n = t → (traceWith e sig b k).cpu.CPL = 3 →
      ∀ r, ProcessView.Rings.live (traceWith e sig b) k r (n+1) → ∀ q, BootRow r q → P q) :
    RowsAt e sig b t := by
  rintro k n rfl user _ r live
  have sub := keep k n rfl user r live
  refine .inl ⟨quiet_of_row (log.frame.mono sub),?_⟩
  rintro ⟨_,pc,ptr,next⟩
  refine kernel_noHead (p := r) log.kernel ?_ pc ptr next
  exact log.rowStores.imp_right fun safe q v mem row =>
    safe.2 q v mem ⟨sub q row,r,row⟩

theorem RowsAt.ofLogged (log : Logged P w e sig t (traceWith e sig b t)
    (traceWith e sig b (t+1)) o) (keep : ∀ q, BootRows q → P q) : RowsAt e sig b t :=
  RowsAt.ofLoggedLive log fun _ _ _ _ r _ q row => keep q ⟨r,row⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
