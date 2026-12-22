import Kernel.Proofs.BootContinuationFxRestore
import Kernel.Proofs.BootContinuationNmi
import Kernel.Proofs.BootContinuationUser
import Kernel.Proofs.RunNmiLeaveReplay
import Kernel.Proofs.UserRunStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b : PlatformState} {prev : X86.State Ram} {i : Fin 16}

namespace BootPair

omit [Kernel.Proofs.NetworkConfig] in
theorem Delivery.prepared (h : RunNmi.Prepared (bindAt e a) (input e a)) :
    Delivery e a := by
  letI : Bindings := bindAt e a
  intro m st older fr
  exact (h.region ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ older) fr).step

omit [Kernel.Proofs.NetworkConfig] in
theorem regularInterrupt (hw : valid w) {p : Addr} (hp : InterruptReplay.Region p) :
    regular w p := by
  refine ⟨?_,InterruptReplay.Region.off_mmio hw p hp⟩
  rcases hp with support | desc | nmi
  · exact support_declared support
  · refine .inr (.inl ?_)
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    unfold Descriptors.Area at desc
    omega
  · exact nmiDeclared nmi

omit [Kernel.Proofs.NetworkConfig] in
private theorem returnReplay (hw : valid w) (f : BusCpu → BusCpu)
    (mem : (f (input e a)).external.ram = a.cpu.external)
    (same : ∀ st m older, f (UserInstr.perturb (input e a) st m older) =
      UserInstr.perturb (f (input e a)) st m older)
    (step : letI : Bindings := bindAt e a
      ∀ (u : Uart.Bus) trace, Frame InterruptReplay.Region a.cpu.external u.ram →
        let q := RunNmi.alternateInput (input e a) u trace
        X86.Machine.step q = some (.next (f q))) :
    Reexec w e a (f (input e a)) := by
  letI : Bindings := bindAt e a
  intro older m st fr
  have hf : Frame InterruptReplay.Region a.cpu.external m :=
    fun p hp => fr p (regularInterrupt hw hp)
  refine ⟨f (UserInstr.perturb (input e a) st m older),
    step ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ older) hf,?_⟩
  rw [same]
  exact Replayed.readOnly st older mem fr

end BootPair

namespace RunNmi

theorem Prepared.modelReplay (h : let y := raiseSignal (sig k) b
    Prepared (bindAt e y) (input e y)) : BootPair.ModelReplay w e sig k b :=
  BootPair.ModelReplay.nmiDelivery (BootPair.Delivery.prepared h)

theorem Returning.modelReplay (h : let y := raiseSignal (sig k) b
    Returning (bindAt e y) prev (input e y)) : BootPair.ModelReplay w e sig k b := by
  intro s source start model J x ctx
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  exact BootPair.ModelReplay.reexec
    (BootPair.returnReplay (e := e) (a := a) ctx.boot.1 (leave prev) rfl
      (fun _ _ _ => rfl) (fun u trace fr => (h.region u trace fr).step)) ctx

theorem ReturningUser.modelReplay (h : let y := raiseSignal (sig k) b
    ReturningUser (bindAt e y) prev (input e y)) : BootPair.ModelReplay w e sig k b := by
  intro s source start model J x ctx
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  exact BootPair.ModelReplay.reexec
    (BootPair.returnReplay (e := e) (a := a) ctx.boot.1 (leaveUser prev) rfl
      (fun _ _ _ => rfl) (fun u trace fr => (h.region u trace fr).step)) ctx

theorem ReturningNull.modelReplay (h : let y := raiseSignal (sig k) b
    ReturningNull (bindAt e y) prev (input e y)) : BootPair.ModelReplay w e sig k b := by
  intro s source start model J x ctx
  let a := raiseSignal (sig k) b
  letI : Bindings := bindAt e a
  exact BootPair.ModelReplay.reexec
    (BootPair.returnReplay (e := e) (a := a) ctx.boot.1 (leaveNull prev) rfl
      (fun _ _ _ => rfl) (fun u trace fr => (h.region u trace fr).step)) ctx

end RunNmi

end Kernel.Proofs.Direct
