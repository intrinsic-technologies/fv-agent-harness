import Kernel.Proofs.UserCopyRunPair
import Kernel.Proofs.RunNmiTrapIngress
import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.RunServiceCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open RunService (Running Preserves bufBase source)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b c x y : PlatformState} {k n : Nat} {o : StepObs} {t u : BusCpu}
  {I : Invariant} {J : Strengthening} {D : Addr → Prop} {L : Addr → UInt8 → Prop}

namespace Copy

theorem privateReady (h : SlotModel.HighCert.Ready w e x) :
    PrivateBacked x.cpu.external := by
  intro p hp
  rcases hp with ⟨dma,_⟩ | ⟨stack,lo⟩ | ⟨lo,hi,_⟩
  · exact h.aperture p dma
  · exact h.backed p ⟨lo,stack.2⟩
  · apply h.aperture
    change 0x1605000 ≤ p.toNat at lo
    change p.toNat < 0x1606000 at hi
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    omega

theorem privateTrace (trace : SlotModel.HighCert.Trace D L w e sig k x c o) :
    PrivateBacked x.cpu.external := by
  cases trace with
  | issue wit => exact privateReady wit.ready
  | enter ready _ _ => exact privateReady ready
  | leave ready seg pause =>
    have en := SlotModel.HighCert.Trace.enter (D := D) (J := L) ready seg pause
    exact fun p hp => en.present (privateReady ready p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Agree.low : Agree (fun _ => False) x y :=
  fun _ _ impossible => impossible.elim

theorem Agree.live (pair : Pair J w e rx sig b k x y)
    (selected : ∀ p, HighCert.Dma p → D p → Excluded p →
      Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k p) : Agree D x y :=
  fun p dma hd excluded => pair.ram.2 p (selected p dma hd excluded)

end Copy

variable {pkt other : RxCompletion} {cs ds : List RxCompletion}
  {p i j : Nat} {f g : ByteArray} {whole : Bool} {l r : PlatformState}

theorem Context.copyKernelEffects (ctx : Context I (Stage (Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (trace : SlotModel.HighCert.KernelTrace D L w e sig k x c o) (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  have pre := Copy.privateTrace trace.trace
  cases trace with
  | issue wit => exact ctx.copyEffects (normal.elim And.left And.left) pre wit read left right
  | pause pause => exact (RunNmi.slotInterruptLocal pause.slot ctx normal pre).2 _ _ left right

theorem Context.copyTrapSecure (ctx : Context I (Stage (Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (trace : SlotModel.HighCert.TrapSecure D L w e sig k x c o) (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  cases trace with
  | issue wit _ => exact ctx.copyTrapEffects (normal.elim And.left And.left) pre wit read left right
  | pause h => exact RunNmi.trapEffects (.inl h) ctx normal pre left right

end Kernel.Proofs.Direct.RunIngress
