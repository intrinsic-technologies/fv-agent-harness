import Kernel.Proofs.RunNmiSlotIngress
import Kernel.Proofs.SlotModelTrapPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {b c x y : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o : StepObs} {op : Form}
variable {I : Invariant} {J : Strengthening} {rx : Rx} {t u : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem trapSupport (p : Addr) (h : SlotModel.Trap.Support p) : ¬ Excluded p := by
  rcases h with code | pt | data | ist
  · exact support_public _ (.inl code)
  · exact support_public _ (.inr (.inl pt))
  · exact support_public _ (.inr (.inr data))
  intro hit
  unfold SlotModel.Trap.Ist at ist
  rcases UserRun.excluded_cases hit with dma | nmi
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    omega
  · rw [InterruptFrame.inside] at nmi
    omega

theorem trapRetirement (h : SlotModel.Trap.Retirement w e sig k x c o op)
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  obtain ⟨z,issue,_⟩ := h.bus
  have eq := RunSecurity.bus_unique issue.uniform.1 left
  subst z
  have held := issue.frame
  rw [(raised_fields (sig k) x).2.2.2.2.1] at held
  have kept : Frame Excluded x.cpu.external t.external.ram :=
    held.mono fun p hp hit => trapSupport p (SlotModel.Trap.Support.workspace hit) hp
  have twin := ctx.pair.twinOfReplay same kept right
    (fun st agree => issue.uniform.2 st trapSupport agree)
  refine ctx.twinAfter same left right twin ?_ (.inl ?_)
  · rw [issue.ram,(raised_fields (sig k) x).2.2.2.2.1]
    exact pre.write _
  · exact (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans
      (h.before.raise (sig k)).free

theorem trapEffects (h : SlotModel.Trap.Checked w e sig k x c o)
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  have same : CpuEq x y := normal.elim And.left And.left
  rcases h with pause | ⟨_,r⟩
  · cases pause with
    | enter p => exact Prepared.entryEffects p.prepared ctx same pre left right
    | leave p =>
      have eq := normal.resolve_right fun bad => Bool.noConfusion (bad.2.symm.trans p.trip.block.2)
      exact ctx.liveEffects eq pre p.toKernelTrip.replayableLeave left right
  · exact trapRetirement r ctx same pre left right

end Kernel.Proofs.Direct.RunNmi
