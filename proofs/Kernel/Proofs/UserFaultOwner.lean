import Kernel.Proofs.UserFaultCaller
import Kernel.Proofs.UserRunOutcome

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field role_eq RoleStep RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16} {j : Fin 32} {t : BusCpu}

structure Owner (i : Fin 16) (b : PlatformState) : Prop where
  root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i
  current : ramReadU32 b.cpu.external lm.currentSlotAddr = i.val.toUInt32
  runnable : field b i lm.procStateOff = 1

theorem Owner.frame (h : Owner i b) (root : c.cpu.CR3 = b.cpu.CR3)
    (fr : Frame SysTransition.GuardBytes b.cpu.external c.cpu.external) : Owner i c := by
  have roles : Frame RoleBytes b.cpu.external c.cpu.external := fr.mono fun _ hp => .inr hp
  have state : field c i lm.procStateOff = field b i lm.procStateOff :=
    role_eq roles i (by decide) (by decide)
  exact ⟨root.trans h.root,(SysTransition.same_current fr).trans h.current,
    state.trans h.runnable⟩

theorem guards_stable {p : Addr} (hp : SysTransition.GuardBytes p) : UserRun.Stable i p := by
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  rcases hp with cur | ⟨u,role⟩
  · unfold Window at cur
    omega
  · unfold Window at role
    omega

theorem Owner.retired [Kernel.Proofs.NetworkConfig] (h : Owner i b) (atK : RunSecurity.At I w e sig a k b)
    (r : UserRun.Retired w e sig k b i t) :
    Owner i (complete e (raiseSignal (sig k) b) t).1 :=
  h.frame r.writes.system.2.1 ((r.full_frame atK).mono fun _ hp => guards_stable hp)

theorem Owner.exit (h : Owner i b) (keep : Kept b c)
    (run : AtExit i j (view b) (view c)) : Owner i c :=
  h.frame keep.root run.guards

theorem AtSchedule.current (run : AtSchedule (view b) (view c)) :
    ramReadU32 c.cpu.external lm.currentSlotAddr = ramReadU32 b.cpu.external lm.currentSlotAddr :=
  SysTransition.same_current run.guards

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
