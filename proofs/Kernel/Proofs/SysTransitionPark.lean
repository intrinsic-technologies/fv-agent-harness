import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.ProcessRunStores
import Kernel.Proofs.SysTransitionReload

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.ProcessRun (lm field role_workspace field_load ProcStore RoleStep)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i u : Fin 16} {x y : View} {b c : PlatformState} {m m' : Ram}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {s : TraceStates} {ip : Addr}

def SavedFrame (i : Fin 16) := Window (procTF i).toNat 176

theorem SavedFrame.input {p : Addr} (hp : SavedFrame i p) : Inputs p :=
  ((Schedule.procTF_inside i).2.2 p hp.1 hp.2).input

theorem savedFrameInside (i : Fin 16) : Inside (SavedFrame i) (procTF i) 176 :=
  ⟨(Schedule.procTF_inside i).1,(Schedule.procTF_inside i).2.1,fun _ lo hi => ⟨lo,hi⟩⟩

structure RetryWords (i : Fin 16) (old : PlatformState) (m : Ram) : Prop where
  ax : procWord i m 14 = regRax old.cpu
  di : procWord i m 9 = regRdi old.cpu
  si : procWord i m 10 = regRsi old.cpu
  dx : procWord i m 11 = regRdx old.cpu

theorem RetryWords.frame (h : RetryWords i b m) (fr : Frame (SavedFrame i) m m') :
    RetryWords i b m' := by
  have eq (n : Nat) (small : n < 22) : procWord i m' n = procWord i m n :=
    fr.load ((savedFrameInside i).sub (8*n) 8 (by omega))
  exact ⟨(eq 14 (by decide)).trans h.ax,(eq 9 (by decide)).trans h.di,
    (eq 10 (by decide)).trans h.si,(eq 11 (by decide)).trans h.dx⟩

structure BlockedAt (i : Fin 16) (b c : PlatformState) : Prop extends AtSchedule (view c) where
  stored : Frame Inputs (memStore b.cpu.external (stateCell i) 2#32) c.cpu.external

theorem BlockedAt.store (a : BlockedAt i b c) : ProcStore b c i 688 2#32 := by
  have fr := a.stored
  rw [state_field] at fr
  exact fr.mono fun _ hp => .inl (role_workspace hp)

theorem BlockedAt.state (a : BlockedAt i b c) : field c i lm.procStateOff = 2 :=
  ProcStore.dword (d := 2) a.store (by decide) (by decide)

theorem BlockedAt.savedFrame (a : BlockedAt i b c) (u : Fin 16) :
    Frame (SavedFrame u) b.cpu.external c.cpu.external := by
  refine Frame.trans ?_ (a.stored.mono fun _ hp => hp.input)
  have address := state_nat i
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp lo hi
  unfold SavedFrame Window at hp
  rw [procTF_nat] at hp
  by_cases same : i.val = u.val <;> omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
