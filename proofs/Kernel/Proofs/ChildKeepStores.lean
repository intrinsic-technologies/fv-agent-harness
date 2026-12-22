import Kernel.Proofs.ChildKeepFrame
import Kernel.Proofs.SysTransitionKernelPark

namespace Kernel.Proofs.Direct.ChildKeep
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition (StoresAvoid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p : Addr} {q : Fin 16} {r : Nat} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {t : Nat} {a c : PlatformState} {o : StepObs}
  {D K : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem AllRows.not_header (q : Fin 16) (h : Window (0x212960 + 4120 * q.val) 12 p) :
    ¬ AllRows p := by
  rintro ⟨i,hi⟩
  unfold ChildRow.Body Window at hi
  unfold Window at h
  omega

theorem PhysKeep.used (q : Fin 16) (h : Window (0x212960 + 4120 * q.val) 4 p)
    (keep : PhysKeep p) : q.val < 4 := by
  unfold Window at h
  rcases keep with keep | row
  · rcases keep.nat with h | h | ⟨i,hi,h⟩ | h | h <;> omega
  exact (AllRows.not_header (p := p) q (by unfold Window; omega) row).elim

theorem ParkKeep.used (q : Fin 16) (h : Window (0x212960 + 4120 * q.val) 4 p)
    (boot : q.val < 4) : ParkKeep p := by
  let i : Fin 4 := ⟨q.val,boot⟩
  refine .inl (.inr (.inr (.inr (.inr ⟨i,?_⟩))))
  rw [SysTransition.pipe_nat]
  first | exact h | exact .inl h

theorem ExceptRow.used (park : ∀ a, ParkKeep a → K a) (phys : ∀ a, K a → PhysKeep a)
    (q : Fin 16) (h : Window (0x212960 + 4120 * q.val) 4 p) :
    ExceptRow K r p ↔ q.val < 4 := by
  refine ⟨fun kept => PhysKeep.used q h (phys _ kept.1),fun boot => ?_⟩
  refine ⟨park _ (ParkKeep.used q h boot),?_⟩
  rintro ⟨i,_,row⟩
  exact AllRows.not_header (p := p) q (by unfold Window at h ⊢; omega) ⟨i,row⟩

theorem ParkKeepExcept.used (q : Fin 16) (h : Window (0x212960 + 4120 * q.val) 4 p) :
    ParkKeepExcept r p ↔ q.val < 4 :=
  ExceptRow.used (fun _ hp => hp) (fun _ hp => hp.phys) q h

variable [Kernel.Proofs.NetworkConfig]

theorem trap_keep (sub : ∀ p, K p → PhysKeep p)
    (step : SlotModel.HighCert.TrapSecure D J w e sig t a c o) (hw : valid w)
    (avoid : StoresAvoid K e sig t a) : Frame K a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  exact fr.trans (device_frame_on step.edge ret step.dma (SysTransition.trap_bar step)
    fun p hp => (sub p hp).nic hw)

theorem AllRows.trap (step : SlotModel.HighCert.TrapSecure D J w e sig t a c o) (hw : valid w)
    (avoid : StoresAvoid AllRows e sig t a) : Frame AllRows a.cpu.external c.cpu.external :=
  trap_keep (fun _ h => h.phys) step hw avoid

theorem ParkKeep.preservation : Preservation ParkKeep where
  frame := ParkKeep.frame
  other := by intro m n r fr p ne; exact ParkKeepExcept.frame fr ne
  used := ParkKeepExcept.used
  stack := ParkKeep.kstack
  trap := trap_keep fun _ hp => hp.phys

end Kernel.Proofs.Direct.ChildKeep
