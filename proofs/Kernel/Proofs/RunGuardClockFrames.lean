import Kernel.Proofs.ColdGuardRngSession
import Kernel.Proofs.LoaderBoundaryLaunch
import Kernel.Proofs.ProcRecoveryLoadPublic
import Kernel.Proofs.RoleLoaderFinishFrame
import Kernel.Proofs.RoleLoaderStackState

namespace Kernel.Proofs.Direct.NetRun.Calibration
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open RoleLoader
open ColdGuard (SessionByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {r : Role} {i : Fin 16} {p : Addr} {x y z t : View}

theorem validateBytes (r : Role) (hp : SessionByte p) : ValidateKeep r p := by
  have := proc_nat r.slot
  unfold SessionByte Window at hp
  unfold ValidateKeep BeforeValidate Window
  omega

theorem checkBytes (hp : SessionByte p) : CheckKeep p := by
  unfold SessionByte Window at hp
  exact check_outside (by omega)

theorem argBytes (hp : SessionByte p) : ExecKeep p := by
  unfold SessionByte Window at hp
  unfold ExecKeep ArgCopyKeep Window
  omega

theorem imageBytes (i : Fin 16) (hp : SessionByte p) : ImageKeep i p := by
  unfold SessionByte Window at hp
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

theorem unmapBytes (i : Fin 16) (hp : SessionByte p) : OutsideUnmap i 0x123fef0 p := by
  have h := imageBytes i hp
  refine ⟨?_,h.2.1,h.2.2.1⟩
  unfold SessionByte Window at hp
  simp only [Window,BitVec.reduceToNat]
  omega

theorem stackBytes (i : Fin 16) (hp : SessionByte p) : StackKeep i p := by
  unfold SessionByte Window at hp
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

theorem finishBytes (i : Fin 16) (hp : SessionByte p) : FinishKeep i p := by
  have := proc_nat i
  unfold SessionByte Window at hp
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem pipeBytes (hp : SessionByte p) : PipeKeep p := by
  unfold SessionByte Window at hp
  rcases hp with freq | session
  · exact PipeKeep.low (by omega)
  · exact PipeKeep.high (by omega) (by unfold Window; omega)

theorem validation (c : Validating w r x y) (ok : Validated w r y z)
    (h : LoadReady w r z t) : Frame SessionByte x.ram t.ram := by
  obtain ⟨_,setup,call⟩ := h.calls
  exact (((c.frame.mono fun _ => validateBytes r).trans
    (ok.frame.mono fun _ => checkBytes)).trans
    (setup.frame.mono fun _ => argBytes)).trans
    (call.frame.mono fun _ => unmapBytes r.slot)

theorem mapping (out : ProcRecovery.Load.BootPost r.slot 0x123fef0 0x123ff50 x y)
    (mapped : StackMapped r.slot 0x123fef0 0x123ff50 y z) :
    Frame SessionByte x.ram z.ram :=
  ((out.frame.mono fun _ => ImageKeep.load).trans mapped.state.boot_frame).mono
    fun _ => imageBytes r.slot

theorem directory (d : Directory x y) (call : Handoff y z) :
    Frame SessionByte x.ram z.ram := by
  refine (d.frame.mono ?_).trans (call.frame.mono fun _ => pipeBytes)
  intro p hp
  unfold SessionByte Window at hp
  unfold DirectoryKeep Window
  omega

theorem launch {model : PlatformState} (h : LoaderBoundary.Launch w model x y) :
    Frame SessionByte x.ram y.ram := by
  apply h.frame.mono
  unfold SessionByte Window
  intros
  omega

end Kernel.Proofs.Direct.NetRun.Calibration
