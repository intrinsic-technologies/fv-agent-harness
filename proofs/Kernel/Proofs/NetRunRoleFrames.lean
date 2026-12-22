import Kernel.Proofs.LoaderBoundaryLaunch
import Kernel.Proofs.NetRunFirst
import Kernel.Proofs.ProcRecoveryLoadPublic
import Kernel.Proofs.RoleLoaderFinishFrame
import Kernel.Proofs.RoleLoaderStackState

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {r : Role} {i : Fin 16} {p : Addr} {x y z t : View}

theorem BudgetBytes.validate (r : Role) (hp : BudgetBytes p) : ValidateKeep r p := by
  have := proc_nat r.slot
  unfold BudgetBytes Window at hp
  unfold ValidateKeep BeforeValidate Window
  omega

theorem BudgetBytes.check (hp : BudgetBytes p) : CheckKeep p := by
  unfold BudgetBytes Window at hp
  exact check_outside (by omega)

theorem BudgetBytes.args (hp : BudgetBytes p) : ExecKeep p := by
  unfold BudgetBytes Window at hp
  unfold ExecKeep ArgCopyKeep Window
  omega

theorem BudgetBytes.image (i : Fin 16) (hp : BudgetBytes p) : ImageKeep i p := by
  unfold BudgetBytes Window at hp
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

theorem BudgetBytes.unmap (i : Fin 16) (hp : BudgetBytes p) : OutsideUnmap i 0x123fef0 p := by
  have h := BudgetBytes.image i hp
  refine ⟨?_,h.2.1,h.2.2.1⟩
  unfold BudgetBytes Window at hp
  simp only [Window,BitVec.reduceToNat]
  omega

theorem BudgetBytes.stack (i : Fin 16) (hp : BudgetBytes p) : StackKeep i p := by
  unfold BudgetBytes Window at hp
  exact StackKeep.low i (by omega) (by unfold StackScratch Window; omega)

theorem BudgetBytes.finish (i : Fin 16) (hp : BudgetBytes p) : FinishKeep i p := by
  have := proc_nat i
  unfold BudgetBytes Window at hp
  unfold FinishKeep Registry.contextBytes Window
  omega

theorem BudgetBytes.pipes (hp : BudgetBytes p) : PipeKeep p := by
  unfold BudgetBytes Window at hp
  exact PipeKeep.high (by omega) (by unfold Window; omega)

namespace Loader

theorem validation (c : Validating w r x y) (ok : Validated w r y z)
    (h : LoadReady w r z t) : Frame BudgetBytes x.ram t.ram := by
  obtain ⟨_,setup,call⟩ := h.calls
  exact (((c.frame.mono fun _ => BudgetBytes.validate r).trans
    (ok.frame.mono fun _ => BudgetBytes.check)).trans
    (setup.frame.mono fun _ => BudgetBytes.args)).trans
    (call.frame.mono fun _ => BudgetBytes.unmap r.slot)

theorem mapping (out : ProcRecovery.Load.BootPost r.slot 0x123fef0 0x123ff50 x y)
    (mapped : StackMapped r.slot 0x123fef0 0x123ff50 y z) :
    Frame BudgetBytes x.ram z.ram :=
  ((out.frame.mono fun _ => ImageKeep.load).trans mapped.state.boot_frame).mono
    fun _ => BudgetBytes.image r.slot

theorem directory (d : Directory x y) (call : Handoff y z) :
    Frame BudgetBytes x.ram z.ram := by
  refine (d.frame.mono ?_).trans (call.frame.mono fun _ => BudgetBytes.pipes)
  intro p hp
  unfold BudgetBytes Window at hp
  unfold DirectoryKeep Window
  omega

theorem launch {model : PlatformState} (h : LoaderBoundary.Launch w model x y) :
    Frame BudgetBytes x.ram y.ram := by
  apply h.frame.mono
  unfold BudgetBytes Window
  intros
  omega

end Loader
end Kernel.Proofs.Direct.NetRun
