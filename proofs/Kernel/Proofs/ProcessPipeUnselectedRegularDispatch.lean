import Kernel.Proofs.ProcessPipeFreshDispatch
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {i : Slot} {j u : Nat} {ip : Addr} {f : Fin 32} {o : Fin 128}

theorem DispatchRoute.regularWrite
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (atJ : traceWith e sig b j = Checked.Execution.traceWith e sig b j)
    (ju : j < u) (quiet : FreshQuiet (traceWith e sig b) j u)
    (fd : (traceWith e sig b j).cpu.GPR[7] = bump f.val)
    (slot : slotNumber (traceWith e sig b j).cpu.external i f = o.val + 1)
    (kind : ofKind (traceWith e sig b j).cpu.external o.val = 1) :
    let a := traceWith e sig b u
    a.cpu.GPR[6] = bump f.val ∧ slotNumber a.cpu.external i f = o.val + 1 ∧
      ofKind a.cpu.external o.val = 1 := by
  have fr := FsRun.SameChannels.of_files (quiet.frame (Nat.le_of_lt ju) (Nat.le_refl _))
  obtain ⟨_,_,_,ent,_,_,_,_,_,_,_,fresh,hd,mt⟩ := route
  have arg := freshArguments (a := traceWith e sig b u) ent.origin fresh hd mt
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [atJ] at fd
    exact arg.fd.trans fd
  · rw [FsRun.slot_read,FsRun.fd_low,← fr.fd,← FsRun.fd_low,← FsRun.slot_read]
    exact slot
  apply BitVec.eq_of_toNat_eq
  rw [(fields _ o).1,← fr.kind o,← (fields (traceWith e sig b j).cpu.external o).1,kind]

end Kernel.Proofs.Direct.ProcessPipeCall
