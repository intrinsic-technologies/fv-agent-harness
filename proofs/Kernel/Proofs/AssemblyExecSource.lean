import Kernel.Proofs.AssemblyExecStartLookup
import Kernel.Proofs.AssemblyExecMixed
import Kernel.Proofs.FamilyExecPreVectorBridge
import Kernel.Proofs.ExecValidateReturnKeepArgs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
open SlotModel.HighCert (ExecTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

theorem handlerTables
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) (start : AtResolveUser u.regs u.ram z)
    (mt : Direct.Matches z (view c)) (sel : Selected w e i c) :
    RuntimeTables w u.ram := by
  have f := routeOutside ent route
  have records := setupRecords start mt
  apply src.resources.tables.fields (f.mono fun _ hp =>
    ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
  intro p lo hi _
  have recd : Records p := ⟨by omega,by omega⟩
  rw [← records p recd]
  exact sel.ready.present p recd.input

def ValidateEntry (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (u : View) : Resume.Post :=
  fun _ c => Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
    ∃ z, Direct.Matches z (view c) ∧ Frame (Resume.StableByte w) z.ram c.cpu.external ∧
      ((∃ v, AtRefusal u.regs v z ∧ v ≠ KernelObjects.Dispatch.kBlock ∧
        Frame PreKept (execStack u.regs u.ram) z.ram) ∨
       ∃ n r, n < 256 ∧ n ≠ 2 ∧ AtValidate u.regs r n z ∧ ExecArgs r ∧
         SavedFrame u.regs r ∧ Frame PreKept (execStack u.regs u.ram) r)

def SourceEnd (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a : PlatformState) :
    Resume.Post := fun l c =>
  ∃ u, ExecRoute i (view a) u ∧ RuntimeTables w u.ram ∧ i ≠ 0 ∧ ValidateEntry w e i u l c

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
