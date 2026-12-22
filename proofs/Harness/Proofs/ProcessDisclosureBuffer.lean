import Harness.Proofs.ProcessDisclosureInputs
import Kernel.Proofs.ProcessPipeCallReadExit
import Kernel.Proofs.ProcessPipeCallPause
import Kernel.Proofs.PrepQuietReadTables

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees.ProcessView (BytesAt)
open Kernel.Proofs.Direct Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (read_dword)
open JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {row : Row} {u n t : Nat} {e : Event}

theorem countWord (r : KernelRun) (row : Row) (t : Nat) :
    pipeWord r row t 16 = SysRead.available (r.state t).cpu.external row :=
  (read_dword (fsRam r t) (Pipe.countAddr row) (by rw [Pipe.count_nat]; omega)).symm

theorem headWord (r : KernelRun) (row : Row) (t : Nat) :
    pipeWord r row t 12 = (Pipe.head (r.state t).cpu.external row).toNat :=
  (read_dword (fsRam r t) (Pipe.headAddr row) (by rw [Pipe.head_nat]; omega)).symm

theorem writerWord (r : KernelRun) (row : Row) (t : Nat) :
    pipeWord r row t 8 = (SysRead.writers (r.state t).cpu.external row).toNat :=
  (read_dword (fsRam r t) _ (SysRead.writer_area row).1).symm

def RingFrame (r : KernelRun) (row : Row) (u v : Nat) : Prop :=
  Frame (Kernel.Proofs.Direct.Window (Pipe.dataAddr row).toNat 4096)
    (r.state u).cpu.external (r.state v).cpu.external

def readChunk (r : KernelRun) (row : Row) (u n : Nat) :=
  List.ofFn fun i : Fin n => ramReadByte (fsRam r u)
    (Pipe.ring row (Pipe.head (fsRam r u) row) i.val)

theorem destination
    (data : ProcessPipeCall.ReadBytes 1 row (view (r.state u)) n
      (r.state e.resume).cpu.external)
    (args : ProcessPipeCall.Arguments r.state e.issue (view (r.state u)))
    (tree : UserState.Tree (r.state u).cpu.external 1)
    (tables : Frame (c6iMetalLayout.slotTables 1).contains
      (r.state u).cpu.external (r.state e.resume).cpu.external) :
    BytesAt (r.state e.resume) 1 (e.buf r) (readChunk r row u n) := by
  intro i hi
  simp only [readChunk,List.length_ofFn] at hi
  obtain ⟨q,map,byte⟩ := data i hi
  rw [args.ptr] at map
  refine ⟨true,q,(ProcessPipeCall.addressKeep tree tables).mp map,?_⟩
  simp only [readChunk,List.getElem_ofFn]
  exact byte

end Harness.Proofs.ProcessDisclosure.Capture
