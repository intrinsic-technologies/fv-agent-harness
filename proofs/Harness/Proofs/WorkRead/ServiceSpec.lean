import Harness.Proofs.WorkRead.Spec
import Harness.Proofs.ProcessResultsRead
import Harness.Proofs.ProcessToolsSample

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call Next)

structure Issue (r : KernelRun) (k n i j : Nat) (f : Frame) (a : Tools.Action) (s : CPU) : Prop where
  lo : k ≤ j
  hi : j < k+n
  call : Call large r.state 1 j
  sample : ProcessTools.Sample r j 1 s
  accepted : ToolIO.Accepted r k j i f a
  tool : a.tool = .readFile

structure Answer (r : KernelRun) (k n i j : Nat) (op : Workspace.Op) (ok : Bool) : Prop where
  receipt : Receipt r k (k+n) (j,1) (.direct i ⟨op,ok⟩)
  returned : ∀ l ≤ k+n, Next r.state 1 j l →
    ResultIO.FileCall r k ⟨j,l⟩ op ∧
    (ok = true ↔ 0 ≤ (r.state l).cpu.GPR[0].toInt) ∧
    (∀ path, op = .openFile 2 path {} 0 → ok = true → (r.state l).cpu.GPR[0] = 2)

structure Service (r : KernelRun) (k n : Nat) : Prop where
  opening : ∀ {i j f a s}, Issue r k n i j f a s → gpr s 0 = 4 →
    gpr s 7 = 0x10002c0d0 → gpr s 6 = 0 → gpr s 2 = 0 →
    Resident s.external 0x10002c0d0 (Harness.Spec.ToolsArgs.outputs a).first →
    ∃ ok, Answer r k n i j (.openFile 2 (Workspace.work a.first) {} 0) ok
  reading : ∀ {i j f a s}, Issue r k n i j f a s → gpr s 0 = 0 →
    gpr s 7 = 2 → gpr s 2 = 8192 → OpenRecord r k j 1 (.read 2 8192) →
    ∃ ok, Answer r k n i j (.read 2 8192) ok
  closing : ∀ {i j f a s}, Issue r k n i j f a s → gpr s 0 = 5 →
    gpr s 7 = 2 → OpenRecord r k j 1 (.close 2) →
    ∃ ok, Answer r k n i j (.close 2) ok

def ReadsRegular (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {e : ResultIO.Event}, k ≤ e.issue → e.resume ≤ k+n → Next r.state 1 e.issue e.resume →
    Call large r.state 1 e.issue → ResultIO.FileCall r k e (.read 2 8192) →
    0 ≤ e.code r → Harness.Proofs.ProcessResults.RegularRead r k n e

end JobChannel.HTTPS.Agent.WorkRead
