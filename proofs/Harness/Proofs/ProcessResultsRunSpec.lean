import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessDisclosureCapture

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

structure Parent (a : Tools.Action) (s t : CPU) (pc : Nat) : Prop extends SavedSlots s t where
  ready : ReadyToStep t
  ip : t.RIP = pcAt pc
  buf : PartialReply t []
  bp : gpr t 5 = stackPtr t + 0xc0
  path : Resident t.external 0x10002c0d0 (ToolsArgs.outputs a).first

structure Opened (r : KernelRun) (k : Nat) (row : ResultIO.Row) (first fork shut : ResultIO.Event) : Prop where
  pipe : Capture.PipeCall r first
  free : Capture.FreePair r first.issue
  created : ResultIO.Created r first row
  forked : ResultIO.FileCall r k fork (.fork 0)
  shutNr : shut.nr r = 5
  shutFd : shut.fd r = 3
  positive : 0 < fork.code r

inductive Started (r : KernelRun) (k n : Nat) (a : Tools.Action) (s : CPU)
    (live : Live) (l : Nat) (t : CPU) : Prop
  | pipe {first : ResultIO.Event} : live [first] l t → Parent a s t 0x1c48 →
      first.nr r = 27 → first.buf r = 0 → first.code r < 0 →
      (gpr t 0).toInt = first.code r → gpr t 15 = 0 → Started r k n a s live l t
  | fork {row : ResultIO.Row} {first fork shut close : ResultIO.Event} :
      live [first,fork,shut,close] l t → Parent a s t 0x1ff4 →
      Capture.Window r k n row first fork shut [] close → fork.code r < 0 →
      (gpr t 14).toInt = fork.code r → Started r k n a s live l t
  | parent {row : ResultIO.Row} {first fork shut : ResultIO.Event} :
      live [first,fork,shut] l t → Parent a s t 0x1c78 →
      Opened r k row first fork shut → (gpr t 14).toInt = fork.code r →
      memLoad t.external (gpr t 5 + (-48#64)) 32 = 2 → Started r k n a s live l t

def Start (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s}, Session r k n i f a live → a.tool = .run →
    live [] j s → Entry s f a → ∃ l t, j ≤ l ∧ ProcessResults.Run.Started r k n a s live l t

def Collect (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s t row first fork shut}, Session r k n i f a live → a.tool = .run →
    Entry s f a → live [first,fork,shut] j t → Parent a s t 0x1c78 →
    Opened r k row first fork shut → (gpr t 14).toInt = fork.code r →
    memLoad t.external (gpr t 5 + (-48#64)) 32 = 2 →
    ∃ (reads : List ResultIO.Event) (close : ResultIO.Event) (all : Bytes) (eof : Bool)
      (retries : List ResultIO.Event) (w : ResultIO.Event) (u : CPU),
      j ≤ w.resume ∧ live (first :: fork :: shut :: (reads ++ [close] ++ retries ++ [w])) w.resume u ∧
      Parent a s u 0x1d2f ∧ Capture.Window r k n row first fork shut reads close ∧
      ResultIO.Drain r row reads all eof ∧
      (∀ e ∈ retries, ResultIO.Wait r (fork.code r).toNat e ∧ e.code r = -11) ∧
      ResultIO.Wait r (fork.code r).toNat w ∧ w.code r ≠ -11 ∧
      (gpr u 0).toInt = w.code r ∧ (gpr u 14).toInt = fork.code r ∧
      w.buf r = (gpr u 5 + (-128#64)).toNat ∧
      (gpr u 3).toNat = (all.take ResultIO.captureLimit).length ∧
      Resident u.external 0x100042350 (all.take ResultIO.captureLimit)

def Report : Prop :=
  ∀ {f a s t child status} {out : Bytes}, Entry s f a → Parent a s t 0x1d3e →
    (gpr t 14).toInt = Int.ofNat child → status < 2^32 →
    memLoad t.external (gpr t 5 + (-128#64)) 32 = BitVec.ofNat 32 status →
    (gpr t 3).toNat = out.length → out.length ≤ ResultIO.captureLimit →
    Resident t.external 0x100042350 out →
    ∃ u, Route t u ∧ Output s u (ResultIO.formatted a (.child child status out))

def RunCommand (r : KernelRun) (k n : Nat) : Prop := Command r k n .run

end JobChannel.HTTPS.Agent.ProcessResults.Run
