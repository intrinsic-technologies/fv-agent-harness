import Harness.Spec.Headline.Run
import Harness.Proofs.ProcessResultsSpec

set_option autoImplicit false
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next BytesAt pid)
open JobChannel.Harness JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def Visit (r : KernelRun) (k n : Nat) (e : Event) : Prop :=
  k ≤ e.issue ∧ Transport.entered Harness.Spec.Runtime.large r.state e.issue 1 ∧
    Next r.state 1 e.issue e.resume ∧ e.resume ≤ k+n

def Visits (r : KernelRun) (k n : Nat) (es : List Event) : Prop :=
  ∃ i f j tail, j ≤ k+n ∧ Calls r k i f j (es ++ tail)

def PipeCall (r : KernelRun) (e : Event) : Prop :=
  e.nr r = 27 ∧ e.buf r = 0 ∧ 0 ≤ e.code r

def FreePair (r : KernelRun) (j : Nat) : Prop :=
  let fd := fun (f : Fin 32) => Kernel.Spec.Platform.ramReadU16 (fsRam r j)
    (Transport.fdAddr ProcessView.link 1 f)
  fd 0 ≠ 0 ∧ fd 1 ≠ 0 ∧ fd 2 = 0 ∧ fd 3 = 0

def Birth (r : KernelRun) (fork : Event) (birth : Nat) (q : Fin 16) : Prop :=
  ProcessView.Files.Applied r.state fork.issue birth ∧ birth < fork.resume ∧
    3 ≤ q.val ∧ (pid r.state birth q).toNat = (fork.code r).toNat ∧
    Transport.procField ProcessView.link (r.state birth) q ProcessView.link.procStateOff = 1

def Reading (r : KernelRun) (e : Event) : Prop :=
  e.nr r = 0 ∧ e.fd r = 2 ∧ e.len r = 8192

def Pump (r : KernelRun) (es : List Event) : Prop :=
  ∀ e ∈ es, Reading r e ∨ e.nr r = 30

structure Window (r : KernelRun) (k n : Nat) (row : Row)
    (first fork shut : Event) (reads : List Event) (close : Event) : Prop where
  visits : Visits r k n (first :: fork :: shut :: (reads ++ [close]))
  pipe : PipeCall r first
  free : FreePair r first.issue
  created : Created r first row
  forked : FileCall r k fork (.fork 0)
  shutNr : shut.nr r = 5
  shutFd : shut.fd r = 3
  pump : Pump r reads
  closeNr : close.nr r = 5
  closeFd : close.fd r = 2

structure Endpoints (r : KernelRun) (row : Row)
    (shut : Event) (reads : List Event) (close : Event) : Prop where
  writer : CloseEnd r row shut true
  reader : CloseEnd r row close false
  input : ∀ e ∈ reads, Reading r e → PipeRead r row e

structure Contract (r : KernelRun) (k n : Nat) : Prop where
  create : ∀ first, Visit r k n first → PipeCall r first →
    FreePair r first.issue → ∃ row, Created r first row
  ends : ∀ row first fork shut reads close,
    Window r k n row first fork shut reads close → Endpoints r row shut reads close
  forked : ∀ fork, Visit r k n fork → FileCall r k fork (.fork 0) →
    0 < fork.code r → ∃ birth q, Birth r fork birth q
  read : ∀ row e, Visit r k n e → PipeRead r row e → 0 < e.code r →
    ∃ data, BytesAt (r.state e.resume) 1 (e.buf r) data ∧
      e.code r = data.length ∧ data.length ≤ 4096
  captured : ∀ row first fork shut reads close birth q all eof,
    Window r k n row first fork shut reads close → 0 < fork.code r →
    Birth r fork birth q → Drain r row reads all eof →
    Captured r row first.resume close.issue birth q reads (all.take captureLimit)
  waited : ∀ fork birth q w, Visit r k n fork → FileCall r k fork (.fork 0) →
    0 < fork.code r → Birth r fork birth q → fork.resume ≤ w.issue →
    Visit r k n w → Wait r (fork.code r).toNat w → w.buf r ≠ 0 →
    w.code r = fork.code r →
    ∃ status < 2^32, Status r q birth w status

def PhysicalCapture : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    Contract r (userStart r t) (t - userStart r t)

end Harness.Proofs.ProcessDisclosure.Capture
