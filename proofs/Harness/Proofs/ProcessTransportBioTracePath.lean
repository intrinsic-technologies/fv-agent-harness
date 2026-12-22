import Harness.Proofs.LibFootAbove
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessTransportBioTraceChecks
import Harness.Proofs.ProcessServiceCallsStack
import Harness.Proofs.ProcessScrubStackHelper
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet helperCleanStackThrough)
open _root_.Harness.Spec.Headline
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

def TraceCut (r : KernelRun) (k a t : Nat) : Prop :=
  ServiceTrace.During (HelperStep r k t) a t ∧ HelperCut r t

structure TraceAt (r : KernelRun) (k a i t top : Nat) (s : Slot.CPU) : Prop where
  here : Boundary r i s
  beginAt : k ≤ a
  le : a ≤ i
  bound : i ≤ t
  steps : ServiceTrace.During (HelperStep r k t) a i
  clean : CleanLow r a i
  above : LibFoot.Above r a i top

variable {r : KernelRun} {k a i j t top : Nat} {s u b x : Slot.CPU}

theorem TraceAt.split (h : TraceAt r k a i t top s) {Q : Nat → Prop}
    (path : ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t Q) :
    TraceCut r k a t ∨ ∃ l, i ≤ l ∧ l ≤ t ∧
      ServiceTrace.During (HelperStep r k t) a l ∧ Q l := by
  have join {l : Nat} (rest : ServiceTrace.During (HelperStep r k t) i l) :
      ServiceTrace.During (HelperStep r k t) a l := by
    intro m lo hi
    rcases Nat.lt_or_ge m i with left | right
    · exact h.steps m lo left
    · exact rest m right hi
  rcases path with ⟨steps,cut⟩ | ⟨l,le,lt,steps,out⟩
  · exact .inl ⟨join steps,cut⟩
  · exact .inr ⟨l,le,lt,join steps,out⟩

theorem TraceAt.walk (h : TraceAt r k a i t top s) (run : ServiceTrace.Run r k t)
    (helper : ServiceTrace.AdvanceThrough ∧ CertQuiet)
    (walk : SenderWalk top s u) (away : s.RIP ≠ pcAt ServiceSite.post)
    (last : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) :
    TraceCut r k a t ∨ ∃ l, i ≤ l ∧ TraceAt r k a l t top u := by
  rcases h.split (helperCleanStackThrough helper.1 helper.2 run.horizon run.view run.forms
      walk.path walk.stable away
      (Nat.le_trans h.beginAt h.le) h.bound h.here last) with
    cut | ⟨l,le,hi,path,here,clean,above⟩
  · exact .inl cut
  · exact .inr ⟨l,le,here,h.beginAt,Nat.le_trans h.le le,hi,path,h.clean.join clean,h.above.join above⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
