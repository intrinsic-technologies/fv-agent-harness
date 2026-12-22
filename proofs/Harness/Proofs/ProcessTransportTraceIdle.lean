import Harness.Proofs.ProcessTransportSendTraceDepthSpec
import Harness.Proofs.ProcessTransportProtectedIdle
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessScrubDepthHelper
import Harness.Proofs.ProcessServiceCallsAdvance

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut CertQuiet helperCleanStackDepthThrough)
open _root_.Harness.Spec.Headline (serviceUser)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem SendTrace.returnLater {r : KernelRun} {i l : Nat} {s u : Slot.CPU}
    (first : Boundary r i s) (last : Boundary r l u) (le : i ≤ l)
    (sp : stackPtr u = stackPtr s + 8) : i < l := by
  refine Nat.lt_of_le_of_ne le ?_
  rintro rfl
  have same : stackPtr u = stackPtr s :=
    (last.agree.regs.gpr ⟨4,by decide⟩).trans (first.agree.regs.gpr ⟨4,by decide⟩).symm
  rw [same] at sp
  have impossible := congrArg BitVec.toNat sp
  rw [BitVec.toNat_add,show (8 : CoreTransfer.Word).toNat = 8 by rfl] at impossible
  have := (stackPtr s).isLt
  omega

namespace SendTrace
variable {r : KernelRun} {k i t top : Nat} {Q R : Nat → Prop}

abbrev Sources (r : KernelRun) (i l top : Nat) : Prop :=
  ServiceTrace.During (fun q => serviceUser r q = true →
    (stackPtr (slotCpu r q)).toNat ≤ top) i l

theorem Sources.raise {l larger : Nat} (h : Sources r i l top) (le : top ≤ larger) :
    Sources r i l larger :=
  fun q iq ql user => Nat.le_trans (h q iq ql user) le

def Runs (r : KernelRun) (k i t top : Nat) (Q : Nat → Prop) : Prop :=
  (ServiceTrace.During (HelperStep r k t) i t ∧ HelperCut r t) ∨
    ∃ l, i ≤ l ∧ l ≤ t ∧
      (ServiceTrace.During (HelperStep r k t) i l ∧ CleanLow r i l ∧
        Sources r i l top ∧ LibFoot.Above r i l top) ∧ Q l

theorem Runs.bind (a : Runs r k i t top Q)
    (b : ∀ j, i ≤ j → j ≤ t → ServiceTrace.During (HelperStep r k t) i j →
      Q j → Runs r k j t top R) : Runs r k i t top R := by
  rcases a with cut | ⟨j,ij,jt,⟨prev,front,bound,kept⟩,q⟩
  · exact .inl cut
  rcases b j ij jt prev q with ⟨done,last⟩ | ⟨l,jl,lt,⟨steps,rest,nextBound,more⟩,answer⟩
  · exact .inl ⟨prev.join done,last⟩
  exact .inr ⟨l,Nat.le_trans ij jl,lt,⟨prev.join steps,front.join rest,
    ServiceTrace.During.join bound nextBound,kept.join more⟩,answer⟩

theorem Runs.finish (a : Runs r k i t top Q)
    (b : ∀ l, i ≤ l → Q l → CleanLow r i l → Sources r i l top → LibFoot.Above r i l top → R l) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t R := by
  rcases a with cut | ⟨l,il,lt,⟨steps,clean,depth,above⟩,q⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,b l il q clean depth above⟩

theorem follow (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) {s u : Slot.CPU}
    (run : ServiceTrace.Run r k t) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (path : Track top s u) (initial : s.RIP ≠ pcAt 0x1a82)
    (last : u.RIP.toNat < 0x100004c6e) : Runs r k i t top fun l => Boundary r l u := by
  rcases helperCleanStackDepthThrough advanceSteps quiet run.horizon run.view run.forms
    path.protectedPath path.stable path.depth initial ki it
    before (fun {_} dest => TlsEntrySp.Observation.low dest last) with cut | ⟨l,il,lt,steps,after,clean,depth,above⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,⟨steps,clean,depth,above⟩,after⟩

end SendTrace

theorem tracePushIdleDepth (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) (protect : StablePush) : TracePushIdleDepth := by
  intro r k i t d j s vs cfg z run ki it before reach frame rd skip limit safe target low
  obtain ⟨u,fr,path,saved,sp,zero,delta⟩ := SendTrace.idle (n := d) protect frame rd skip
    (Nat.lt_trans limit (by decide)) safe target low
  have final : u.RIP.toNat < 0x100004c6e := by rw [fr.rip]; exact limit
  refine SendTrace.Runs.finish (SendTrace.follow advanceSteps quiet run ki it before path
    (by rw [frame.rip]; decide) final) ?_
  intro l il after clean depth above
  exact ⟨SendTrace.returnLater before after il sp,u,after,reach,fr,saved,sp,zero,delta,clean,depth,above⟩

theorem tracePushIdle (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (protect : StablePush) : TracePushIdle :=
  TracePushIdleDepth.forget (tracePushIdleDepth advanceSteps quiet protect)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
