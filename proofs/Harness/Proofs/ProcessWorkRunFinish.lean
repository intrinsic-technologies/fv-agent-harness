import Harness.Proofs.ProcessWorkRunChildren
import Harness.Proofs.ProcessWorkRunDiagDigits
import Harness.Proofs.ProcessWorkRunDiagLine
import Harness.Proofs.ProcessWorkRunWriteLoop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.Harness
open Harness.Spec.Runtime Harness.Spec.Headline ToolsShared ToolsEffects
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (link)
open ProcessWorkspace (CompilerPath AllocationVacancy ScratchCalls)
open ProcessResults.Run (PartialPump PartialWait)
open Harness.Proofs.ProcessDisclosure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private theorem formatFailure {s : CPU} (start : Binary.Site body209a s 0x2143)
    (mem : Loaded s.external) (room : Diagnostic.Stack (stackPtr s))
    (base : gpr s 5 = stackPtr s + 0xc0) (neg : (gpr s 0).toInt < 0) :
    ∃ t, ProcessResults.Route s t ∧ Child.Offer t := by
  obtain ⟨a,pa,sa,ha,spA,bpA,save,temp,arg,src⟩ := Diagnostic.prepare start mem room rfl base
  obtain ⟨b,pb,sb,hb,spB,bpB,err,desc⟩ := Diagnostic.text sa ha spA arg src
  obtain ⟨c,n,pc,sc,hc,small,spC,bpC,tempC⟩ := Diagnostic.number sb hb spB
    (bpB.trans bpA) (by rw [err,save]; exact neg) (desc.trans temp)
  obtain ⟨d,pd,sd,hd,spD,bpD⟩ := Diagnostic.newline sc hc small spC bpC tempC
  have ptr : gpr d 5 + (-0xa8#64) = Diagnostic.descriptor (stackPtr s) := by
    rw [bpD,BitVec.add_assoc] <;> rfl
  have len : gpr d 5 + (-0xa0#64) = Diagnostic.descriptor (stackPtr s) + 8 := by
    rw [bpD,Diagnostic.descriptor,BitVec.add_assoc,BitVec.add_assoc] <;> rfl
  obtain ⟨e,pe,fd,_,size,stack,_⟩ := Wire.diagnostic sd
    (hd.image.read (by rw [ptr]; exact room.areas.1))
    (hd.image.read (by rw [len]; exact room.areas.2.1))
  have nz : gpr e 2 ≠ 0 := by
    rw [size,len,hd.count]
    intro eq
    have val := congrArg BitVec.toNat eq
    rw [JobChannel.Controller.natWord (by omega)] at val
    change n+1 = 0 at val
    omega
  have spE : stackPtr e = stackPtr s := stack.trans spD
  obtain ⟨t,pt,offer⟩ := Child.enterWrite pe.toSite (by rw [pe.mem]; exact hd.image)
    (by rw [spE]; exact room.low) (by rw [spE]; have := room.high; omega) fd nz
  have route := (((ProcessResults.Route.ofLocal pa).join pb).join pc).join pd
  exact ⟨t,(route.append pe.route).join pt,offer⟩

theorem diagnostic {r : KernelRun} {k n : Nat} {q row : Fin 16} {b h l : Nat} {s : CPU}
    (w : Child.Trace r q k n b h) (nonzero : q ≠ 0) (visit : Child.Visit r q b h l s)
    (ip : s.RIP = pcAt 0x2143) (image : Loaded s.external) (room : ProcessResults.StackRoom s)
    (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (base : gpr s 5 = stackPtr s + 0xc0) (neg : (gpr s 0).toInt < 0)
    (live : ∀ u, b ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (writer : ChildCreate.Binding (r.state l) q 1 row true) : Child.NonFile r q h := by
  have start : Binary.Site body209a s 0x2143 :=
    ⟨visit.active.ready,ip,ToolsShared.wide,image.code body209aFound⟩
  obtain ⟨t,path,offer⟩ := formatFailure start image ⟨low,room.2⟩ base neg
  exact visit.writes w nonzero live writer path offer

theorem children {r : KernelRun} {k n : Nat} {forms : ProcessTools.Forms}
    (resolve : ProcessPath.Plan) (validate : ProcessFiles.Exec.Validate)
    (commit : ProcessFiles.Exec.Commit) (safe : ProcessFilePool.SafeReply)
    (choice : ProcessSwitch.ChoiceVisits)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (user : FirstUser r.state k) (files : ProcessView.Files.History large r.state k (k+n))
    (retained : Capture.PendingRetention r k n) (drain : PartialPump r k n)
    (wait : PartialWait r k n) (order : ChildStatus.WaitOrder)
    (proof : ProcessTools.RunProof Observed r k n) (origins : Capture.ToolOrigins r k n)
    (scratch : ScratchCalls r k n) (vacancy : AllocationVacancy r k n)
    (paths : CompilerPath r k n) : Children r k n :=
  childrenOfDiagnostic resolve validate commit safe choice kernel cov pv sim sites user
    files retained drain wait order proof origins scratch vacancy paths (@diagnostic r k n)

end Harness.Proofs.ProcessWorkRun
