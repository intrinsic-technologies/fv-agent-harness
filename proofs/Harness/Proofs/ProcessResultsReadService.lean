import Harness.Proofs.ProcessResultsReadCommand
import Harness.Proofs.WorkRead.ServiceSpec
import Harness.Proofs.ProcessWorkspaceReceipt

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (open_use read_record)
open Harness.Proofs.ProcessToolFiles (OpenUse)

variable {s t : CPU} {a : Tools.Action} {f : Frame} {pc : Nat}
variable {r : KernelRun} {k n i : Nat} {first e : ResultIO.Event} {es : List ResultIO.Event}

private theorem issue (accepted : ToolIO.Accepted r k e.issue i f a)
    (tool : a.tool = .readFile) (ret : Resume r k n e s t pc) :
    WorkRead.Issue r k n i e.issue f a s :=
  ⟨ret.lo,Nat.lt_of_lt_of_le ret.next.order ret.hi,ret.call,ret.before,accepted,tool⟩

theorem Opened.atUse (opened : Opened r k i f a first) (kernel : Kernel)
    (cov : r.Covered (k+n)) (past : Past r k e.issue i f (first :: es))
    (reads : ∀ d ∈ es, d.nr r = 0) (ret : Resume r k n e s t pc) :
    OpenUse r k e.issue 2 (Workspace.work a.first) first.issue := by
  have bound := Nat.le_trans (Nat.le_of_lt ret.next.order) ret.hi
  have earlier := (past.calls.2.1 first (by simp)).2.1.order
  refine open_use (e := first) kernel (cov.mono bound) ret.before.user past (by simp)
    opened.file.1.1 opened.file.1.2.1 ?_ ?_ ?_
  · rw [ResultIO.Event.code,opened.fd]; decide
  · rw [opened.fd]; rfl
  · intro d mem lo
    rcases List.mem_cons.mp mem with eq | prior
    · subst d
      omega
    · rw [reads d prior]; decide

theorem service (kernel : Kernel) (cov : r.Covered (k+n))
    (svc : WorkRead.Service r k n) (normal : WorkRead.ReadsRegular r k n) :
    Service r k n := by
  constructor
  · intro i f a s t e accepted tool ret path nr arg flags mode
    obtain ⟨ok,answer⟩ := svc.opening (issue accepted tool ret) nr arg flags mode path.first
    obtain ⟨file,result,fd⟩ := answer.returned _ ret.hi ret.next
    exact ⟨file,fun nonneg => fd _ rfl (result.mpr nonneg)⟩
  · intro i f a first es s t e opened tool past reads accepted ret nr fd len
    have record := read_record (fd := 2) (want := 8192) (e := first)
      past opened.accepted tool (opened.atUse kernel cov past reads ret)
    obtain ⟨_,answer⟩ := svc.reading (issue accepted tool ret) nr fd len record
    have file := (answer.returned _ ret.hi ret.next).1
    exact ⟨file,normal ret.lo ret.hi ret.next ret.call file⟩
  · intro i f a first es s t pc e opened tool past reads accepted ret nr fd
    have used := opened.atUse kernel cov past reads ret
    obtain ⟨_,answer⟩ := svc.closing (issue accepted tool ret) nr fd
      ⟨rfl,Workspace.work a.first,first.issue,used⟩
    exact (answer.returned _ ret.hi ret.next).1

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
