import Harness.Proofs.ProcessToolsMainStart
import Harness.Proofs.ProcessToolsLaunchSpec
import Harness.Proofs.ProcessToolsFirstReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution FirstVisit)
open ToolsShared ToolsArgs ToolsEffects Installer Harness.Spec.Runtime
open Main (ReturnPC)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j : Nat} {who : Attribution}
    {s w t a u b : CPU}

theorem InstallEntry.firstSaved (h : InstallEntry s) (data : DataWords s.external)
    (saved : ReturnPC s.external) :
    ∃ w t a u, Path OffGate s u ∧ StartupTrap w t a u ∧ ReturnPC w.external := by
  have index : manifest[0]? = some compiler := rfl
  have parent : hasParent compiler := rfl
  obtain ⟨x,first,delta,scan⟩ := firstByte h.site h.mem data
    (entry_here h.mem data index) h.sp h.bp h.index
  have ok : dword s 12 = 1 := by rw [dword,h.success]; rfl
  rw [ok] at scan
  obtain ⟨w,skip,same,atEnd⟩ := scan.firstParent
  have slash := (atEnd.resolve_right (fun bad => bad.1 parent)).2
  obtain ⟨t,name⟩ := slash.terminateName parent
  obtain ⟨a,u,trap⟩ := name.trap slash.mem slash.sp
  have frame : SetupFrame s := ⟨h.ret,h.saved⟩
  have d : Changed s.external w.external SetupArea := by rw [same]; exact delta
  refine ⟨w,t,a,u,?_,⟨frame.keep d,slash,name,trap⟩,saved.setup d⟩
  exact (Path.early (((first.join skip).join name.path).join
    (.one name.site.rip trap.push.trace))).join (.late trap.atTrap.path)

theorem BeforeMkdir.firstSaved (launch : ToolsLaunch) (img : r.world.elfTools = ToolsElf.image)
    (first : FirstUser r.state k) (cov : r.Covered (k+n)) (owns : CommandIssues r k n who)
    (hi : j ≤ k+n) (vis : FirstVisit r.state 1 j) :
    ∃ w t a u, BeforeMkdir r k j (guest r j) w t a u ∧ ReturnPC w.external := by
  have start := (launch img first cov).2 j hi vis
  obtain ⟨z,p,entry,data,ret⟩ := Main.enter start.loaded start.sample.ready start.ip start.sp start.words
  obtain ⟨w,t,a,u,q,trap,saved⟩ := entry.firstSaved data ret
  exact ⟨w,t,a,u,⟨⟨start.sample,start.clear⟩,.first vis,taken_first owns hi vis,p.join q,trap⟩,saved⟩

theorem StartupTrap.toOpenSaved (h : StartupTrap w t a u) (saved : ReturnPC w.external)
    (resume : Wrapper.Resumed u b) (ok : gpr b 0 = 0 ∨ gpr b 0 = -17) :
    ∃ z, PendingOpen b z 0 compiler 1 ∧ ReturnPC z.external := by
  obtain ⟨y,path,back,result⟩ := h.trap.back h.name h.slash.mem resume
  have good : acceptable (gpr y 0) := by
    rw [result]
    rcases ok with ok | ok <;> rw [ok] <;> decide
  obtain ⟨c,route,delta,scan⟩ := back.success h.slash (by rfl) good
  obtain ⟨z,args,same,call⟩ := scan.fileCall
  have d : Changed w.external z.external SetupArea := by
    rw [same]
    exact delta.widen (by unfold SetupArea CopyArea Below StackBelow; intros; omega)
  exact ⟨z,⟨(Path.late path).join (.early (route.join args)),h.caller.keep d,call⟩,saved.setup d⟩

end JobChannel.HTTPS.Agent.ProcessTools
