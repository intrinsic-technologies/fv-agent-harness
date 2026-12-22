import Harness.Proofs.ProcessToolsKept

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsShared
open ToolsElf (dispatchCode dispatchFound target)
open Kernel.Spec.Guarantees.ProcessView (Next Attribution Call)
open Harness.Spec.Headline Harness.Spec.Runtime

variable {s t u x : CPU} {f : Frame} {a : Action}
  {r : KernelRun} {k n j l i : Nat} {who : Attribution}

structure Choice (s t : CPU) (f : Frame) : Prop extends Selected f t where
  ready : ReadyToStep t
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  memory : Changed s.external t.external (ParserArea (stackPtr s).toNat)

theorem AtSetup.choice (start : AtSetup s f) :
    ∃ t, Path (Guarded f) s t ∧ Choice s t f := by
  obtain ⟨g,path,ready,ip,sp,v,bp,delta⟩ := start.tracedKept
  obtain ⟨m,t,test,branch,result,one,regs⟩ := v.branchKept ready ip
  have middle : OffGate m := by unfold OffGate; rw [test.rip]; decide
  have guard : Guarded f g := by
    refine ⟨fun _ => v,?_⟩
    rw [ip]
    intro bad
    exact False.elim ((by decide : pcAt 0x18d9 ≠ ToolIO.dispatchPC) bad)
  refine ⟨t,(Path.parser path).join (.cons guard test.trace
    (.cons middle.guarded branch.trace (.nil _))),⟨result,branch.rip,one⟩,branch.ready,
    (congrFun regs 4).trans sp,(congrFun regs 5).trans bp,?_⟩
  rw [branch.mem,test.mem]
  exact delta

structure Target (s u : CPU) (f : Frame) (a : Action) : Prop where
  prepared : prepare f = some a
  site : Binary.Site dispatchCode u (target a.tool)
  verdict : Verdict u f
  sp : stackPtr u = stackPtr s
  bp : gpr u 5 = gpr s 5
  memory : Changed s.external u.external (ParserArea (stackPtr s).toNat)

theorem Target.off (h : Target s u f a) : OffGate u := by
  unfold OffGate
  rw [h.site.rip]
  cases a.tool <;> decide

theorem Choice.input (h : Choice s t f) (ok : prepare f = some a) :
    Binary.Site dispatchCode t 0x18e1 ∧ dword t 3 = BitVec.ofNat 32 a.tool.tag.toNat := by
  have ip := h.ip
  rw [ok] at ip
  refine ⟨⟨h.ready,ip,wide,h.verdict.mem.code dispatchFound⟩,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [dword,BitVec.toNat_setWidth,h.verdict.tag,ToolsArgs.decode_tag_eq (prepare_safe ok).tool,
    BitVec.toNat_ofNat]

theorem Choice.target (h : Choice s t f) (ok : prepare f = some a)
    (path : ToolsTrace.Cursor dispatchCode t u (ToolsElf.target a.tool))
    (regs : gpr u = gpr t) : Target s u f a := by
  have v := h.verdict
  refine ⟨ok,path.toSite,⟨by rw [path.mem]; exact v.mem,by rw [regs]; exact v.tag,v.len,
    by rw [path.mem]; exact v.input,by rw [regs]; exact v.decision,?_⟩,
    (congrFun regs 4).trans h.sp,(congrFun regs 5).trans h.bp,by rw [path.mem]; exact h.memory⟩
  intro act eq
  rw [path.mem]
  exact v.result act eq

end JobChannel.HTTPS.Agent.ProcessTools
