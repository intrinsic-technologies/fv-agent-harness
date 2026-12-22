import Harness.Proofs.ProcessToolsMkdir

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (wrapperCode wrapperFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u b y : CPU} {ret : Nat}

structure Wrapper.Resumed (u b : CPU) : Prop where
  ready : ReadyToStep b
  ip : b.RIP = BitVec.add u.RIP (2#64)
  mem : b.external = u.external
  regs : ∀ r ∈ libFixed, gpr b r = gpr u r

structure Wrapper.Back (t b y : CPU) (ret : Nat) : Prop where
  path : ToolsTrace.LocalPath wrapperCode b y
  ready : ReadyToStep y
  ip : y.RIP = pcAt ret
  mem : y.external = b.external
  sp : stackPtr y = stackPtr t
  regs : ∀ r ∈ preserved, gpr y r = gpr t r
  result : gpr y 0 = gpr b 0

theorem Wrapper.back (push : ToolsTrace.Pushed t a 0x2250 (pcAt ret))
    (layout : LibLayout wrapperCode a) (hit : LibAt wrapperCode a u 0x225d (libSpill a))
    (post : Wrapper.Resumed u b) : ∃ y, Wrapper.Back t b y ret := by
  have top : stackTop a = pcAt ret := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  have entry : Binary.Site wrapperCode b 0x225f :=
    ⟨post.ready,by rw [post.ip,hit.rip]; rfl,hit.wide,CodeIn.of_external_eq post.mem hit.text⟩
  obtain ⟨y,path,ready,ip,mem,sp,bp,same⟩ := Wrapper.leave entry layout (post.mem.trans hit.mem)
    ((post.regs 4 (by decide)).trans hit.sp) (by rw [top]; exact push.resume)
  refine ⟨y,path,ready,ip.trans top,mem,by rw [sp,push.sp,pushAddr,BitVec.sub_add_cancel],
    ?_,same 0 (by decide) (by decide)⟩
  intro r hr
  by_cases base : r = 5
  · subst r
    exact bp.trans (push.keep 5 (by decide))
  have incl : ∀ r ∈ preserved, r ≠ 5 → r ≠ 4 ∧ r ∈ libFixed ∧
      r ∈ ([3,12,13,14,15] : List Reg) := by decide
  obtain ⟨n4,fixed,saved⟩ := incl r hr base
  rw [same r n4 base,post.regs r fixed,hit.saved r saved,push.keep r (by simpa using n4)]

namespace Installer

def ParentArea (j : Nat) : Prop := Below j ∨ SpanAt 0x10002c0d9 1 j

structure ParentBack (s y : CPU) : Prop where
  site : Binary.Site installer y 0x182f
  delta : Changed s.external y.external ParentArea
  regs : ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg), gpr y r = gpr s r

theorem ParentTrap.back (call : ParentCall s t) (h : ParentTrap t a u)
    (loaded : Loaded s.external) (post : Wrapper.Resumed u b) :
    ∃ y, ToolsTrace.LocalPath wrapperCode b y ∧ ParentBack s y ∧ gpr y 0 = gpr b 0 := by
  obtain ⟨y,p⟩ := Wrapper.back h.push h.layout h.atTrap post
  have delta : Changed s.external y.external ParentArea := by
    rw [p.mem,post.mem]
    exact (call.diff.widen (fun _ h => Or.inr h)).trans (h.diff.widen (fun _ h => Or.inl h))
  have site : Binary.Site installer y 0x182f :=
    ⟨p.ready,p.ip,call.site.wide,(delta.live loaded).code installerFound⟩
  refine ⟨y,p.path,⟨site,delta,?_⟩,p.result⟩
  intro r hr
  have incl : ∀ r ∈ ([3,4,5,12,13,14,15] : List Reg),
      (r = 4 ∨ r ∈ preserved) ∧ (r = 5 ∨ r ∈ libFixed) := by decide
  obtain ⟨l,r'⟩ := incl r hr
  exact (show gpr y r = gpr t r by
    rcases l with rfl|h
    · exact p.sp
    · exact p.regs _ h).trans (by
    rcases r' with rfl|h
    · exact call.bp
    · exact call.same _ h)

end Installer
end JobChannel.HTTPS.Agent.ProcessTools
