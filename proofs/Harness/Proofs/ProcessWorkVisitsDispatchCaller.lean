import Harness.Proofs.ProcessWorkVisitsDispatchWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness
open ProcessResults (Caller Entry Output Past SavedSlots)

variable {main s t : CPU} {r : KernelRun} {k n i j u l : Nat} {f : Frame} {a : Tools.Action}

theorem InvokeSaved.start (argv : ArgvWords main.external)
    (ret : memLoad main.external 0x103feffb8 64 = pcAt 0x13)
    (caller : Caller main s) (sp : stackPtr s = 0x103fefeb0)
    (args : memLoad s.external 0x103feff50 64 = gpr main 12)
    (delta : Changed main.external s.external (SpanAt 0x103feff48 56)) :
    InvokeSaved main s := by
  have base : (0x103feff48 : Word).toNat = 0x103feff48 := rfl
  have top : (0x103feffb8 : Word).toNat = 0x103feffb8 := rfl
  refine ⟨argv.kept delta ?_,(delta.load 0x103feffb8 64 (by decide) ?_).trans ret,caller,sp,args⟩
  · unfold SpanAt
    rw [base]
    intros; omega
  · unfold SpanAt
    rw [base,top]
    intros; omega

theorem InvokeSaved.parser (h : InvokeSaved main s) (sp : stackPtr t = stackPtr s)
    (memory : Changed s.external t.external (ParserArea (stackPtr s).toNat)) :
    SavedSlots s t ∧ InvokeSaved main t := by
  have height : (stackPtr s).toNat = 0x103fefeb0 := by rw [h.sp]; rfl
  have top : (0x103feffb8 : Word).toNat = 0x103feffb8 := rfl
  have ptr : (0x103feff50 : Word).toNat = 0x103feff50 := rfl
  have kept := SavedSlots.ofChange h.caller.space sp memory (by
    rw [height]
    unfold ParserArea
    intros; omega)
  refine ⟨kept,h.argv.kept memory ?_,(memory.load 0x103feffb8 64 (by decide) ?_).trans h.ret,
    h.caller.move kept,sp.trans h.sp,(memory.load 0x103feff50 64 (by decide) ?_).trans h.args⟩
  · rw [height]
    unfold ParserArea
    intros; omega
  · rw [height,top]
    unfold ParserArea
    intros; omega
  · rw [height,ptr]
    unfold ParserArea
    intros; omega

namespace Invoke

theorem Reached.accepted (h : Reached r k i j u f l s) (w : Watch r k n u)
    {x : CPU} (selected : Selected f s) (go : ToolsTrace.Step s x) (tail : Path OffGate x t)
    (entry : Entry t f a) (saved : InvokeSaved main t) : InvokeAt r k n i j u f main := by
  rcases h.accept w selected entry.prepared go tail with cut | ⟨b,last,accepted⟩
  · exact .inl cut
  exact .inr ⟨b,t,last.lo,last.hi,last.quiet,last.past,last.active,.inl ⟨a,entry,accepted,saved⟩⟩

theorem Reached.rejected (h : Reached r k i j u f l s) (w : Watch r k n u)
    {origin : CPU} {result : Bool × Bytes} (rejected : Tools.prepare f = none)
    (path : Path OffGate s t) (out : Output origin t result) (saved : InvokeSaved main origin) :
    InvokeAt r k n i j u f main := by
  rcases h.ordinary w path with cut | ⟨b,_,last⟩
  · exact .inl cut
  exact .inr ⟨b,t,last.lo,last.hi,last.quiet,last.past,last.active,
    .inr ⟨rejected,origin,result,out,saved⟩⟩

end Invoke

end JobChannel.HTTPS.Agent.ProcessTools.Main
