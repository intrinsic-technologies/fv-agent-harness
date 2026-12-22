import Harness.Proofs.WorkRead.LoopSpec
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)

open _root_.JobChannel.Harness
open Harness.Spec.Headline
open ProcessResults (Entry Route Request Resume PartialReply StackRoom inputArray destinations
  putFootprint)
open Controller (word natWord)

variable {r : KernelRun} {k n pc : Nat} {e : ResultIO.Event} {f : Frame}
  {a : Tools.Action} {s t : CPU} {xs : Bytes}

theorem Context.room (ctx : Context a s) : ToolsShared.Room s := by
  have lo := ctx.low
  have hi := ctx.space.2
  unfold ToolsShared.Room
  omega

theorem Context.exchange (ctx : Context a s) (sp : stackPtr t = stackPtr s)
    (bp : gpr t 5 = gpr s 5)
    (first : Resident t.external 0x10002c0d0 (ToolsArgs.outputs a).first) :
    Context a t := by
  refine ⟨ctx.prepared,first,by rw [sp]; exact ctx.low,?_,?_⟩
  · rw [StackRoom,sp]; exact ctx.space
  · rw [bp,sp,ctx.bp]

theorem Context.same (ctx : Context a s) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    Context a t :=
  ctx.exchange sp bp (by rw [mem]; exact ctx.first)

theorem Context.move {P : Nat → Prop} (ctx : Context a s)
    (frame : Changed s.external t.external P)
    (off : ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c1d0 → ¬ P j)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    Context a t := by
  obtain ⟨f,prep⟩ := ctx.prepared
  have decoded := (ToolsArgs.toolArgs_model_matches_prepare f).trans prep
  obtain ⟨_,eq,bound,_⟩ := (ToolsArgs.toolArgs_model_work_confined decoded).1.layout
  have len : (ToolsArgs.outputs a).first.length ≤ 256 := by
    rw [eq,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  exact ctx.exchange sp bp (frame.bytes ctx.first (by omega)
    (by intro j lo hi; exact off j (by omega) (by omega)))

theorem Context.put (ctx : Context a s) (frame : Changed s.external t.external (putFootprint s))
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    Context a t := by
  have base : ProcessResults.replyBufferAddr.toNat = 0x10002c200 := rfl
  have size : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have stack := ctx.low
  refine ctx.move frame ?_ sp bp
  unfold putFootprint Spills SpanAt
  intros
  omega

theorem Context.resume (ctx : Context a s) (buf : PartialReply s xs)
    (res : Resume r k n e s t pc)
    (low : ∀ j, destinations s j → 0x100030200 ≤ j) :
    Context a t ∧ PartialReply t xs := by
  refine ⟨ctx.move res.frame ?_ (res.kept 4 (by decide) (by decide) (by decide) (by decide))
    (res.kept 5 (by decide) (by decide) (by decide) (by decide)),buf.move res.frame low⟩
  intro j _ hi hit
  have := low j hit
  omega

theorem readSpan (nr : gpr s 0 = 0) (dest : gpr s 6 = inputArray)
    (size : gpr s 2 = 8192) (j : Nat) (hit : destinations s j) :
    0x100040350 ≤ j ∧ j < 0x100040350 + 4096 := by
  rw [destinations,nr,dest,size] at hit
  exact hit

theorem openRequest (site : Binary.Site readEntryCode s 0x1d9a)
    (image : Loaded s.external) (nr : gpr s 0 = 4) : Request s 0x1d9a := by
  refine ⟨site.ready,image,site.rip,by decide,by rw [nr]; decide,?_,?_⟩
  · intro bad
    rw [nr] at bad
    exact False.elim ((by decide : ¬ ((4 : Word) = 0 ∨ (4 : Word) = 1)) bad)
  · intro j hit
    rw [destinations,nr] at hit
    exact False.elim hit

theorem readRequest (site : Binary.Site body1d87 s 0x1e07)
    (image : Loaded s.external) (nr : gpr s 0 = 0) (fd : gpr s 7 = 2)
    (dest : gpr s 6 = inputArray) (size : gpr s 2 = 8192) : Request s 0x1e07 := by
  refine ⟨site.ready,image,site.rip,by decide,by rw [nr]; decide,fun _ => fd,?_⟩
  intro j hit
  have := readSpan nr dest size j hit
  exact .inl (by omega)

theorem closeRequest (ready : ReadyToStep s) (ip : s.RIP = pcAt pc)
    (whereAt : pc = 0x1dc8 ∨ pc = 0x1ee8)
    (image : Loaded s.external) (nr : gpr s 0 = 5) : Request s pc := by
  refine ⟨ready,image,ip,?_,by rw [nr]; decide,?_,?_⟩
  · rcases whereAt with rfl | rfl <;> decide
  · intro bad
    rw [nr] at bad
    exact False.elim ((by decide : ¬ ((5 : Word) = 0 ∨ (5 : Word) = 1)) bad)
  · intro j hit
    rw [destinations,nr] at hit
    exact False.elim hit

end JobChannel.HTTPS.Agent.WorkRead
