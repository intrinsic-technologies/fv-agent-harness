import Harness.Proofs.ProcessResultsCommand
import Harness.Proofs.ProcessResultsReadCycle
import Harness.Proofs.ProcessResultsResetReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessResults.ReadFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open Controller (word natWord)

variable {s t u : CPU} {a : Tools.Action} {xs : Bytes} {f : Frame}
variable {r : KernelRun} {k n pc : Nat} {e : ResultIO.Event}

structure Path (a : Tools.Action) (s : CPU) : Prop where
  first : Resident s.external 0x10002c0d0 (a.first.bytes ++ [0])
  length : a.first.bytes.length ≤ 255
  clean : 0 ∉ a.first.bytes
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  space : StackRoom s

theorem Path.ofPrepared (ok : Tools.prepare f = some a)
    (first : Resident s.external 0x10002c0d0 (ToolsArgs.outputs a).first)
    (low : 0x103ef0408 ≤ (stackPtr s).toNat) (space : StackRoom s) : Path a s := by
  have under := (Tools.prepare_safe ok).first.2
  refine ⟨first,under.1,?_,low,space⟩
  rw [Tools.Path.bytes,List.mem_append]
  rintro (zero | zero)
  · exact (by decide : 0 ∉ literal "/work") zero
  · obtain ⟨x,mem,hit⟩ := List.mem_flatMap.mp zero
    have valid := (Tools.canonical under).2.2.2 x mem
    have no := valid.2.2.1
    simp [JobChannel.Harness.text] at no
    exact no.1 ((List.mem_cons.mp hit).resolve_left (by decide))

theorem Path.room (h : Path a s) : ToolsShared.Room s := by
  have := h.low
  have := h.space.2
  unfold ToolsShared.Room
  omega

theorem Path.string (h : Path a s) (image : Loaded s.external) :
    ToolsArgs.CStringAt s 0x10002c0d0 a.first.bytes := by
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have := h.length
  exact ⟨image.bytes h.first (.inl (by rw [List.length_append,List.length_singleton]; omega)),
    h.clean⟩

theorem Path.same (h : Path a s) (sp : stackPtr t = stackPtr s) (mem : t.external = s.external) :
    Path a t :=
  ⟨by rw [mem]; exact h.first,h.length,h.clean,by rw [sp]; exact h.low,
    by rw [StackRoom,sp]; exact h.space⟩

theorem Path.move {P : Nat → Prop} (h : Path a s) (sp : stackPtr t = stackPtr s)
    (delta : Changed s.external t.external P)
    (away : ∀ j, 0x10002c0d0 ≤ j → j < 0x10002c1d0 → ¬ P j) : Path a t := by
  have base : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have := h.length
  have size : (a.first.bytes ++ [0]).length ≤ 256 := by
    rw [List.length_append,List.length_singleton]
    omega
  exact ⟨delta.bytes h.first (by omega) (fun j _ _ => away j (by omega) (by omega)),
    h.length,h.clean,by rw [sp]; exact h.low,by rw [StackRoom,sp]; exact h.space⟩

theorem Path.put (h : Path a s) (sp : stackPtr t = stackPtr s)
    (delta : Changed s.external t.external (putFootprint s)) : Path a t := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have := h.low
  apply h.move sp delta
  unfold putFootprint Spills SpanAt
  intros; omega

theorem Path.reset (h : Path a s) (sp : stackPtr t = stackPtr s)
    (delta : Changed s.external t.external (resetFootprint s)) : Path a t := by
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have := h.low
  apply h.move sp delta
  unfold resetFootprint resetFields Spills SpanAt
  intros; omega

theorem readRequest (h : ReadRequest s xs) : Request s 0x1e07 := by
  refine ⟨h.site.ready,h.prior.image,h.site.rip,by decide,by rw [h.nr]; decide,
    fun _ => h.fd,?_⟩
  intro i hit
  rw [destinations,h.nr,h.addr,h.len] at hit
  change 0x100040350 ≤ i ∧ i < 0x100040350 + 4096 at hit
  exact .inl (by omega)

theorem readReturned (h : ReadRequest s xs) (ctx : Path a s)
    (ret : Resume r k n e s t 0x1e07) :
    ReadResume r e t xs ∧ gpr t 14 = 2 ∧ SavedSlots s t ∧ Path a t := by
  have sp : stackPtr t = stackPtr s := ret.kept 4 (by decide) (by decide) (by decide) (by decide)
  have delta : Changed s.external t.external (SpanAt inputArray 4096) := by
    have d := ret.frame
    unfold destinations at d
    rw [h.nr,h.addr,h.len] at d
    exact d
  have base : inputArray.toNat = 0x100040350 := rfl
  have low := ctx.low
  have after := ctx.move sp delta (by unfold SpanAt; intros; omega)
  have out := h.prior.move (t := t) delta (by unfold SpanAt; intros; omega)
  refine ⟨⟨ret.after,ret.maps,?_,⟨ret.ready,ret.ip,wide,out.image.code body1d87Found⟩,
    out,after.room,?_,?_,h.limit⟩,?_,.ofChange ctx.space sp delta ?_,after⟩
  · exact (ret.before.equal.regs.gpr 6).symm.trans h.addr
  · exact (ret.kept 8 (by decide) (by decide) (by decide) (by decide)).trans h.total
  · exact (ret.kept 12 (by decide) (by decide) (by decide) (by decide)).trans h.source
  · exact (ret.kept 14 (by decide) (by decide) (by decide) (by decide)).trans h.saved
  · unfold SpanAt
    intros; omega

theorem quietReturn (ctx : Path a s) (ret : Resume r k n e s t pc)
    (nr : gpr s 0 = 4 ∨ gpr s 0 = 5) :
    SavedSlots s t ∧ Path a t ∧ Changed s.external t.external (fun _ => False) := by
  have sp : stackPtr t = stackPtr s := ret.kept 4 (by decide) (by decide) (by decide) (by decide)
  have change : Changed s.external t.external (fun _ => False) := by
    have d := ret.frame
    unfold destinations at d
    rcases nr with h | h <;> rw [h] at d <;> exact d
  exact ⟨.ofChange ctx.space sp change (by simp),ctx.move sp change (by simp),change⟩

end JobChannel.HTTPS.Agent.ProcessResults.ReadFile
