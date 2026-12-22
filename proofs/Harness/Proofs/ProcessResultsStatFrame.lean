import Harness.Proofs.ProcessResultsStatArgs
import Harness.Proofs.ProcessResultsDecimalGuardSpec
import Harness.Proofs.ProcessResultsStatHexReturn
import Harness.Proofs.ProcessResultsStringReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1b4c body1b4cFound)
open _root_.JobChannel.Harness (literal)

structure Progress (s t : CPU) (mode uid size pc : Nat) (xs : Bytes) : Prop extends SavedSlots s t where
  route : ProcessTools.Path ProcessTools.OffGate s t
  site : Binary.Site body1b4c t pc
  room : ToolsShared.Room t
  space : StackRoom t
  bp : gpr t 5 = stackPtr t + 0xc0
  fields : Fields t mode uid size
  buf : PartialReply t xs
  ptr : pc ≠ 0x1b6a → gpr t 3 = 0x10000c000

variable {s t u a b : CPU} {mode uid size pc callPC ret : Nat} {xs ys bs : Bytes} {src : Word}

private theorem load (room : ToolsShared.Room a)
    (frame : Changed a.external b.external (libraryWrites a))
    (off n : Nat) (hi : off ≤ 0xc8) (small : n ≤ 64) :
    memLoad b.external (stackPtr a + BitVec.ofNat 64 off) n =
      memLoad a.external (stackPtr a + BitVec.ofNat 64 off) n := by
  have reply : replyBufferAddr.toNat = 0x10002c200 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold ToolsShared.Room at room
  have pos := bump_nat (stackPtr a) off (by omega)
  unfold bump at pos
  exact frame.load _ _ (by omega) (by unfold libraryWrites Spills SpanAt; intros; omega)

theorem Progress.push (h : Progress s t mode uid size pc xs) (p : Prepared t a callPC src) :
    DataWritable a (pushAddr a) 8 := by
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,p.sp]; exact h.room
  have sp := room.push
  unfold ToolsShared.Room at room
  exact (h.buf.same p.path.mem).image.write (.inr (by omega))

theorem Progress.advance (h : Progress s t mode uid size pc xs)
    (p : Prepared t a callPC src) (out : LibraryReturn a b ret ys)
    (path : ProcessTools.Path ProcessTools.OffGate a b)
    (fits : ys.length ≤ 16384) : Progress s b mode uid size ret ys := by
  have sp : stackPtr b = stackPtr a := out.keep 4 (by decide)
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,p.sp]; exact h.room
  have buf := out.buf.partial fits
  have cells := load room out.frame
  have copied : Fields b mode uid size := by
    constructor
    · rw [sp]
      change (memLoad b.external (stackPtr a + BitVec.ofNat 64 0x50) 32).toNat = mode
      rw [cells 0x50 32 (by decide) (by decide),p.sp,p.path.mem]
      exact h.fields.modeEq
    · rw [sp]
      change (memLoad b.external (stackPtr a + BitVec.ofNat 64 0x54) 32).toNat = uid
      rw [cells 0x54 32 (by decide) (by decide),p.sp,p.path.mem]
      exact h.fields.uidEq
    · rw [sp]
      change (memLoad b.external (stackPtr a + BitVec.ofNat 64 0x58) 64).toNat = size
      rw [cells 0x58 64 (by decide) (by decide),p.sp,p.path.mem]
      exact h.fields.sizeEq
  have before := h.toSavedSlots.trans (SavedSlots.same p.sp p.path.mem)
  have space : StackRoom a := by rw [StackRoom,p.sp]; exact h.space
  have saved : SavedSlots a b := by
    have reply : replyBufferAddr.toNat = 0x10002c200 := rfl
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    refine .ofChange space sp out.frame ?_
    unfold StackRoom at space
    unfold libraryWrites Spills SpanAt
    intros; omega
  refine ⟨before.trans saved,(h.route.join (guardedLocal p.path.route)).join path,
    ⟨out.ready,out.rip,wide,buf.image.code body1b4cFound⟩,?_,saved.room space,?_,copied,buf,
    fun _ => (out.keep 3 (by decide)).trans p.desc⟩
  · rw [ToolsShared.Room,sp]; exact room
  · rw [out.keep 5 (by decide),p.bp,h.bp,sp,p.sp]

theorem Progress.message (h : Progress s t mode uid size pc xs)
    (p : Prepared t a callPC src) (msg : Message src bs)
    (call : ToolsTrace.Pushed a u 0x1190 (pcAt ret))
    (lt : (pcAt ret).toNat < memoryLimit Mem)
    (small : xs.length < 16384) (fits : xs.length + bs.length ≤ 16384) :
    ∃ b, Progress s b mode uid size ret (xs ++ bs) := by
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,p.sp]; exact h.room
  obtain ⟨b,out⟩ := msg.invoke (h.buf.same p.path.mem) room p.dst p.arg small fits call lt
  have returned : LibraryReturn a b ret (xs ++ bs) := by
    refine ⟨.cons call.trace (.ofLocal out.path),out.ready,out.rip,.fit out.buf,
      out.frame.widen ?_,?_⟩
    · intro i hi
      rcases hi with spill | put | len
      · exact .inl (by unfold Spills at spill ⊢; omega)
      · exact .inr (.inl put)
      · exact .inr (.inr (.inl len))
    · intro i ne
      apply out.keep i
      intro bad
      simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with h | h | h | h | h | h <;> subst i <;> exact ne (by decide)
  exact ⟨b,h.advance p returned
    (.cons p.off call.trace (guardedLocal out.path)) (by rw [List.length_append]; exact fits)⟩

theorem Progress.decimal (h : Progress s t mode uid size pc xs) (num : Decimal.GuardedUnsigned)
    (p : Prepared t a callPC src) (call : ToolsTrace.Pushed a u 0x1270 (pcAt ret))
    (lt : (pcAt ret).toNat < memoryLimit Mem)
    (fits : xs.length + (literal (toString src.toNat)).length ≤ 16384) :
    ∃ b, Progress s b mode uid size ret (xs ++ literal (toString src.toNat)) := by
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,p.sp]; exact h.room
  obtain ⟨b,out,path⟩ := num (.fit (h.buf.same p.path.mem)) room p.dst call lt
  rw [p.arg] at out
  exact ⟨b,h.advance p out (.cons p.off call.trace path) (by rw [List.length_append]; exact fits)⟩

theorem Progress.octal (h : Progress s t mode uid size pc xs)
    (p : Prepared t a callPC src) (width : gpr a 2 = 1)
    (call : ToolsTrace.Pushed a u 0x14f0 (pcAt ret))
    (lt : (pcAt ret).toNat < memoryLimit Mem)
    (less : src.toNat < 8) (small : xs.length < 16384)
    (fits : xs.length + (literal (toString src.toNat)).length ≤ 16384) :
    ∃ b, Progress s b mode uid size ret (xs ++ literal (toString src.toNat)) := by
  have room : ToolsShared.Room a := by rw [ToolsShared.Room,p.sp]; exact h.room
  obtain ⟨b,out,path⟩ := Hex.oneDigit (h.buf.same p.path.mem) small room p.dst
    (by rw [p.arg]; exact less) width call lt
  rw [p.arg] at out
  exact ⟨b,h.advance p out
    (.cons p.off call.trace (guardedLocal path)) (by rw [List.length_append]; exact fits)⟩

end JobChannel.HTTPS.Agent.ProcessResults.Stat
