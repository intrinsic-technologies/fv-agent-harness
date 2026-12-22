import Harness.Proofs.ResultErrorOps
import Harness.Proofs.ResultErrorLibrary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (slotSP CStringAt)
open _root_.JobChannel.Harness (literal)
open Overflow

variable {track : Prop} {origin s t u a : CPU} {xs ys path : Bytes} {pc next ret : Nat} {addr : Word}

structure Body (track : Prop) (origin s t : CPU) (ret pc : Nat) (xs : Bytes) : Prop where
  route : Route s t
  path : track → Safe origin t
  site : Binary.Site callCode t pc
  buf : Accum t xs
  frame : Changed s.external t.external (errorFootprint s)
  room : ToolsShared.Room s
  low : 0x103ef0120 ≤ (stackPtr s).toNat
  sp : stackPtr t = slotSP s 4
  code : gpr t 3 = gpr s 6
  ptr : gpr t 14 = 0x10000c000
  keep : Keep s t [0,1,2,3,4,5,6,7,8,9,10,11,14]
  rbx : memLoad t.external (slotSP s 4) 64 = gpr s 3
  r14 : memLoad t.external (slotSP s 3) 64 = gpr s 14
  rbp : memLoad t.external (slotSP s 2) 64 = gpr s 5
  resume : memLoad t.external (slotSP s 1) 64 = pcAt ret

theorem Body.space (h : Body track origin s t ret pc xs) : ToolsShared.Room t := by
  have low := h.low
  have high := h.room.2
  rw [ToolsShared.Room,h.sp,h.room.sp 4 (by decide)]
  omega

theorem Body.writable (h : Body track origin s t ret pc xs) : DataWritable t (pushAddr t) 8 := by
  have low := h.space.1
  have high := h.space.2
  exact h.buf.descriptor.image.write (.inr (by rw [h.space.push]; omega))

theorem Body.pathBytes (h : Body track origin s t ret pc xs)
    (src : CStringAt s 0x10002c0d0 path) (bound : path.length ≤ 299) :
    CStringAt t 0x10002c0d0 path := by
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have start : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  have low := h.low
  have size : (path ++ [0]).length = path.length + 1 := by simp
  have data := h.frame.bytes src.src.data (by omega) (by
    unfold errorFootprint Spills resetFields SpanAt
    intros
    omega)
  exact ⟨h.buf.descriptor.image.bytes data (.inl (by omega)),src.clean⟩

theorem Body.after (h : Body track origin s t ret pc xs) (out : LibraryReturn t u next ys)
    (safe : track → Safe t u) :
    Body track origin s u ret next ys := by
  have space := h.space.1
  have high := h.room.2
  have stored : (stackPtr t).toNat = (stackPtr s).toNat - 4*8 := by
    rw [h.sp,h.room.sp 4 (by decide)]
  have unchanged (i : Nat) (hi : i ≤ 4) :
      memLoad u.external (slotSP s i) 64 = memLoad t.external (slotSP s i) 64 := by
    have pos := h.room.sp i (by omega)
    have base : replyBufferAddr.toNat = 0x10002c200 := rfl
    have len : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have flag : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    exact out.frame.load _ _ (by omega)
      (by unfold libraryWrites Spills SpanAt; intros; omega)
  refine ⟨h.route.join out.route,fun g => (h.path g).join (safe g),
    ⟨out.ready,out.rip,wide,out.buf.descriptor.image.code callCodeFound⟩,
    out.buf,h.frame.trans (out.frame.widen ?_),h.room,h.low,(out.keep 4 (by decide)).trans h.sp,
    (out.keep 3 (by decide)).trans h.code,(out.keep 14 (by decide)).trans h.ptr,?_,
    (unchanged 4 (by decide)).trans h.rbx,(unchanged 3 (by decide)).trans h.r14,
    (unchanged 2 (by decide)).trans h.rbp,(unchanged 1 (by decide)).trans h.resume⟩
  · intro j hit
    rcases hit with d | d
    · left
      unfold Spills at d ⊢
      omega
    · exact Or.inr d
  · intro r ne
    exact (out.keep r (by
      have subset : ∀ j ∈ ([0,1,2,6,7,8,9,10,11] : List Reg),
          j ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,14] : List Reg) := by decide
      exact fun hit => ne (subset r hit))).trans (h.keep r ne)

theorem Body.returned {entry : Nat} (h : Body track origin s t ret pc xs)
    (push : ToolsTrace.Pushed t a entry (pcAt next)) (out : LibraryReturn t u next ys)
    (safe : track → Safe a u) (off : Away pc := by unfold Away; decide) :
    Body track origin s u ret next ys :=
  h.after out (fun g => .cons (offAt h.site.rip off) push.trace (safe g))

theorem Body.args (h : Body track origin s t ret pc xs) (step : ToolsTrace.Cursor callCode t u next)
    (keep : Keep t u [6,7]) : Body track origin s u ret next xs := by
  refine h.after ?_ (fun _ => callPath step.route)
  refine ⟨.ofLocal step.route,step.ready,step.rip,h.buf.same step.mem,?_,?_⟩
  · rw [step.mem]
    exact .refl
  · intro r ne
    apply keep
    have subset : ∀ j ∈ ([6,7] : List Reg), j ∈ ([0,1,2,6,7,8,9,10,11] : List Reg) := by decide
    exact fun hit => ne (subset r hit)

theorem Body.message (h : Body track origin s t ret pc xs) (lib : Library track)
    (dst : gpr t 7 = 0x10000c000) (src : gpr t 6 = addr) (msg : Message addr ys)
    (call : ToolsTrace.Pushed t a 0x1190 (pcAt next))
    (low : (pcAt next).toNat < memoryLimit Mem)
    (off : Away pc := by unfold Away; decide) :
    ∃ u, Body track origin s u ret next (xs ++ ys) := by
  have bounds := msg.range
  obtain ⟨u,out,safe⟩ := lib.string h.buf h.space (by omega) (.inr (by omega))
    (msg.source h.buf.descriptor.image) dst src call low
  exact ⟨u,h.returned call out safe off⟩

end JobChannel.HTTPS.Agent.ProcessResults.Err
