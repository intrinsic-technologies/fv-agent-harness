import Harness.Proofs.Controller.Pull

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}
variable [Separate σ]

theorem Pull.resume (h : Pull img u t a data)
    (e : Session a .reply replyAddr a [] data rs z)
    (point : Reading img origin u 0x183) (bound : data.length ≤ replyMax)
    (ret : CoreTransfer.Returned a z.state v) :
    Back img t z.state 0x19a [] replyAddr.toNat v := by
  have sp := h.sp.trans point.sp
  apply h.call.back e ret (by decide) (by rw [sp]; decide)
  intro _
  rw [sp]
  exact ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left bound _) (by decide)⟩

theorem Pull.restore (h : Pull img u t a data)
    (file : inputMain.found img) (start : Listening img origin d)
    (point : Reading img origin u 0x183) (items : gpr u 14 = itemsAddr)
    (e : Session a .reply replyAddr a [] data rs z) (bound : data.length ≤ replyMax)
    (ret : CoreTransfer.Returned a z.state v) (val : v = 0 ∨ v = 2) :
    ∃ y, Compiled.Cursor inputMain z.state y 0x1b0 ∧ Reading img origin y 0x1b0 ∧
      gpr y 13 = v ∧ gpr y 7 = word data.length ∧ gpr y 14 = itemsAddr := by
  have back := h.resume e point bound ret
  obtain ⟨b,hb,eb⟩ := at19a (Compiled.start (back.point.site file))
  obtain ⟨c,hc,ec⟩ := at19d hb
  obtain ⟨w,hw,ew⟩ := at1a0 hc
  obtain ⟨y,hy,ey⟩ := at1a3 hw
  have sp := h.sp.trans point.sp
  have kept : Keep z.state y [7,13,15] := by
    intro r off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [ey,ew,ec,eb]
    simp only [setReg,off.1,off.2.1,off.2.2,↓reduceIte]
  have ySp : stackPtr y = stackPtr z.state := kept 4 (by decide)
  have delta := back.delta
  rw [sp] at delta
  have before : gpr u 15 = word d.length := (point.keep 15 (by decide) (by decide)).trans start.size
  have old : gpr y 15 = gpr u 15 := by
    have small : d.length < 2^32 := by
      have := start.buf.size
      unfold maxRequest at this
      omega
    have saved : gpr b 13 = gpr u 15 := by
      rw [eb]; exact (back.saved 13 (by decide)).trans h.old
    rw [ey,ew,ec,dword,saved,before,shrink32 small,widen32 small]
    rfl
  refine ⟨y,hy,⟨back.point.move hy ySp,ySp.trans (back.sp.trans sp),?_,
    ((point.delta.then (.still h.setup.mem)).then delta).then (.still hy.mem)⟩,?_,?_,?_⟩
  · intro r ok ne
    by_cases reg : r = 15
    · subst r; exact old.trans (point.keep _ ok ne)
    have mem := (show ∀ r ∈ persistent, r ≠ 14 → r ≠ 15 →
        r ∉ ([7,13,15] : List Reg) ∧ r ∈ preserved ∧ r ∉ ([2,6,7,13,15] : List Reg)
        by decide) r ok ne reg
    exact (kept r mem.1).trans ((back.saved r mem.2.1).trans
      ((h.kept r mem.2.2).trans (point.keep r ok ne)))
  · have equal : gpr c 0 = v := by rw [ec,eb]; exact back.result
    rw [ey,ew,dword,equal]; rcases val with rfl|rfl <;> rfl
  · rw [ey,ew,ec,eb]; exact (back.saved 15 (by decide)).trans h.size
  · rw [kept 14 (by decide),back.saved 14 (by decide),h.kept 14 (by decide),items]

end JobChannel.Controller
