import Harness.Proofs.Guarantees.WorkListSteps
import Harness.Proofs.ProcessResultsSlots

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness
open Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace.WorkList (flag)

variable {root s t : CPU} {a : Tools.Action} {xs : Bytes} {P : Nat → Prop}
  {n k off : Nat} {r : KernelRun} {e : ResultIO.Event}

theorem Caller.room (h : Caller root s a) : ToolsShared.Room s := by
  have := h.space.2
  have := h.low
  unfold ToolsShared.Room
  omega

theorem Caller.location (h : Caller root s a) : (flag s).toNat = (stackPtr s).toNat + 136 := by
  have high := h.space.2
  have n : (0x88 : Word).toNat = 136 := rfl
  rw [flag,h.bp,BitVec.add_assoc,show (0xc0 : Word) + 0xffffffffffffffc8 = 0x88 from rfl,
    BitVec.toNat_add_of_lt] <;> omega

theorem Caller.area (h : Caller root s a) : Area (flag s) 8 := by
  have := h.low
  have high := h.space.2
  right
  rw [h.location]
  omega

theorem Caller.string (h : Caller root s a) : ToolsArgs.CStringAt s 0x10002c0d0 a.first.bytes := by
  refine ⟨h.image.bytes h.path ?_,h.clean⟩
  have := h.len
  left
  rw [List.length_append]
  change 0x100003000 ≤ 0x10002c0d0 ∧ 0x10002c0d0 + (a.first.bytes.length + 1) ≤ 0x100047000
  omega

theorem Caller.same (h : Caller root s a) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) : Caller root t a :=
  ⟨h.saved.trans (.same sp mem),by rw [sp]; exact h.low,by rw [StackRoom,sp]; exact h.space,
    by rw [sp,bp]; exact h.bp,by rw [mem]; exact h.image,by rw [mem]; exact h.path,h.len,h.clean⟩

def Writable (s : CPU) (j : Nat) : Prop :=
  j < 0x10000c020 ∨ (0x10002c200 ≤ j ∧ j < (stackPtr s).toNat + 0x90)

theorem Caller.changed (h : Caller root s a) (delta : Changed s.external t.external P)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5)
    (writes : ∀ j, P j → Writable s j) : Caller root t a := by
  have low := h.low
  have short := h.len
  have ptr : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have len : (a.first.bytes ++ [0]).length ≤ 256 := by simp; omega
  unfold Writable at writes
  have saved := SavedSlots.ofChange h.space sp delta (by
    intro j
    intros
    intro hit
    have := writes j hit
    omega)
  exact ⟨h.saved.trans saved,by rw [sp]; exact low,saved.room h.space,
    by rw [sp,bp]; exact h.bp,delta.live h.image,delta.bytes h.path (by omega)
    (by intro j _ _ hit; have := writes j hit; omega),short,h.clean⟩

def BelowFlag (s : CPU) (j : Nat) : Prop :=
  (j < 0x10000c020 ∨ 0x10002c200 ≤ j) ∧ j < (stackPtr s).toNat

theorem Caller.below (h : Caller root s a) (delta : Changed s.external t.external P)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5)
    (writes : ∀ j, P j → BelowFlag s j) :
    Caller root t a ∧ memLoad t.external (flag t) 64 = memLoad s.external (flag s) 64 := by
  unfold BelowFlag at writes
  have loc := h.location
  have high := h.space.2
  refine ⟨h.changed delta sp bp ?_,?_⟩
  · intro j hit
    have := writes j hit
    unfold Writable
    omega
  · rw [show flag t = flag s by rw [flag,bp]; rfl]
    exact delta.load _ _ (by omega) (by intro j _ _ hit; have := writes j hit; omega)

theorem Caller.library (h : Caller root s a)
    (delta : Changed s.external t.external (libraryWrites s))
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    Caller root t a ∧ memLoad t.external (flag t) 64 = memLoad s.external (flag s) 64 := by
  apply h.below delta sp bp
  have low := h.low
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold libraryWrites Spills SpanAt BelowFlag
  intros
  omega

theorem Caller.error (h : Caller root s a)
    (ret : ErrorReturn s t off xs) : Caller root t a := by
  apply h.changed ret.frame (ret.keep 4 (by decide)) (ret.keep 5 (by decide))
  have low := h.low
  have base : replyBufferAddr.toNat = 0x10002c200 := rfl
  have count : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
  have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  unfold errorFootprint resetFields Spills SpanAt Writable
  intros
  omega

theorem Caller.save {v : Word} (h : Caller root s a)
    (put : ToolsTrace.PutBlock s t off (flag s) v) :
    Caller root t a ∧ memLoad t.external (flag t) 64 = v ∧
    Changed s.external t.external (SpanAt (flag s) 8) := by
  have low := h.low
  have high := h.space.2
  have loc := h.location
  have delta : Changed s.external t.external (SpanAt (flag s) 8) := by
    rw [put.mem]
    exact change _ _ _ (by omega)
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [put.regs]; rfl
  refine ⟨h.changed delta sp (by rw [put.regs]) ?_,?_,delta⟩
  · unfold SpanAt Writable; intros; omega
  · rw [show flag t = flag s by rw [flag,put.regs]; rfl,put.mem]
    exact h.image.self _ _ h.area (by decide) (by decide)

theorem accum_move (h : Accum s xs) (delta : Changed s.external t.external P)
    (lo : ∀ j, P j → 0x100030200 ≤ j) : Accum t xs := by
  cases h with
  | fit buf => exact .fit (buf.move delta lo)
  | full desc len bad large =>
    have sz : (0x10000c008 : Word).toNat = 0x10000c008 := rfl
    have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    refine .full (desc.move delta (fun j h => Nat.le_trans (by decide) (lo j h))) ?_ ?_ large
    · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega),len]
    · rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega)]
      exact bad

theorem assembled_move (h : Assembled s xs) (delta : Changed s.external t.external P)
    (lo : ∀ j, P j → 0x100030200 ≤ j) : Assembled t xs := by
  cases h with
  | fit buf pos => exact .fit (buf.move delta lo) pos
  | overflow desc bad large =>
    have err : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
    refine .overflow (desc.move delta (fun j h => Nat.le_trans (by decide) (lo j h))) ?_ large
    rw [delta.load _ _ (by decide) (by intro j _ _ hit; have := lo j hit; omega)]
    exact bad

theorem Caller.resume (h : Caller root s a) (res : Resume r k n e s t off)
    (dest : ∀ j, destinations s j → 0x100030200 ≤ j ∧ j < 0x100047000) :
    Caller root t a ∧ memLoad t.external (flag t) 64 = memLoad s.external (flag s) 64 := by
  have low := h.low
  apply h.below res.frame (res.kept 4 (by decide) (by decide) (by decide) (by decide))
    (res.kept 5 (by decide) (by decide) (by decide) (by decide))
  intro j hit
  have := dest j hit
  unfold BelowFlag
  omega

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
