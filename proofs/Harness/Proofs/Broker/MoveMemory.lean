import Harness.Proofs.Broker.MoveAsk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary.Mover

open _root_.JobChannel.Harness
variable [DataModel σ] {origin a b : X86.State σ} {i j k n : Nat} {x v : Word}
  {img : ByteArray} {vs : List Word} {d left raw : Bytes} {signals : List Signal}
variable {q : Args} {xs : List Attempt} {z : End σ} {fd : Word32}
variable {lo hi : Nat}

theorem offset_address (e : Input img q origin) (available : Supply origin s q d left) (live : left ≠ []) :
    (q.off d.length).toNat = q.ptr.toNat + d.length := by
  have small := e.fit
  have pos := List.length_pos_iff.mpr live
  rw [available.partition,List.length_append] at small
  rw [Args.off,bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem keptAbove (ch : Change s t lo hi) (r : Resident s.external x raw)
    (top : x.toNat + raw.length ≤ 2^64) (away : x.toNat + raw.length ≤ lo ∨ hi ≤ lo) :
    Resident t.external x raw := by
  apply r.kept (Nat.le_refl _)
  intro i bound
  apply ch.other
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem upperBelow (ch : Change s t lo hi) (used : Upper s x vs)
    (cut : x.toNat + 8*vs.length ≤ lo) : Upper t x vs := by
  induction vs generalizing x with
  | nil => trivial
  | cons w vs ih =>
    rw [List.length_cons,Nat.mul_succ] at cut
    have room := used.1.low
    have big : memoryLimit σ + 2^32 ≤ 2^64 := MemoryLayout.limit_room
    refine ⟨ch.read used.1,?_,ih used.2.2 ?_⟩
    · refine Eq.trans ?_ used.2.1
      apply memLoad_congr
      intro i lt
      have small : i < 8 := lt
      rw [memByte,memByte,ch.other]
      left
      rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    · rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega

theorem Saved.next [Separate σ] (h : Saved img origin s i) (act : KernelReply s t v left)
    (ch : Change s t lo hi) (cut : endText ≤ lo)
    (off : hi ≤ floor ∨ (stackPtr origin).toNat+8 ≤ lo) (ip : t.RIP = pcAt j) :
    Saved img origin t j := by
  have sp : stackPtr t = stackPtr s := act.saved 4 (by decide)
  have low := h.pos.bank.free.low
  have kept : Upper t (stackPtr s) (slots origin) := by
    rcases off with under | above
    · exact h.pos.bank.used.move ch (by omega)
    have n := h.distance
    exact upperBelow ch h.pos.bank.used (by change (stackPtr s).toNat+8*4 ≤ lo; omega)
  have live : Bank t 0 (slots origin) :=
    ⟨by rw [sp]; exact h.pos.bank.free.move ch,by rw [sp]; exact kept⟩
  have reg : Edits s t [0,1,11] := act.saved
  have unchanged := reg.grow (show ([0,1,11] : List Reg) ⊆ [0,1,2,3,4,5,6,7,8,9,10,11,14] by decide)
  exact ⟨⟨h.pos.file,h.pos.file.next h.pos.mapped ch cut,h.pos.wide,act.ready,ip,live⟩,
    by rw [sp,h.stack],by rw [sp,h.distance],
    fun r ok => (unchanged r ok).trans (h.rest r ok)⟩

end Binary.Mover

end JobChannel.Broker.Linked
