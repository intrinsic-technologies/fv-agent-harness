import Harness.Proofs.Controller.ParseSpill
import Harness.Proofs.Controller.ParseTextCall
import Harness.Proofs.Controller.UtfValid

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem inputBound (r : Suffix s pos size (body ++ rest)) :
    (bump replyAddr pos).toNat + body.length ≤ scratch.toNat := by
  have fit := r.fit
  rw [List.length_append] at fit
  have high : replyAddr.toNat + replyMax ≤ scratch.toNat := by decide
  rw [r.addr]; omega

theorem Saved.after (w : Saved s size cnt idx pos calls seen n)
    (m : Binary.Change s t scratch.toNat frameSP.toNat)
    (keep : ∀ r ∈ preserved, gpr t r = gpr s r) :
    Saved t size cnt idx pos calls seen n :=
  ⟨(readAbove m (by decide) (by decide)).trans w.total,
   (readAbove m (by decide) (by decide)).trans w.tally,
   (readAbove m (by decide) (by decide)).trans w.used,
   (keep 14 (by decide)).trans w.index,(keep 3 (by decide)).trans w.offset,
   (keep 12 (by decide)).trans w.count,(keep 13 (by decide)).trans w.length,
   fun more => by rw [keep 15 (by decide)]; exact w.pending more⟩

variable [StackModel σ] [Separate σ]

theorem invokeVerdict (p : Active img s 0x5cb) (f : parseCode.found img)
    (text : utfCode.found img) (save : Saved s size cnt idx pos calls seen body.length)
    (ptr : gpr s 7 = bump replyAddr pos) (len : dword s 6 = word32 body.length)
    (src : Suffix s pos size (body ++ rest)) :
    ∃ t, Flow img s t 0x5d0 locals ∧ Saved t size cnt idx pos calls seen body.length ∧
      gpr t 0 = (if Harness.text body then 1 else 0) := by
  have sp : stackPtr s = frameSP := p.sp
  have entry : FrameAt img s 0x5cb 2 [] :=
    ⟨p.atPc,⟨by rw [sp]; exact p.space.stack.lower _ _,trivial⟩⟩
  obtain ⟨a,pa,push⟩ := invoke5cb (n := 1) f entry
  obtain ⟨_,ch⟩ := down entry push
  have spa : stackPtr a = textSP := by rw [push.sp,pushAddr,sp]; rfl
  have slot : pushAddr a = scratch := by rw [pushAddr,spa]; rfl
  rw [sp,spa] at ch
  have ax := (push.keep 7 (by decide)).trans ptr
  have small := sizeLimit src.bound
  have e := src.endAt
  rw [List.length_append] at e
  have before := inputBound src
  have bytes : ByteSource a (gpr a 7) body := by
    rw [ax]
    exact (src.prefix p.space).move ch
      (Nat.le_trans before (by decide)) (by decide)
  have wide : (pcAt 0x5d0).toNat < memoryLimit σ :=
    Nat.lt_of_lt_of_le (by decide : (pcAt 0x5d0).toNat < 0x100100000) p.atPc.wide
  obtain ⟨t,h⟩ := UTF8.validate text pa wide bytes (by rw [ax,slot]; exact before)
    ((push.keep.dword 6 (by decide)).trans len) (by omega)
  have delta := h.delta
  rw [spa,slot] at delta
  have m : Binary.Change s t scratch.toNat frameSP.toNat :=
    (ch.expand (by decide) (Nat.le_refl _)).then (delta.expand (Nat.le_refl _) (by decide))
  have keep : ∀ r ∈ preserved, gpr t r = gpr s r := by
    intro r mem
    have skip : r ∉ ([4] : List Reg) := by
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (h.saved r mem).trans (push.keep r skip)
  have route := (CheckedRun.single entry.rip push.checked).join
    (CheckedRun.text (h.checked (by rw [h.rip,pa.bank.top]; kernel_rfl)))
  have same : gpr t 4 = gpr s 4 := by
    change stackPtr t = stackPtr s
    rw [h.sp,spa,sp]; rfl
  exact ⟨t,p.changed (Patch.local m (Nat.le_refl _) (by decide)) route h.ready
    (h.rip.trans pa.bank.top) same (keep 5 (by decide)),save.after m keep,h.value⟩

theorem invokeText (p : Active img s 0x5cb) (f : parseCode.found img)
    (text : utfCode.found img) (save : Saved s size cnt idx pos calls seen body.length)
    (ptr : gpr s 7 = bump replyAddr pos) (len : dword s 6 = word32 body.length)
    (src : Suffix s pos size (body ++ rest)) (ok : Harness.text body = true) :
    ∃ t, Flow img s t 0x5d0 locals ∧ Saved t size cnt idx pos calls seen body.length ∧
      gpr t 0 = 1 := by
  obtain ⟨t,path,state,answer⟩ := invokeVerdict p f text save ptr len src
  rw [ok] at answer
  exact ⟨t,path,state,answer⟩

end Parsing

end JobChannel.Controller
