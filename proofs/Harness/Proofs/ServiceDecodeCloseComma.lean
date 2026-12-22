import Harness.Proofs.ServiceDecodeCloseDelimiter
import Harness.Proofs.ServiceDecodeCloseRestart

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP)
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a n d pc next kind : Nat} {x : Word}
  {xs ys : Bytes} {b : UInt8} {P Q : Nat → Prop} {c : Region}

variable [Separate σ] [StackModel σ]

theorem comma (p : Parent s t 0x3749 n i j d (b::xs)) :
    if i < 65536 then
      ∃ u, Begin s u n (i+1) (j+1) (d+1) xs ∧
        Changed t.external u.external (fun k => Restart s k ∨ Moved s k)
    else ∃ u, ReplyDone s u [] := by
  obtain ⟨c,hc,gc⟩ := x3749 (p.site reduceFound).start
  have pc := p.toInReply.later hc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨e,we⟩ := x374c (pc.site reduceFound)
    (wrSlot pc (k := 88) (by rw [pc.bp]; rfl) (by decide) (by decide))
  obtain ⟨pe,scan,same⟩ := consume p.toInReply p.cursor hc (by rw [gc]; rfl)
    (fun r ne => by rw [gc,setReg,ite_eq_right ne]) we
  have flags : Flags e n := p.regs.move (by
    rintro _ (rfl|rfl|rfl|rfl|rfl) <;> exact same _ (by decide))
  have core : Core s e 0x3750 n (j+1) xs := ⟨pe.toInReply,flags,scan,by
    have := p.lenRaw; rw [List.length_cons] at this; omega⟩
  obtain ⟨f,hf,gf⟩ := x3750 (pe.site reduceFound).start
  obtain ⟨g,hg,gg⟩ := x3753 hf
  have pg := core.later hg (by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rw [gg,gf] <;> rfl)
  have ctr : Counters s g.external n i := by
    rw [hg.mem]; exact p.ctr.move p.args pe.diff (movedRange s)
  have step := restart pg ctr (d := d+1)
    (by rw [gg,gf,setReg,ite_eq_left rfl,same 15 (by decide),p.depth]) (Nat.le_of_lt p.more)
  unfold Resumed at step
  split
  · rename_i room
    rw [ite_eq_left ⟨p.more,room⟩] at step
    obtain ⟨u,start,delta⟩ := step
    rw [hg.mem] at delta
    exact ⟨u,start,(pe.diff.widen (fun _ h => .inr h)).trans (delta.widen (fun _ h => .inl h))⟩
  · rename_i full
    rw [ite_eq_right (fun h => full h.2)] at step
    exact step

omit [Bindings] [Separate σ] [StackModel σ] in
theorem byteComma (b : UInt8) : (byteWord b == (0x2c : BitVec 32)) = decide (b = 44) := by
  revert b
  decide

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Close
