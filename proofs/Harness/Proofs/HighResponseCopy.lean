import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessTransportCursorMemcpy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open Transport
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable [Separate σ] {n nextSize : Nat} {y : Word}

omit [Separate σ] in
theorem InReply.extend (p : InReply s t i n) (le : n ≤ nextSize) (bound : nextSize ≤ 1048576) :
    InReply s t i nextSize :=
  ⟨p.toInReply.extend le bound,p.safe,p.cert⟩

theorem InReply.memcpy [StackModel σ] (p : InReply s t i n)
    (push : Pushed t u 0x1f (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ)
    (dst : gpr t 7 = x) (src : gpr t 6 = y) (len : gpr t 2 = BitVec.ofNat 64 bs.length)
    (out : (0x1003666b0 ≤ x.toNat ∧ x.toNat + bs.length ≤ 0x1003666b0+n) ∨
      (0x1009e7770 ≤ x.toNat ∧ x.toNat + bs.length ≤ 0x100de7770))
    (input : Resident t.external y bs)
    (area : (0x100fe7db0 ≤ y.toNat ∧ y.toNat + bs.length ≤ 0x1013e7db0) ∨
      (0x1009e7770 ≤ y.toNat ∧ y.toNat + bs.length ≤ 0x100de7770))
    (apart : x.toNat + bs.length ≤ y.toNat)
    (call : CertStep t u) (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v, InReply s v j n ∧ Changed t.external v.external (CopyChanges s x bs.length) ∧
      Resident v.external x bs ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  have := p.args.bottomNat
  have := p.args.depth
  have := p.args.room.2
  have := p.size
  have := congrArg BitVec.toNat p.sp
  have eq : (pushAddr t).toNat = (stackPtr t).toNat - 8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat push.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have last := room.push
  have d : Changed t.external (libSpill u)
      (fun k => (stackPtr s).toNat ≤ k+504 ∧ k+488 < (stackPtr s).toNat) :=
    (init.widen (by unfold SpanAt; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [push.sp,push.slot]
  have dst' := (push.keep 7 (by decide)).trans dst
  have src' := (push.keep 6 (by decide)).trans src
  have dest : Dest u bs.length := by
    refine ⟨?_,?_,.inl ?_⟩ <;> rw [dst']
    · unfold Area; omega
    · omega
    · omega
  have layout := writeLayout room ok (by rw [retaddr]; exact target) Ulib.memcpyFound dest
  have bytes := copyInput room ok dest
    (by rw [src']; exact d.bytes input (by omega) (by intros; omega))
    (by rw [src']; unfold Area; omega) (.inr (by rw [src',dst']; exact apart))
  obtain ⟨v,ret,cert⟩ := certMemcpyRet ⟨push.ready,push.rip,p.wide,ok.code Ulib.memcpyFound⟩
    layout bytes ((push.keep 2 (by decide)).trans len) (by omega) (by rw [retaddr]; exact safe)
  have ch : Changed t.external v.external (CopyChanges s x bs.length) := by
    rw [ret.mem,← dst']
    exact (d.widen (fun _ h => .inl h)).trans
      ((prefixChange dest _ (Nat.le_refl _)).widen (fun _ h => .inr h))
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (push.keep _ (by simpa using ne))
  have route := p.cert.join (.cons call (DecoderScope.ofLow ret.path cert))
  refine ⟨v,⟨⟨ret.ready,ret.rip.trans retaddr,p.wide,
    route.forget,p.args,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_,?_,p.size⟩,p.safe,route⟩,ch,?_,saved⟩
  · unfold ReplyLocal CopyChanges SpanAt; intros; omega
  · rw [ret.sp,push.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  · rw [dword,saved 3 (by decide)]; exact p.len
  · rw [ret.mem,← dst']; exact fullBytes room ok dest

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
