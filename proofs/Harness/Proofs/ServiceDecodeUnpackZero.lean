import Harness.Proofs.ServiceDecodeUnpackLib
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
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

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable [Separate σ] [StackModel σ]

def zeros : Bytes := List.replicate 80 0

theorem At.memset (p : At s t 0x443a)
    (dest : gpr t 7 = gpr s 6) (zero : gpr t 6 = 0) (sz : gpr t 2 = 80) :
    ∃ v, At s v 0x443f ∧ Resident v.external (gpr s 6) zeros ∧
      Changed t.external v.external (fun j => nested s j ∨ SpanAt (gpr s 6) 80 j) ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨u,w⟩ := x443a p.site p.pushRoom
  obtain ⟨low,high⟩ := p.args.room
  have := p.args.depth
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (nested s) :=
    (init.widen (by unfold SpanAt nested; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt nested; intros; omega))
  have retaddr : stackTop u = pcAt 0x443f := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have dst : gpr u 7 = gpr s 6 := (w.keep 7 (by decide)).trans dest
  have := p.args.above
  have := p.args.top
  have := congrArg BitVec.toNat dst
  have len : zeros.length = 80 := by rw [zeros,List.length_replicate]
  have out : Dest u zeros.length := ⟨.inr (.inl (by omega)),by omega,.inr (by omega)⟩
  have layout := writeLayout room ok
    (by rw [retaddr]; exact Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.memsetFound out
  obtain ⟨v,ret⟩ := Ulib.memset_ret ⟨w.ready,w.rip,p.wide,ok.code Ulib.memsetFound⟩ layout
    (by
      intro b member
      have eqb : b = 0 := (List.mem_replicate.mp member).2
      rw [eqb,octet,w.keep 6 (by decide),zero]; rfl)
    (by rw [w.keep 2 (by decide),sz,len]; rfl) (by omega)
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (fun j => nested s j ∨ SpanAt (gpr s 6) 80 j) := by
    rw [ret.mem]
    refine (d.widen (fun _ h => .inl h)).trans ((prefixChange out _ (Nat.le_refl _)).widen ?_)
    rw [dst,len]
    exact fun _ h => .inr h
  refine ⟨v,⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,
    (p.path.join (walk_one w.step)).join ret.path.path,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_⟩,?_,ch,saved⟩
  · intro j h; exact h.imp_left (by unfold nested scratch; intros; omega)
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  · rw [ret.mem,← dst]; exact fullBytes room ok out

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
