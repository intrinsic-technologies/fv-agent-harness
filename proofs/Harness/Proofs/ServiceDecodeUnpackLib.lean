import Harness.Proofs.ServiceDecodeUnpackFrame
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
variable [Separate σ]

theorem At.strcmp [StackModel σ] (p : At s t i) (w : Pushed t u 0xe0 (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ)
    (left : CText t.external (gpr t 7) xs) (right : CName n ys) (arg : gpr t 6 = pcAt n) :
    ∃ v, At s v j ∧ Changed t.external v.external (nested s) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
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
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have layout := libLayout room ok (by rw [retaddr]; exact target) Ulib.strcmpFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u →
      ToolsArgs.CStringAt t' (gpr u 7) xs ∧ ToolsArgs.CStringAt t' (gpr u 6) ys := by
    intro t' mem
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    have live : Loaded t'.external := mem.symm ▸ d.live p.loaded
    have one {x : Word} {bs : Bytes} (input : CText t.external x bs) : ToolsArgs.CStringAt t' x bs := by
      have := input.lo
      have := input.hi
      exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold nested; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
        (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
    rw [arg]
    have ro : Constants t'.external :=
      mem.symm ▸ p.constants.move d (by unfold nested; intros; omega)
    exact ⟨one left,ro.string right.pin right.clean⟩
  obtain ⟨v,r,ret,result⟩ := Ulib.strcmp_ret ⟨w.ready,w.rip,p.wide,ok.code Ulib.strcmpFound⟩ layout src
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (nested s) := ret.mem.symm ▸ d
  refine ⟨v,⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,
    (p.path.join (walk_one w.step)).join ret.path.path,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_⟩,ch,by rw [dword,ret.value,low32]; exact result,saved⟩
  · intro j h; left; unfold scratch; unfold nested at h; omega
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
