import Harness.Proofs.ServiceDecodePartsMask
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

variable [Separate σ] [StackModel σ]

theorem Invoke.strcmp (w : Invoke t u 0xe0 j) (left : CText t.external (gpr t 7) xs)
    (right : Fields.CName n ys) (arg : gpr t 6 = pcAt n) :
    ∃ v x, After t v j x ∧ Changed t.external v.external (Spills t 2) ∧
      (dword v 0 = 0 ↔ xs = ys) := by
  have := w.depth
  have := w.spNat
  have := w.args.room.2
  have room : Room u := by unfold Room; omega
  have := room.push
  have d : Changed t.external (libSpill u) (Spills t 2) :=
    (w.diff.widen (by unfold Spills; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Spills; intros; omega))
  have layout := libLayout room w.args.loaded w.args.target Ulib.strcmpFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u →
      ToolsArgs.CStringAt t' (gpr u 7) xs ∧ ToolsArgs.CStringAt t' (gpr u 6) ys := by
    intro t' mem
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    have live : Loaded t'.external := mem.symm ▸ (spill room).live w.args.loaded
    have one {x : Word} {bs : Bytes} (input : CText t.external x bs) : ToolsArgs.CStringAt t' x bs := by
      have := input.lo
      have := input.hi
      exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold Spills; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
        (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
    rw [arg]
    have ro : Constants t'.external :=
      mem.symm ▸ w.constants.move (spill room) (by unfold SpanAt; intros; omega)
    exact ⟨one left,ro.string right.pin right.clean⟩
  obtain ⟨v,r,ret,result⟩ := Ulib.strcmp_ret (w.site Ulib.strcmpFound) layout src
  have done : Back u v v.external (gpr v 0) :=
    ⟨ret.path.path,ret.rip,ret.ready,ret.sp,rfl,ret.saved,rfl⟩
  exact ⟨v,_,w.back done,ret.mem.symm ▸ d,by rw [dword,ret.value,low32]; exact result⟩

theorem Invoke.label (w : Invoke t u 0x46de j) (arg : dword t 7 = BitVec.ofNat 32 i)
    (small : i ≤ 65536) (h : MaybeString t.external i opt) :
    ∃ v, After t v j (labelValue opt (dword t 6).toNat (dword t 2)) ∧
      Changed t.external v.external (Spills t 6) := by
  have := w.depth
  have := w.spNat
  obtain ⟨v,r⟩ := label_run (w.site labelFound) w.args (by
    rw [dword,w.keep 7 (by decide)]; exact arg) small
    (h.move small w.diff (by unfold TableAway Spills; intros; omega))
  have back := w.back r.result
  rw [dword,dword,w.keep 6 (by decide),w.keep 2 (by decide)] at back
  exact ⟨v,back,(w.diff.widen (by unfold Spills; intros; omega)).trans
    (r.delta.widen (by unfold Spills; intros; omega))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode
