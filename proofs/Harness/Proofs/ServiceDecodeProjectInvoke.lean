import Harness.Proofs.ServiceDecodeProjectCut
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

variable {items : List Item} {item : Item} {num : Nat}

theorem InReply.spNat (p : InReply s t pc n) :
    (stackPtr t).toNat = (stackPtr s).toNat - 488 := by rw [p.sp,p.args.bottomNat]

theorem InReply.invoke [Separate σ] (p : InReply s t pc 0) (ro : Constants s.external)
    (w : Pushed t u i (pcAt j)) (ret : (pcAt j).toNat < memoryLimit σ) :
    Invoke t u i j := by
  have := p.args.depth
  have := p.args.room.2
  have := p.spNat
  exact Invoke.init w p.loaded (p.constants ro) p.wide ret (by omega) (by omega)

theorem InReply.after (p : InReply s t pc 0) (r : After t u j x)
    (ch : Changed t.external u.external P) (off : ∀ l, P l → ReplyLocal s 0 l) :
    InReply s u j 0 :=
  ⟨r.ready,r.rip,p.wide,p.path.join r.path,p.args,p.delta.trans (ch.widen off),
    (r.saved 5 (by decide)).trans p.bp,r.sp.trans p.sp,
    by rw [dword,r.saved 3 (by decide)]; exact p.len,p.size⟩

theorem InReply.afterSpills (p : InReply s t pc 0) (r : After t u j x)
    (ch : Changed t.external u.external (Spills t k)) (le : k ≤ 34) : InReply s u j 0 := by
  have := p.spNat
  have := p.args.depth
  exact p.after r ch (by unfold Spills ReplyLocal; intros; omega)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
