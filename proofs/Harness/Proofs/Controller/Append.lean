import Harness.Proofs.Controller.AppendExit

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
variable [DataModel σ] [Separate σ] [StackModel σ]

def Available (s : X86.State σ) (x : Word) (pos n : Nat) (raw : Bytes) :=
  pos+n ≤ maxRequest → Fragment s x pos n raw ∧
    (x.toNat + raw.length ≤ (pushAddr s).toNat ∨
      (stackPtr s).toNat ≤ x.toNat ∧ x.toNat+raw.length ≤ 2^64)

theorem append (file : appendCode.found img) (p : FrameAt img s 0x460 1 (v::vs))
    (low : v.toNat < memoryLimit σ)
    (input : Buffer s d) (src : gpr s 7 = x)
    (len : dword s 6 = word32 n) (small : n < 2^32)
    (data : Available s x d.length n raw) :
    ∃ t, Appended s t d raw n := by
  obtain ⟨a,pa,push⟩ := save460 file p
  obtain ⟨_,delta⟩ := down p push
  have bound := Nat.le_of_lt (stackPtr a).isLt
  have here := input.later delta (Nat.le_trans (by decide : bufferEnd ≤ floor) pa.bank.free.low) bound
  have args : Arguments a x d.length n :=
    here.arguments ((push.keep 7 (by decide)).trans src)
      ((push.keep.dword 6 (by decide)).trans len) small
  have moved : d.length+n ≤ maxRequest → Fragment a x d.length n raw := by
    intro fit
    obtain ⟨frag,safe⟩ := data fit
    rw [← push.sp] at safe
    exact frag.later delta safe bound
  obtain ⟨b,pb,path,keep,modif,assembled⟩ :=
    appendBody file pa.toPlaced args moved here.bytes here.write here.room
  exact epilogue file p low pa push pb path keep modif assembled delta

end JobChannel.Controller
