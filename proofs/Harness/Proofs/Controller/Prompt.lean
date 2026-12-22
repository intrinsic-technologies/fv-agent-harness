import Harness.Proofs.Controller.Buffer
import Harness.Proofs.Controller.FirstCode
import Harness.Spec.Channel.Harness.Transcript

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
variable {ed : Edition}
variable [DataModel σ] {cfg : Harness.Config}

structure Prompt (s : X86.State σ) (ed : Edition) (cfg : Harness.Config) : Prop where
  first : ByteSource s initialAddr cfg.start
  last : ByteSource s ed.suffix cfg.last
  firstLen : cfg.start.length = ed.length
  lastLen : cfg.last.length = suffixLength

structure Space (s : X86.State σ) : Prop where
  clear : DataWritable s seenAddr 4
  read : DataReadable s usedAddr 4
  write : DataWritable s usedAddr 4
  room : Span s requestAddr maxRequest
  header : Span s headerAddr 5

theorem Space.later (p : Space s) (ch : Binary.Change s t lo hi) : Space t :=
  ⟨ch.write p.clear,ch.read p.read,ch.write p.write,p.room.move ch,p.header.move ch⟩

theorem Prompt.below (p : Prompt s ed cfg) :
    initialAddr.toNat + cfg.start.length ≤ seenAddr.toNat ∧
    ed.suffix.toNat + cfg.last.length ≤ seenAddr.toNat := by
  rw [p.firstLen,p.lastLen]
  cases ed <;> dsimp only [Edition.length, Edition.suffix] <;> decide

theorem Prompt.fits (p : Prompt s ed cfg) : cfg.start.length + cfg.last.length ≤ maxRequest := by
  rw [p.firstLen,p.lastLen]
  exact Controller.fits ed

theorem Prompt.later (p : Prompt s ed cfg) (ch : Binary.Change s t lo hi)
    (ok : seenAddr.toNat ≤ lo) : Prompt t ed cfg := by
  have c := ch.expand ok (Nat.le_refl _)
  exact ⟨p.first.move c p.below.1 (by decide),p.last.move c p.below.2 (by decide),
    p.firstLen,p.lastLen⟩

theorem readyFragment (data : ByteSource s x raw) (ne : x ≠ 0)
    (under : x.toNat + raw.length ≤ seenAddr.toNat)
    (valid : pos ≤ maxRequest) :
    Fragment s x pos raw.length raw := by
  have lower : seenAddr.toNat ≤ (bump requestAddr pos).toNat := by
    rw [requestOffset valid]
    exact Nat.le_trans (by decide : seenAddr.toNat ≤ requestAddr.toNat) (Nat.le_add_right ..)
  exact ⟨by rw [ite_eq_right ne],data,.inr (.inl (Nat.le_trans under lower))⟩

end JobChannel.Controller
