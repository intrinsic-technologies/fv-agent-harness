import Harness.Proofs.ProcessCoreLaunchSequence
import Harness.Proofs.Controller.Prompt
import Harness.Proofs.Controller.MainStores
import Harness.Proofs.Controller.Frame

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
variable [DataModel σ] [Separate σ]

theorem FrameAt.bss {w : Nat} {val : BitVec w} (p : FrameAt img s i n vs)
    (go : Compiled.PutBlock s t j x val) (above : 0x100001000 ≤ x.toNat)
    (low : x.toNat+w/8 ≤ floor) : FrameAt img t j n vs :=
  p.updated go.change above (Nat.le_trans low p.bank.free.low)
    go.ready go.rip (by change gpr t 4 = _; rw [go.regs]; rfl)

theorem clear (p : FrameAt img s 0x31 n vs) (f : prologue.found img) (room : Space s) :
    ∃ t, FrameAt img t 0x45 n vs ∧ Compiled.Sequence s t ∧ gpr t = gpr s ∧
      Binary.Change s t seenAddr.toNat (usedAddr.toNat+4) ∧
      memLoad t.external seenAddr 32 = 0 ∧ Buffer t [] := by
  obtain ⟨a,start⟩ := at31 (p.site f) room.clear
  have pa := p.bss start (by decide) (by decide)
  obtain ⟨t,second⟩ := at3b (pa.site f) (start.change.write room.write)
  have pt := pa.bss second (by decide) (by decide)
  have ch : Binary.Change s t seenAddr.toNat (usedAddr.toNat+4) :=
    (start.change.expand (Nat.le_refl _) (by decide)).then
      (second.change.expand (by decide) (Nat.le_refl _))
  refine ⟨t,pt,.cons start.checked (.cons second.checked (.nil _)),second.regs.trans start.regs,ch,
    ?_,by decide,.nil,?_,ch.read room.read,ch.write room.write,room.room.move ch⟩
  · rw [load32Below second.change (by decide) (by decide),start.mem]
    exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ start.access.mem start.access.low
  · rw [second.mem]
    exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ second.access.mem second.access.low

end JobChannel.Controller
