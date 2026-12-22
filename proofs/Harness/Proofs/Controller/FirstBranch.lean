import Harness.Proofs.Controller.Initial
import Harness.Proofs.Controller.PrefixSites
import Harness.Proofs.Controller.MainStores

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
variable [DataModel σ] [StackModel σ] [Separate σ]

theorem firstBranch (f : prefixCode.found img) (p : FrameAt img s 0x56 2 [])
    (value : gpr s 0 = 1) (bp : gpr s 5 + (-64#64) = stackPtr s)
    (slot : DataWritable s (stackPtr s) 8) :
    ∃ t, FrameAt img t 0x88 2 [] ∧ Compiled.Sequence s t ∧ stackPtr t = stackPtr s ∧
      Binary.Change s t (stackPtr s).toNat ((stackPtr s).toNat+8) ∧
      gpr t 3 = word (Harness.requestAllowance - 5) ∧ gpr t 5 = gpr s 5 ∧ memLoad t.external (stackPtr s) 64 = 1 := by
  obtain ⟨a,pa,ea,zero⟩ := at56 (Compiled.start (p.site f))
  obtain ⟨b,pb,eb⟩ := at58 pa
  rw [zero,dword,value,ite_eq_right (by decide)] at pb
  obtain ⟨c,pc,ec⟩ := at5e pb
  have addr : gpr c 5 + (-64#64) = stackPtr s := by rw [ec,eb,ea]; exact bp
  have same := Binary.Change.still (lo := 0) (hi := 0) pc.mem
  obtain ⟨d,w⟩ := at63 pc.toSite (by rw [addr]; exact same.write slot)
  rw [addr,show gpr c 0 = 1 by rw [ec,eb,ea]; exact value] at w
  have low := p.bank.free.low
  have ch := (Binary.Change.still pc.mem).then w.change
  have pd := p.toPlaced.modified ch (Nat.le_trans (by decide : 0x100001000 ≤ floor) low)
    w.ready w.rip
  obtain ⟨t,pt,et⟩ := at67 (Compiled.start (pd.site f))
  have sp : stackPtr t = stackPtr s := by
    change gpr t 4 = gpr s 4
    rw [et,w.regs,ec,eb,ea]; rfl
  have delta := ch.then (Binary.Change.still pt.mem)
  refine ⟨t,⟨pd.advance pt,⟨by rw [sp]; exact p.bank.free.move delta,trivial⟩⟩,
    pc.sequence.join (.cons w.checked pt.sequence),sp,delta,
    by rw [et,w.regs,ec]; rfl,by rw [et,w.regs,ec,eb,ea]; rfl,?_⟩
  rw [pt.mem,w.mem]
  exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.access.mem w.access.low

end JobChannel.Controller
