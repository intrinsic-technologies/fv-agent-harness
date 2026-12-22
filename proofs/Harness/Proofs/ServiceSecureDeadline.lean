import Harness.Proofs.ServiceSecureTurnGuard
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable [Separate σ] {x : Word}

theorem storeWord {op : ToolsArgs.Instruction σ} (p : Point s i n vs)
    (next : Nat) (x v : Word) (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dest : (op.effect s).rip = pcAt next)
    (wr : (op.effect s).writes = [⟨.mem x,v⟩]) (w : DataWritable s x 8)
    (lo : Launch.Machine.textEnd ≤ x.toNat) (hi : x.toNat+8 ≤ (stackPtr s).toNat) :
    ∃ t, Point t next n vs ∧ stepTo s t ∧ gpr t = gpr s ∧
      Binary.Change s t x.toNat (x.toNat+8) ∧ memLoad t.external x 64 = v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [wr] at m
  have mem : t.external = memStore s.external x v :=
    m.trans (Binary.storeResult s 0 0 (fun _ => x) (fun _ => v))
  have ch : Binary.Change s t x.toNat (x.toNat+8) := Binary.store mem
    (Nat.le_trans w.low MemoryLayout.limit_le)
  have regs : gpr t = gpr s := by
    exact funext fun j => e.agrees.agree (.reg j) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,wr,f]) rfl
  have sp : stackPtr t = stackPtr s := congrFun regs 4
  exact ⟨t,⟨⟨p.toFrame.next ch lo,p.wide,r,e.rip.trans dest,p.bank.next sp ch hi⟩,
    by rw [sp]; exact p.high,p.acc.next ch⟩,step,regs,ch,by
      rw [mem]; exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.mem w.low⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure
