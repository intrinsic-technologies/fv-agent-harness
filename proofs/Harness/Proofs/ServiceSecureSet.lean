import Harness.Proofs.ServiceSecureNetwork
import Harness.Proofs.ServiceSecureName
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

variable {x : Word}

theorem Delta.time (h : Delta s t n) (whereAt : x = deadlineAddr ∨ x = finishByAddr) :
    memLoad t.external x 64 = memLoad s.external x 64 := by
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [h.keep _ (.inr (.inr (.inl ?_)))]
  change i < 8 at lt
  rcases whereAt with rfl|rfl <;>
    rw [BitVec.toNat_add_of_lt] <;>
    simp only [show deadlineAddr.toNat = 0x100060118 by rfl,
      show finishByAddr.toNat = 0x100060120 by rfl,BitVec.toNat_ofNat] <;> omega

theorem Point.reduce (p : Point s i n vs) (le : j ≤ n) : Point s i j vs :=
  ⟨⟨p.mapped,p.wide,p.ready,p.rip,p.bank.free.fewer le,p.bank.used⟩,
    by have := p.high; omega,p.acc⟩

variable [Separate σ]

theorem setOne {op : ToolsArgs.Instruction σ} (p : Point s i n vs) (next : Nat) (x : Word)
    (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dest : (op.effect s).rip = pcAt next)
    (wr : (op.effect s).writes = [⟨.mem x,(1 : BitVec 8)⟩])
    (w : DataWritable s x 1) (flag : Flag x) :
    ∃ t, Point t next n vs ∧ Walk s t ∧ gpr t = gpr s ∧
      Delta s t (stackPtr s).toNat ∧ memLoad t.external x 8 = 1 ∧
      ∀ a, a ≠ x → memLoad t.external a 8 = memLoad s.external a 8 := by
  obtain ⟨t,st,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [wr] at m
  have mem : t.external = memStore s.external x (1#8) :=
    m.trans (Binary.storeResult s 0 0 (fun _ => x) (fun _ => (1#8)))
  have put : PutByte s t next x 1 := by
    refine ⟨st,r,e.rip.trans dest,funext fun j => ?_,mem,w⟩
    exact e.agrees.agree (.reg j) (by
      cases fl : (op.effect s).flags <;> simp [Effect.components,wr,fl]) rfl
  have delta := Delta.flag put.change flag p.top
  refine ⟨t,p.after delta r put.rip (congrFun put.regs 4),walk_one st,put.regs,delta,?_,?_⟩
  · rw [mem]; exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.mem w.low
  · intro a ne
    apply memLoad_congr
    intro i lt
    have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    rw [z,BitVec.add_zero,memByte,memByte,put.change.other]
    have diff : a.toNat ≠ x.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    omega

namespace Setup

theorem approve [StackModel σ] (p : State s 0x15f4) :
    ∃ t, Point t 0x1604 8 [] ∧ Walk s t ∧ stackPtr t = stackPtr s ∧
      Delta s t ((stackPtr s).toNat+24) ∧ gpr t 3 = 1 ∧ memLoad t.external verifiedAddr 8 = 1 ∧
      memLoad t.external connectedAddr 8 = memLoad s.external connectedAddr 8 ∧
      memLoad t.external startedAddr 8 = memLoad s.external startedAddr 8 := by
  obtain ⟨a,pa,wa,ga,d,yes,other⟩ := setOne (op := op15f4 p.wide) p.toPoint 0x15fb
    verifiedAddr (pinned15f4 p.wide) ⟨p.rip,p.acc.writeVerified⟩ rfl rfl p.acc.writeVerified (.inl rfl)
  obtain ⟨b,pb,gb⟩ := pa.here.start.edit (op := op15fb p.wide) 0x1600 3 1
    (pinned15fb p.wide) pa.rip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pb.plain (op := op1600 p.wide) 0x1604
    (pinned1600 p.wide) pb.ip rfl rfl
  have sp : stackPtr t = stackPtr a := by change gpr t 4 = _; rw [gt,gb]; rfl
  exact ⟨t,pa.after (.same pt.mem) pt.ready pt.ip sp,wa.join pt.walk,sp.trans (congrFun ga 4),
    (d.join (.same pt.mem)).widen (by omega),by rw [gt,gb]; rfl,by rw [pt.mem,yes],
    by rw [pt.mem,other _ (by decide)],by rw [pt.mem,other _ (by decide)]⟩

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
