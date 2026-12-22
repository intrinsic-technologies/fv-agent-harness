import Harness.Proofs.ServiceDestinationWords
import Harness.Proofs.ServiceSecureCopy
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

noncomputable section

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open _root_.Harness.Spec.Deployment (firstWord middleWord lastWord routerPrefix)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

namespace Setup
variable [Separate σ] {x : Word}

structure Fields (s : X86.State σ) (x : Word) : Prop where
  first : memLoad s.external (x+6) 16 = routerPrefix
  second : memLoad s.external (x+8) 64 = middleWord
  last : memLoad s.external (x+16) 64 = lastWord

omit [Separate σ] in
theorem Fields.move (f : Fields s x) (ch : Binary.Change s t i j)
    (lo : j ≤ x.toNat+6) (fit : x.toNat+24 < 2^64) : Fields t x := by
  refine ⟨(loadAbove ch ?_ ?_).trans f.first,(loadAbove ch ?_ ?_).trans f.second,
    (loadAbove ch ?_ ?_).trans f.last⟩
  all_goals
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (6 : Word).toNat = 6 by rfl,
      show (8 : Word).toNat = 8 by rfl,show (16 : Word).toNat = 16 by rfl] <;> omega

theorem slot {op : ToolsArgs.Instruction σ} (p : State s i) (next : Nat) (x v : Word)
    (pin : Slice ServiceElf.image op.off op.raw)
    (pre : op.pre s) (dest : (op.effect s).rip = pcAt next)
    (wr : (op.effect s).writes = [⟨.mem x,v⟩]) (w : DataWritable s x 8)
    (lo : (stackPtr s).toNat ≤ x.toNat) (hi : x.toNat+8 ≤ (stackPtr s).toNat+24) :
    ∃ t, State t next ∧ stepTo s t ∧ gpr t = gpr s ∧ Saved s t ∧
      Binary.Change s t x.toNat (x.toNat+8) ∧ memLoad t.external x 64 = v ∧
      t.external = memStore s.external x v := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin p.mapped p.ready pre
  rw [wr] at m
  have mem : t.external = memStore s.external x v :=
    m.trans (Binary.storeResult s 0 0 (fun _ => x) (fun _ => v))
  have ch : Binary.Change s t x.toNat (x.toNat+8) := Binary.store mem
    (Nat.le_trans w.low MemoryLayout.limit_le)
  have regs : gpr t = gpr s := by
    exact funext fun j => e.agrees.agree (.reg j) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,wr,f]) rfl
  have away := Nat.le_trans p.top lo
  have d : Saved s t := ⟨.stack ch away hi,congrFun regs 4,flags_stack ch away⟩
  exact ⟨t,p.carry d r (e.rip.trans dest) ((congrFun regs 3).trans p.bx)
    (congrFun regs 14) (congrFun regs 5),step,regs,d,ch,by rw [mem]; exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.mem w.low,mem⟩

omit [Separate σ] in
theorem field16 (w : DataWritable s x 8)
    (mem : t.external = memStore s.external x firstWord) :
    memLoad t.external (x+6) 16 = routerPrefix := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have eq : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
  rw [mem,BitVec.add_assoc,memByte]
  rcases eq with rfl|rfl
  · rw [show (6 : Word) + BitVec.ofNat 64 0 = BitVec.ofNat 64 6 by decide,
      memStore_read_self _ _ _ (by decide) w.mem w.low 6 (by decide)]
    exact _root_.Harness.Proofs.DeploymentBytes.upperRouter 0
  · rw [show (6 : Word) + BitVec.ofNat 64 1 = BitVec.ofNat 64 7 by decide,
      memStore_read_self _ _ _ (by decide) w.mem w.low 7 (by decide)]
    exact _root_.Harness.Proofs.DeploymentBytes.upperRouter 1

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
