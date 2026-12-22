import Harness.Proofs.ProcessTransportPollEntry
import Harness.Proofs.ProcessTransportPollBranch
import Harness.Proofs.ProcessTransportCertStore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {i j n : Nat} {vs : List Word}

theorem Here.scratch (h : Here root s i n vs) :
    gpr s 5 + 0xffffffffffffffc8 = stackPtr s + 8 ∧
    gpr s 5 + 0xffffffffffffffd0 = stackPtr s + 8 + 8 ∧
    gpr s 5 + 0xffffffffffffffd4 = stackPtr s + 8 + 8 + 4 := by
  have base : stackPtr root = stackPtr s + 72 := by
    have depth := h.depth
    rw [← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact depth.symm
    · change (stackPtr s).toNat + 72 < 2^64
      rw [depth]
      exact (stackPtr root).isLt
  rw [h.bp,base,BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc]
  exact ⟨rfl,rfl,rfl⟩

theorem Here.refresh (h : Here root s i n vs) (p : At t j) (regs : gpr t = gpr s)
    (ch : Binary.Change s t ((stackPtr s).toNat+8) ((stackPtr s).toNat+24)) :
    Here root t j n vs := by
  obtain ⟨a,b,c,f⟩ := h.frame
  have sp : stackPtr t = stackPtr s := congrFun regs 4
  have far : (stackPtr s).toNat+24 ≤ (stackPtr s + 8 + 8 + 8).toNat := by
    have bound := (stackPtr root).isLt
    have depth := h.depth
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.toNat_add_of_lt] <;>
      simp only [show ((8 : Word) + (8 + 8)).toNat = 24 by rfl] <;> omega
  refine ⟨⟨memLoad t.external (stackPtr s) 64,memLoad t.external (stackPtr s+8) 64,
    memLoad t.external (stackPtr s+8+8) 64,p.mapped,p.wide,p.ready,p.ip,?_⟩,
    by rw [sp]; exact h.depth,(congrFun regs 5).trans h.bp,
    by rw [sp]; exact ch.write h.wideSlot,by rw [sp]; exact ch.write h.pairSlot⟩
  constructor
  · rw [sp]; exact f.bank.free.move ch
  · rw [sp]
    exact ⟨ch.read f.bank.used.1,rfl,ch.read f.bank.used.2.2.1,rfl,
      ch.read f.bank.used.2.2.2.2.1,rfl,f.bank.used.2.2.2.2.2.2.move ch far⟩

theorem Here.spill [Separate σ] (h : Here root s 0x9d9 n vs) (access : GlobalAccess s) :
    ∃ t, Here root t 0x9e4 n vs ∧ CertWalk s t ∧ gpr t = gpr s ∧
      Binary.Change s t ((stackPtr s).toNat+8) ((stackPtr s).toNat+24) ∧
      memLoad t.external (stackPtr t + 8) 64 = gpr s 6 := by
  obtain ⟨x,y,z,f⟩ := h.frame
  have p : At s 0x9d9 := ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have low := f.bank.free.low
  have depth := h.depth
  have max := (stackPtr root).isLt
  have text : Launch.Machine.textEnd ≤ (stackPtr s).toNat :=
    Nat.le_trans (by decide) low
  obtain ⟨sv,sq,sf⟩ := h.scratch
  have w : DataWritable s (gpr s 5 + 0xffffffffffffffc8) 8 := by rw [sv]; exact h.wideSlot
  have addr : (gpr s 5 + 0xffffffffffffffc8).toNat = (stackPtr s).toNat+8 := by
    rw [sv,BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  obtain ⟨a,pa,wa⟩ := packetStore (op := op9d9 p.wide) p 0x9dd _ (gpr s 6) w
    (by omega) (pinned9d9 p.wide) ⟨p.ip,w⟩ rfl rfl
  have seq : DataWritable a (gpr a 5 + 0xffffffffffffffd0) 4 := by
    rw [wa.regs,sq]
    have wr := (access.part (i := 0) (k := 4) h.pairSlot (by decide)).2
    rw [show bump (stackPtr s+8+8) 0 = stackPtr s+8+8 from BitVec.add_zero _] at wr
    exact wa.change.write wr
  have addrSeq : (gpr a 5 + 0xffffffffffffffd0).toNat = (stackPtr s).toNat+16 := by
    rw [wa.regs,sq,BitVec.add_assoc,BitVec.toNat_add_of_lt] <;>
      simp only [show ((8 : Word) + 8).toNat = 16 by rfl] <;> omega
  obtain ⟨b,pb,wb⟩ := packetStore (op := op9dd p.wide) pa 0x9e1 _ (dword a 8) seq
    (by omega) (pinned9dd p.wide) ⟨pa.ip,seq⟩ rfl rfl
  have flags : DataWritable b (gpr b 5 + 0xffffffffffffffd4) 4 := by
    rw [wb.regs,wa.regs,sf]
    exact wb.change.write (wa.change.write
      (access.part (i := 4) (k := 4) h.pairSlot (by decide)).2)
  have addrFlags : (gpr b 5 + 0xffffffffffffffd4).toNat = (stackPtr s).toNat+20 := by
    rw [wb.regs,wa.regs,sf,BitVec.add_assoc,BitVec.add_assoc,BitVec.toNat_add_of_lt] <;>
      simp only [show ((8 : Word) + (8 + 4)).toNat = 20 by rfl] <;> omega
  obtain ⟨t,pt,wt⟩ := packetStore (op := op9e1 p.wide) pb 0x9e4 _ (dword b 1) flags
    (by omega) (pinned9e1 p.wide) ⟨pb.ip,flags⟩ rfl rfl
  have regs := wt.regs.trans (wb.regs.trans wa.regs)
  have pair : Binary.Change a t ((stackPtr s).toNat+16) ((stackPtr s).toNat+24) :=
    (wb.change.expand (by omega) (by omega)).then (wt.change.expand (by omega) (by omega))
  have change : Binary.Change s t ((stackPtr s).toNat+8) ((stackPtr s).toNat+24) :=
    (wa.change.expand (by omega) (by omega)).then (pair.expand (by omega) (by omega))
  refine ⟨t,h.refresh pt regs change,.cons wa.cert (.cons wb.cert (.one wt.cert)),regs,change,?_⟩
  rw [show stackPtr t = stackPtr s from congrFun regs 4,← sv,
    loadBefore pair _ _ (by omega) (by omega),readBack wa.toPutBlock (by decide) (by decide)]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
