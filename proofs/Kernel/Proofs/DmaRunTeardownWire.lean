import Kernel.Proofs.NicBarAdminRegs
import Kernel.Proofs.RxPostSelect
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {c : DestroyCommand}

def DestroyFields (c : DestroyCommand) (cmd : ByteArray) : Prop :=
  match c with
  | .sq => field cmd 2 1 = 2 ∧ field cmd 4 2 = 0 ∧ field cmd 6 1 = 32
  | .cq => field cmd 2 1 = 4 ∧ field cmd 4 2 = 0

private theorem octet {cmd : ByteArray} {off n v : Nat}
    (eq : field cmd off (n+1) = v) :
    field cmd off 1 = v % 256 ∧ field cmd (off+1) n = v / 256 := by
  change cmd[off]!.toNat + 256 * field cmd (off+1) n = v at eq
  have small : cmd[off]!.toNat < 256 := cmd[off]!.toBitVec.isLt
  change cmd[off]!.toNat = _ ∧ _
  omega

theorem DestroyFields.of_header {cmd : ByteArray}
    (h : field cmd 0 8 = if c == .sq then 0x002000000102000b else 0x0104000c) :
    DestroyFields c cmd := by
  have op := octet (octet (octet h).2).2
  have low := octet (octet op.2).2
  have high := octet low.2
  have dir := octet high.2
  have word : field cmd 4 2 = field cmd 4 1 + 256 * field cmd 5 1 := rfl
  cases c
  · refine ⟨op.1,?_,dir.1⟩
    rw [word,low.1,high.1] <;> rfl
  · refine ⟨op.1,?_⟩
    rw [word,low.1,high.1] <;> rfl

theorem destroy_read (dma : cfg.dma = c6iMetalLayout.nicDma)
    (owed : d.owedDestroy cfg m = some c) :
    ∃ cmd, readBytes m (ringEntry enaAqBase 32 64 c.index) 64 = some cmd ∧
      DestroyFields c cmd ∧ (c = .cq → d.ctrl.txSqDestroyed = true) := by
  dsimp only [Device.owedDestroy] at owed
  obtain ⟨_,sel⟩ := RxPost.passed owed
  have chosen : ∃ k : DestroyCommand, (k = .cq → d.ctrl.txSqDestroyed = true) ∧ (do
      guard (cfg.inDma (cfg.dmaBase + 0x1000 + k.index * 64) 64 &&
        cfg.inDma (k.acqEntry cfg) 64)
      let wire ← readBytes m (cfg.dmaBase + 0x1000 + k.index * 64) 64
      guard (field wire 0 8 == (if k == .sq then 0x002000000102000b else 0x0104000c) &&
        (wire.extract 8 64).data.all (· == 0))
      return k) = some c := by
    split at sel
    · split at sel
      · exact ⟨.sq,(fun h => by cases h),sel⟩
      · cases sel
    · split at sel
      · rename_i good
        simp only [Bool.and_eq_true] at good
        exact ⟨.cq,fun _ => good.1,sel⟩
      · cases sel
    · cases sel
  obtain ⟨k,closed,body⟩ := chosen
  obtain ⟨_,fetch⟩ := RxPost.passed body
  obtain ⟨cmd,rd,test⟩ := RxPost.selected fetch
  obtain ⟨valid,done⟩ := RxPost.passed test
  have eq : k = c := Option.some.inj done
  subst k
  simp only [Bool.and_eq_true] at valid
  refine ⟨cmd,?_,.of_header (beq_iff_eq.mp valid.1),closed⟩
  have base : cfg.dmaBase = enaDmaBase := by rw [Config.dmaBase,dma]; rfl
  rw [base] at rd
  rw [ringEntry,Nat.mod_eq_of_lt (show c.index < 32 by cases c <;> decide)]
  exact rd

structure TeardownAt (s : Kernel.Proofs.Checked.Ena.Step cfg m) (tail : Nat) : Prop where
  regs : NicBar.AdminRegs cfg s.ram
  entry : ∃ c : DestroyCommand, ∃ cmd, s.nic.adminHead = c.index ∧ tail = c.index + 1 ∧
    readBytes s.ram (ringEntry enaAqBase 32 64 c.index) 64 = some cmd ∧
    DestroyFields c cmd ∧ (c = .cq → s.nic.ctrl.txTail = none)

theorem TeardownAt.ofOwed (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = c.index)
    {tail : Nat} (door : tail = c.index + 1)
    (owed : s.nic.owedDestroy cfg s.ram = some c)
    (stopped : s.nic.ctrl.txSqDestroyed = true → s.nic.ctrl.txTail = none) :
    TeardownAt (withCtrl s {s.nic.ctrl with adminTail := none}) tail := by
  obtain ⟨cmd,rd,fields,closed⟩ := destroy_read dma owed
  exact ⟨regs,c,cmd,head,door,rd,fields,fun h => stopped (closed h)⟩

theorem TeardownAt.notify {s : Kernel.Proofs.Checked.Ena.Step cfg m} {tail : Nat} (h : TeardownAt s tail)
    (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    adminNotify i s tail = (adminOne i enaAqBase enaAcqBase 32 32 s).getD s := by
  cases wedge : s.nic.ctrl.wedged
  case true =>
    simp only [adminNotify,adminOne,wedge,Id.run,pure,ite_true]
    rfl
  obtain ⟨k,_,head,rfl,_⟩ := h.entry
  have step : advance k.index (k.index+1) 32 = some 1 := by cases k <;> decide
  have skip : (0x400020 / 65536 != 64 || 0x400020 / 65536 != 64 ||
      !ringValid cfg 0x1601000 32 64 || !ringValid cfg 0x1602000 32 64) = false := by
    unfold ringValid Config.inDma Config.dmaEnd Config.dmaBase
    rw [dma]
    decide
  simp only [adminNotify,Id.run,pure,h.regs.aq,h.regs.acq,h.regs.aqCaps,h.regs.acqCaps,
    wedge,head,show 0x400020 % 65536 = 32 from rfl,skip,Bool.false_eq_true,
    ite_false,show min 32 32 = 32 by decide,step]
  change consume (adminOne i enaAqBase enaAcqBase 32 32) s 1 =
    (adminOne i enaAqBase enaAcqBase 32 32 s).getD s
  rw [consume]
  cases adminOne i enaAqBase enaAcqBase 32 32 s <;> rfl

end Kernel.Proofs.Direct.DmaRun
