import Harness.Proofs.ProcessToolsFullResultOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (fullCode)
variable {s t u : CPU} {i : Nat}

theorem failed (site : Binary.Site fullCode s 0x1074)
    (ne : gpr s 0 ≠ 0xfffffffffffffff5) (negative : (gpr s 0).toInt < 0) :
    ∃ t, ToolsTrace.Cursor fullCode s t 0x1115 ∧
      stackPtr t = stackPtr s ∧ gpr t 8 = gpr s 0 := by
  have nz : gpr s 0 ≠ 0 := by
    intro eq
    rw [eq] at negative
    exact (by decide : ¬ (0#64).toInt < 0) negative
  obtain ⟨a,p,eq⟩ := ProcessTools.Installer.Full.classify site ne nz
  simp only [BitVec.msb_eq_toInt,decide_eq_true_eq] at p
  rw [ite_eq_left negative] at p
  obtain ⟨t,pt,val,keep⟩ := ProcessTools.Installer.Full.failed p (by rw [eq]; rfl)
  refine ⟨t,pt,?_,?_⟩
  · change gpr t 4 = gpr s 4
    rw [keep 4 (by decide),eq]; rfl
  · rw [val,eq]; rfl

structure Registers (s t : CPU) (offset : Word) : Prop where
  sp : stackPtr t = stackPtr s
  fd : gpr t 3 = gpr s 3
  index : gpr t 8 = offset
  length : gpr t 9 = gpr s 9
  base : gpr t 10 = gpr s 10

theorem afterPositive (site : Binary.Site fullCode s 0x1074) (pos : 0 < (gpr s 0).toInt) :
    ∃ t, ToolsTrace.Cursor fullCode s t
        (if (gpr s 8 + gpr s 0).toNat < (gpr s 9).toNat then 0x1060 else 0x1115) ∧
      Registers s t (gpr s 8 + gpr s 0) := by
  have nz : gpr s 0 ≠ 0 := by
    intro eq
    rw [eq] at pos
    exact (by decide : ¬ 0 < (0#64).toInt) pos
  have ne : gpr s 0 ≠ 0xfffffffffffffff5 := by
    intro eq
    rw [eq] at pos
    exact (by decide : ¬ 0 < (0xfffffffffffffff5#64).toInt) pos
  obtain ⟨a,p,eq⟩ := ProcessTools.Installer.Full.classify site ne nz
  simp only [BitVec.msb_eq_toInt,decide_eq_true_eq] at p
  rw [ite_eq_right (by omega)] at p
  obtain ⟨b,pb,sum,keep⟩ := ProcessTools.Installer.Full.count p
  obtain ⟨t,pt,et⟩ := ProcessTools.Installer.Full.testCount pb
  have count : gpr b 8 = gpr s 8 + gpr s 0 := by rw [sum,eq]; rfl
  have total : gpr b 9 = gpr s 9 := by rw [keep 9 (by decide),eq]; rfl
  rw [count,total] at pt
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · change gpr t 4 = gpr s 4
    rw [et,keep 4 (by decide),eq]; rfl
  · rw [et,keep 3 (by decide),eq]; rfl
  · rw [et,count]
  · rw [et,total]
  · rw [et,keep 10 (by decide),eq]; rfl

theorem offer (site : Binary.Site fullCode s 0x1060) :
    ∃ t, ToolsTrace.Cursor fullCode s t 0x1072 ∧ Registers s t (gpr s 8) ∧
      gpr t 0 = 1 ∧ gpr t 7 = gpr s 3 ∧ gpr t 6 = gpr s 10 + gpr s 8 ∧
      gpr t 2 = gpr s 9 - gpr s 8 := by
  obtain ⟨t,pt,nr,desc,buf,len,keep⟩ := ToolsEffects.offerRemaining_kept site
  rw [BitVec.shiftLeft_zero] at buf
  exact ⟨t,pt,⟨keep 4 (by decide),keep 3 (by decide),keep 8 (by decide),
    keep 9 (by decide),keep 10 (by decide)⟩,nr,desc,buf.trans (BitVec.add_zero _),len⟩

end JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
