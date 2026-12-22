import Kernel.Proofs.NicAdminAqHeader
import Kernel.Proofs.FlowCertAdminLoops
import Kernel.Proofs.NetRunTxDma
import Kernel.Proofs.RunServiceSlot

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

slot_rule NicAdmin.Submit.dma8_ok
slot_rule NicAdmin.Submit.dma209db9
slot_rule NicAdmin.Submit.dma209dc5
slot_rule NicAdmin.Submit.dma209df9
slot_rule FlowCert.ip209de6
slot_rule FlowCert.ip209de9
slot_rule FlowCert.ip209ded

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.NicAdmin.Submit (entryAdd entryOpcode header)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {x : View} {h : Nat} {a : Addr} {op : BitVec 8}

def AqByte (h : Nat) (a : Addr) : Prop := Window (Tx.adminSqEntryAddr h).toNat 64 a
abbrev AqLog (h : Nat) (a : Addr) (_ : UInt8) : Prop := AqByte h a

theorem aqSlot_nat (h : Nat) : (Tx.adminSqEntryAddr h).toNat = 0x1601000 + 64*(h%32) := by
  change (BitVec.ofNat 64 (0x1601000 + 64*(h%32))).toNat = _
  exact addr_nat (by omega)

theorem AqByte.input (hp : AqByte h a) : DmaRun.InputByte a := by
  have := aqSlot_nat h
  have := Nat.mod_lt h (show 32 > 0 by decide)
  unfold AqByte Window at hp
  unfold DmaRun.InputByte
  omega

theorem aqInside (h : Nat) : Inside (AqByte h) (Tx.adminSqEntryAddr h) 64 :=
  ⟨(FlowCert.adminInside h).1,(FlowCert.adminInside h).2.1,fun _ lo hi => ⟨lo,hi⟩⟩

theorem aqLogged {n : Nat} (g : Inside (AqByte h) a (n/8)) (v : BitVec n) :
    HighCert.Journal (AqLog h) (.store a v) := by
  intro q byte hit _
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a q v byte).mp hit
  exact g.byte j hj

theorem protectsAq (hw : valid w) (h : Nat) : HighCert.Protects w (AqLog h) := by
  intro q _ hp fix
  exact fixed_disjoint hw q fix (.inl (Send.inputDma (AqByte.input hp)))

theorem aqRx (h : Nat) : ∀ a v, AqLog h a v → ¬ RunService.RxRegion a :=
  fun _ _ hp => RunService.input_away (AqByte.input hp)

theorem cmdWs : Inside Direct.Workspace 0x123fe90 64 :=
  ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨by simp at lo; omega,by simp at hi; omega⟩)⟩

structure AqPosted (h : Nat) (op flag : BitVec 8) (x y : View) : Prop where
  pc : y.pc = 0x209dfd
  keep : KeepsRegs [0,1,2] x.regs y.regs
  ram : ∃ r, FlowCert.Dwords (Tx.adminSqEntryAddr h) 1 16
      (FlowCert.command (header x.ram h op) 0x123fe90) (header x.ram h op) 16 r ∧
    y.ram = memStore r (Tx.adminSqEntryAddr h + 3) flag

theorem slotApart (h : Nat) (hh : h < 13) (off : Addr) (lo : off.toNat < 64) :
    Separate (Tx.adminSqEntryAddr h) (16/8) (0x123fe90 + off) (8/8) ∧
    Separate (Tx.adminSqEntryAddr h + 2) (8/8) (0x123fe90 + off) (8/8) := by
  have loc := aqSlot_nat h
  have mod : h % 32 = h := Nat.mod_eq_of_lt (by omega)
  have two : (Tx.adminSqEntryAddr h + 2).toNat = (Tx.adminSqEntryAddr h).toNat + 2 :=
    addr_sum _ 2 (by omega)
  have cmd : ((0x123fe90 : Addr) + off).toNat = 0x123fe90 + off.toNat := by
    rw [BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  unfold Separate
  omega

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
