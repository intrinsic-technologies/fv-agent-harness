import Kernel.Proofs.PrepMemoryFields

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {l : Loader} {x : View} {m : Ram}
variable {a pc : Addr} {n : Nat} {Q : View → Prop}

theorem FinalStack.field (h : FinalStack w m) (v : UInt32)
    (bounds : 0x800000 ≤ a.toNat ∧ a.toNat+4 ≤ 0x803000) :
    FinalStack w (ramWriteU32 m a v) :=
  h.meta (Frame.u32 _ _ (meta_apart bounds))

theorem FinalStack.desc (h : FinalStack w m) {j : Nat} (u v : UInt32)
    (bounds : 0x802000 ≤ j ∧ j+16 ≤ 0x802040) :
    FinalStack w (descriptorWrites m j u v) := by
  unfold descriptorWrites pair
  dsimp only
  iterate 4
    apply FinalStack.field
    case bounds => rw [addr_nat (by omega)]; omega
  exact h

theorem FinalStack.first (h : FinalStack w m) : FinalStack w (toolsWrites w m) :=
  (h.desc (j := 0x802000) 0x900000 (0x900000+w.elfService.size).toUInt32 (by decide)).desc
    (j := 0x802010) 0xb00000 (0xb00000+w.elfTools.size).toUInt32 (by decide)

theorem loadSlot {d : BitVec 8}
    (site : PrepCert.Site pc (PrepCert.Form.load64 0x48 0 (.base 5 (.d8 d))))
    (next a v : Addr) (ip : x.pc = pc) (bp : x.regs[5] = 0x123fff0) (bank : Bank x.ram)
    (addr : 0x123fff0#64 + d.signExtend 64 = a) (nextPC : pc+4 = next)
    (range : 0x123ffa0 ≤ a.toNat ∧ a.toNat+8 ≤ 0x1240000) (text : inText next)
    (val : memLoad x.ram a 64 = v)
    (cont : PrepCert.Cert w l n ⟨next,x.put 0 v,x.flags,x.ram⟩ Q) :
    PrepCert.Cert w l (n+1) x Q := by
  have slot : x.regs[5] + d.signExtend 64 = a := by rw [bp]; exact addr
  refine PrepCert.Cert.issue site ip ?_ fun _ => ?_
  · change PrepCert.Read x.ram (x.regs[5]+d.signExtend 64) 8
    rw [slot]
    exact bank_read bank (by omega) (by omega) (.inr (by omega))
  · change inText (x.pc+4) ∧ True ∧ PrepCert.Cert w l n
      ⟨x.pc+4,x.put 0 (memLoad x.ram (x.regs[5]+d.signExtend 64) 64),x.flags,x.ram⟩ Q
    rw [slot,val,ip,nextPC]
    exact ⟨text,trivial,cont⟩

theorem writeEax {d : BitVec 32}
    (site : PrepCert.Site pc (PrepCert.Form.store32 0 (.abs none 0 d)))
    (next a : Addr) (v : UInt32) (ip : x.pc = pc) (bank : Bank x.ram)
    (addr : d.signExtend 64 = a) (nextPC : pc+7 = next)
    (range : 0x800000 ≤ a.toNat ∧ a.toNat+4 ≤ 0x803000) (text : inText next)
    (val : x.regs[0].setWidth 32 = v.toBitVec)
    (cont : Bank (ramWriteU32 x.ram a v) →
      PrepCert.Cert w l n ⟨next,x.regs,x.flags,ramWriteU32 x.ram a v⟩ Q) :
    PrepCert.Cert w l (n+1) x Q := by
  refine writeField site next a v ip bank range text ?_ ?_ cont
  · change PrepCert.Store x.ram a 4 → PrepCert.Store x.ram (d.signExtend 64) 4
    rw [addr]
    exact id
  · intro sample
    change Effect.mk (pc+7) x.regs x.flags (.store (d.signExtend 64) (x.regs[0].setWidth 32)) = _
    rw [val,addr,nextPC]

theorem put_rax (x : View) (v : Addr) : (x.put 0 v)[0] = v := by
  simp [View.put,gprIndex]

theorem put_rbp (x : View) (v : Addr) : (x.put 0 v)[5] = x.regs[5] := by
  simp [View.put,gprIndex]

theorem put_rsp (x : View) (v : Addr) : (x.put 0 v)[4] = x.regs[4] := by
  simp [View.put,gprIndex]

theorem put_r15 (x : View) (v : Addr) : (x.put 0 v)[15] = x.regs[15] := by
  simp [View.put,gprIndex]

theorem ip20ad84 : PrepCert.Site 0x20ad84 (PrepCert.Form.load64 0x48 0 (.base 5 (.d8 0xb0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.load64_local _ _ _,
    by decide +kernel,by decide,⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad88 : PrepCert.Site 0x20ad88 (PrepCert.Form.store32 0 (.abs none 0 0x802024)) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
   ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20adb0 : PrepCert.Site 0x20adb0 (PrepCert.Form.store32X 0x44 7 (.abs none 0 0x802034)) :=
  ⟨PrepCert.Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.store32X_local _ _ _,by decide +kernel,by decide,
   ⟨8,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

def keyWrites (w : InitialWorld) (m : Ram) :=
  descriptorWrites (toolsWrites w m) 0x802020 0 (w.payload 3).size.toUInt32

def mainWrites (w : InitialWorld) (m : Ram) :=
  descriptorWrites (keyWrites w m) 0x802030 0xd00000 (0xd00000+w.elfController.size).toUInt32

def mainEnd (w : InitialWorld) (x : View) : View :=
  ⟨0x20adce,x.put 0 (bump (w.payload 3).size),x.flags,mainWrites w x.ram⟩

theorem main_fields (h : RecordInput w x)
    (cont : Bank (mainWrites w x.ram) → PrepCert.Cert w l n (mainEnd w x) Q) :
    PrepCert.Cert w l (n+17) x Q := by
  refine first_fields h fun b0 => ?_
  refine writeField Legacy.at20ad79.site 0x20ad84 0x802020 0 rfl b0
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b1 => ?_)
  have slot := (h.stack.first.field (a := 0x802020) 0 (by decide)).key
  refine loadSlot ip20ad84 0x20ad88 0x123ffa0 _ rfl h.bp b1 rfl rfl
    (by decide) (by unfold inText; decide) slot ?_
  refine writeEax ip20ad88 0x20ad8f 0x802024 (w.payload 3).size.toUInt32 rfl b1
    rfl rfl (by decide) (by unfold inText; decide) ?_ (fun b2 => ?_)
  · change (x.put 0 (bump (w.payload 3).size))[0].setWidth 32 = _
    rw [put_rax,field_value]
  refine writeField Legacy.at20ad8f.site 0x20ad9a 0x802028 0 rfl b2
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b3 => ?_)
  refine writeField Legacy.at20ad9a.site 0x20ada5 0x80202c 0 rfl b3
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b4 => ?_)
  refine writeField Legacy.at20ada5.site 0x20adb0 0x802030 0xd00000 rfl b4
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b5 => ?_)
  refine writeField ip20adb0 0x20adb8 0x802034 (0xd00000+w.elfController.size).toUInt32
    rfl b5 (by decide) (by unfold inText; decide) id ?_ (fun b6 => ?_)
  · intro sample
    have eq : (x.put 0 (bump (w.payload 3).size))[15].setWidth 32 =
        (0xd00000+w.elfController.size).toUInt32.toBitVec := by
      rw [put_r15,h.controller,field_value]
    rw [← eq]
    rfl
  refine writeField Legacy.at20adb8.site 0x20adc3 0x802038 0 rfl b6
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b7 => ?_)
  exact writeField Legacy.at20adc3.site 0x20adce 0x80203c 0 rfl b7
    (by decide) (by unfold inText; decide) id (fun _ => rfl) cont

end Kernel.Proofs.Direct.PrepMemory
