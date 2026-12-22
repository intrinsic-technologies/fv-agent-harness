import Kernel.Proofs.PrepMemoryForms
import Kernel.Proofs.PrepMemoryExit

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {w : InitialWorld} {l : Loader} {x : View} {m : Ram}
variable {a pc : Addr} {op : Form} {n : Nat} {Q : View → Prop}

abbrev Bank (m : Ram) := Backed m ⟨0x100000,0x3ff00000⟩

theorem bank_read (back : Bank m) (lo : 0x100000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x40000000)
    (away : a.toNat+n ≤ 0x1208fd8 ∨ 0x1209000 ≤ a.toNat) :
    PrepCert.Read m a n := by
  refine ⟨hi,⟨by omega,.inr lo⟩,?_,⟨by omega,?_⟩⟩
  · intro i hi'
    apply back
    change 0x100000 ≤ (a+BitVec.ofNat 64 i).toNat ∧ (a+BitVec.ofNat 64 i).toNat < 0x40000000
    rw [addr_sum _ _ (by omega)]
    omega
  · intro p hp
    unfold PrepCert.Scratch at hp
    omega

theorem field_store (back : Bank m) (lo : 0x800000 ≤ a.toNat) (hi : a.toNat+4 ≤ 0x803000) :
    PrepCert.Store m a 4 := by
  refine ⟨bank_read back (by omega) (by omega) (.inl (by omega)),⟨by omega,?_⟩⟩
  intro p hp
  rcases hp with image | pages | tables
  · unfold imm inText inRO at image
    omega
  · have := pages.area.1
    omega
  · omega

theorem field_permit (v : BitVec 32) (lo : 0x800000 ≤ a.toNat) (hi : a.toNat+4 ≤ 0x803000) :
    PrepCert.Permit w l (.store a v) := by
  intro p hp hq
  exact .inl (low_declared _ (by unfold low; omega))

theorem field_value (n : Nat) : (bump n).setWidth 32 = n.toUInt32.toBitVec := by
  change _ = BitVec.ofNat 32 n
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,bump,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 from ⟨2^32,by decide⟩)]

theorem writeField (site : PrepCert.Site pc op) (next a : Addr) (v : UInt32)
    (ip : x.pc = pc) (bank : Bank x.ram)
    (range : 0x800000 ≤ a.toNat ∧ a.toNat+4 ≤ 0x803000)
    (text : inText next)
    (g : PrepCert.Store x.ram a 4 → op.guard x)
    (result : ∀ sample, op.eval {x with pc := pc} sample =
      ⟨next,x.regs,x.flags,.store a v.toBitVec⟩)
    (cont : Bank (ramWriteU32 x.ram a v) →
      PrepCert.Cert w l n ⟨next,x.regs,x.flags,ramWriteU32 x.ram a v⟩ Q) :
    PrepCert.Cert w l (n+1) x Q := by
  refine PrepCert.Cert.issue site ip (g (field_store bank range.1 range.2)) ?_
  intro sample
  have eq := result sample
  rw [← ip] at eq
  change op.eval x sample = _ at eq
  rw [eq]
  refine ⟨text,field_permit _ range.1 range.2,?_⟩
  change PrepCert.Cert w l n ⟨next,x.regs,x.flags,memStore x.ram a v.toBitVec⟩ Q
  rw [store32_eq]
  apply cont
  rw [← store32_eq]
  exact LoaderSpan.backed_store bank _ _

theorem ip20ad33 : PrepCert.Site 0x20ad33 (PrepCert.Form.store32 3 (.abs none 0 0x802004)) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
   ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ad5b : PrepCert.Site 0x20ad5b
    (PrepCert.Form.store32X 0x44 5 (.abs none 0 0x802014)) :=
  ⟨PrepCert.Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.store32X_local _ _ _,by decide +kernel,by decide,
   ⟨8,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

def serviceWrites (w : InitialWorld) (m : Ram) :=
  descriptorWrites m 0x802000 0x900000 (0x900000+w.elfService.size).toUInt32

def toolsWrites (w : InitialWorld) (m : Ram) :=
  descriptorWrites (serviceWrites w m) 0x802010 0xb00000 (0xb00000+w.elfTools.size).toUInt32

theorem first_fields (h : RecordInput w x)
    (cont : Bank (toolsWrites w x.ram) →
      PrepCert.Cert w l n ⟨0x20ad79,x.regs,x.flags,toolsWrites w x.ram⟩ Q) :
    PrepCert.Cert w l (n+8) x Q := by
  refine writeField Legacy.at20ad28.site 0x20ad33 0x802000 0x900000 h.pc h.bank
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b1 => ?_)
  refine writeField ip20ad33 0x20ad3a 0x802004 (0x900000+w.elfService.size).toUInt32
    rfl b1 (by decide) (by unfold inText; decide) id ?_ (fun b2 => ?_)
  · intro sample
    have eq : x.regs[3].setWidth 32 = (0x900000+w.elfService.size).toUInt32.toBitVec := by
      rw [h.service,field_value]
    rw [← eq]
    rfl
  refine writeField Legacy.at20ad3a.site 0x20ad45 0x802008 0 rfl b2
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b3 => ?_)
  refine writeField Legacy.at20ad45.site 0x20ad50 0x80200c 0 rfl b3
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b4 => ?_)
  refine writeField Legacy.at20ad50.site 0x20ad5b 0x802010 0xb00000 rfl b4
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b5 => ?_)
  refine writeField ip20ad5b 0x20ad63 0x802014 (0xb00000+w.elfTools.size).toUInt32
    rfl b5 (by decide) (by unfold inText; decide) id ?_ (fun b6 => ?_)
  · intro sample
    have eq : x.regs[13].setWidth 32 = (0xb00000+w.elfTools.size).toUInt32.toBitVec := by
      rw [h.tools,field_value]
    rw [← eq]
    rfl
  refine writeField Legacy.at20ad63.site 0x20ad6e 0x802018 0 rfl b6
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b7 => ?_)
  exact writeField Legacy.at20ad6e.site 0x20ad79 0x80201c 0 rfl b7
    (by decide) (by unfold inText; decide) id (fun _ => rfl) cont

end Kernel.Proofs.Direct.PrepMemory
