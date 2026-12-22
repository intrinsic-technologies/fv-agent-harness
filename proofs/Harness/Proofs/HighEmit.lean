import Harness.Proofs.HighEmitSpec
import Harness.Proofs.HighEmitRows
import Harness.Proofs.HighEmitBind

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t : X86.State σ}

variable [Separate σ] {n : Nat}

theorem emitCount (p : InReply s t 0x3e80 0) (table : gpr t 12 = values)
    (output : memLoad t.external (frameAt s 120) 64 = batchBase)
    (count : field32 t.external (frameAt s 480) n) (small : n ≤ 8) (nz : n ≠ 0) :
    ∃ u ix, BeforeTag s u t.external [n.toUInt8] 0 ix := by
  obtain ⟨a,ha,ga⟩ := x3e80 (CertCursor.start (p.site emitFound)) (p.read 480 4 (by decide) (by decide))
  have val : memLoad t.external (gpr t 5 + (-480#64)) 32 = BitVec.ofNat 32 n := by
    rw [p.bp]; exact count
  rw [val,u32_widen (by omega)] at ga
  obtain ⟨c,hc,gc,fc⟩ := x3e86 ha
  obtain ⟨d,hd,gd⟩ := x3e88 hc
  have num : dword a 0 = BitVec.ofNat 32 n := by rw [dword,ga]; exact u32_narrow
  rw [fc,num] at hd
  have pd := p.later hd (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl) (by rw [gd,gc,ga]; rfl)
  have ne : BitVec.ofNat 32 n ≠ 0 := by
    rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact nz
  rw [beq_eq_false_iff_ne.mpr ne] at pd
  obtain ⟨e,he,ge⟩ := x3e8e (CertCursor.start (pd.site emitFound)) (pd.read 120 8 (by decide) (by decide))
  have out : memLoad d.external (gpr d 5 + (-120#64)) 64 = batchBase := by
    rw [pd.bp,hd.mem]; exact output
  rw [out] at ge
  have pe : Emitting s e t.external 0x3e92 [] (memLoad e.external (frameAt s 48) 64) :=
    ⟨pd.later he (by rw [ge]; rfl) (by rw [ge]; rfl) (by rw [ge]; rfl),
      by rw [he.mem,hd.mem]; exact Changed.refl,rfl,by rw [ge,gd,gc,ga]; exact table,Resident.nil⟩
  have dst : gpr e 15 + 0 = outPtr [] := by rw [ge]; rfl
  obtain ⟨f,w⟩ := x3e92 (pe.site emitFound) (pe.plain.wr (by decide) dst)
  have byte : (gpr e 0).setWidth 8 = n.toUInt8.toBitVec := by rw [ge,gd,gc,ga]; exact lowByte _
  have pf := pe.write (by decide) w dst byte
  obtain ⟨g,hg,gg⟩ := x3e95 (CertCursor.start (pf.site emitFound))
  obtain ⟨u,hu,gu⟩ := x3e98 hg
  rw [BitVec.xor_self] at gu
  have pu := pf.later hu (by rw [gu,gg]; rfl) (by rw [gu,gg]; rfl)
    (by rw [gu,gg]; rfl) (by rw [gu,gg]; rfl)
  exact ⟨u,_,pu,by rw [gu]; rfl,by rw [gu,gg,w.regs,ge]; rfl⟩

end

theorem emitBranch : EmitBranch := by
  intro exit σ _ _ _ _ _ _ _ _ s t raw a stop chunks items finish safe walk
  have len : 0 < items.length := List.length_pos_iff.mpr finish.nonempty
  have entry : InReply s t 0x3e80 0 := ⟨finish.toInReply,safe,walk⟩
  obtain ⟨v,ix,pv⟩ := emitCount entry finish.table finish.output finish.batch.count
    finish.batch.row (Nat.ne_of_gt len)
  have bound := finish.batch.cap
  obtain ⟨w,iy,pw⟩ := emitRows pv finish.batch.count finish.batch.row (Nat.zero_add _)
    len finish.batch.records (by
      rw [serialize,List.length_cons] at bound
      rw [List.length_cons,List.length_nil]
      omega)
  exact bindSuccess exit pw.toChecked (pw.plain.selected finish.selected) pw.bytes

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
