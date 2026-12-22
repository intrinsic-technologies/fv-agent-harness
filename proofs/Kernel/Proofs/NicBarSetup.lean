import Kernel.Proofs.NicBarAdminRegs
import Kernel.Proofs.NicBar
import Kernel.Proofs.NicBarRead

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Service Service.Shadow
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {off : Nat}

theorem pair_reg {f g : Nat → UInt8} (low : Contains cfg m off f)
    (high : Contains cfg m (off+4) g) :
    regWord cfg m off 8 = value f + 2^32 * value g := by
  let data : ByteArray := ⟨#[f 0, f 1, f 2, f 3, g 0, g 1, g 2, g 3]⟩
  have high' (i : Nat) (hi : i < 4) :
      peek m (BitVec.ofNat 64 (cfg.mmioBase.toNat + off + (4+i))) = some (g i) := by
    rw [← Nat.add_assoc, Nat.add_assoc cfg.mmioBase.toNat]
    exact high i hi
  have rd : readBytes m (cfg.mmioBase.toNat + off) 8 = some data := by
    apply readBytes_eq (data := data)
    intro i hi
    change i < 8 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact low 0 (by decide)
    · exact low 1 (by decide)
    · exact low 2 (by decide)
    · exact low 3 (by decide)
    · exact high' 0 (by decide)
    · exact high' 1 (by decide)
    · exact high' 2 (by decide)
    · exact high' 3 (by decide)
  rw [regWord,rd]
  change (f 0).toNat + 256 * ((f 1).toNat + 256 * ((f 2).toNat + 256 *
    ((f 3).toNat + 256 * value g))) = _
  unfold value
  omega

theorem pair_store (cfg : Ena.Config) (m : Ram) (v : BitVec 32) (bound : off + 8 ≤ barSize) :
    regWord cfg (store (store m off v) (off+4) 0) off 8 = v.toNat := by
  have low : Contains cfg (store (store m off v) (off+4) 0) off (octets v.toNat) := by
    intro i hi
    exact (store_away cfg (store m off v) 0 (off := off+4) (k := off) (len := 4)
      (by omega) (by omega) (.inr (Nat.le_refl _)) i hi).trans (stored cfg m off v i hi)
  rw [pair_reg low (stored _ _ _ _),value_octets _ v.isLt,value_octets _ (BitVec.isLt _)]
  exact Nat.add_zero _

theorem response_addr (cfg : Ena.Config) (m : Ram) :
    regWord cfg (memStore (memStore m 0xa8000060 0x1600000#32) 0xa8000064 0#32)
      Reg.mmioResp 8 = 0x1600000 :=
  pair_store cfg m 0x1600000 (off := Reg.mmioResp) (by decide)

def programAdmin (m : Ram) : Ram :=
  let m := store m Reg.intrMask 1
  let m := store (store m Reg.aqBase 0x1601000) (Reg.aqBase+4) 0
  let m := store m Reg.aqCaps 0x400020
  let m := store (store m Reg.acqBase 0x1602000) (Reg.acqBase+4) 0
  store m Reg.acqCaps 0x400020

theorem admin_regs (cfg : Ena.Config) (m : Ram) : AdminRegs cfg (programAdmin m) := by
  constructor <;> simp (disch := decide) only [programAdmin,store_other,pair_store,store_reg]
  all_goals rfl

theorem reg_frame {len : Nat} (frame : Frame (Rest cfg) m n) (bound : off + len ≤ barSize)
    (sep : off + len ≤ Reg.acqTail ∨ Reg.acqTail + 4 ≤ off) :
    regWord cfg n off len = regWord cfg m off len := by
  have hb := bar_bound cfg
  have same : readBytes n (cfg.mmioBase.toNat + off) len =
      readBytes m (cfg.mmioBase.toNat + off) len := by
    apply read_agree
    intro i hi
    apply frame
    constructor
    · rw [Nat.add_assoc]
      exact bar_inside cfg (by omega)
    · rw [in_tail,addr_nat (by omega)]
      omega
  rw [regWord,regWord,same]

theorem AdminRegs.frame (regs : AdminRegs cfg m) (hf : Frame (Rest cfg) m n) :
    AdminRegs cfg n := by
  constructor <;> rw [reg_frame hf (by decide) (by decide)]
  · exact regs.aq
  · exact regs.acq
  · exact regs.aqCaps
  · exact regs.acqCaps
  · exact regs.mask

end Kernel.Proofs.Direct.NicBar
