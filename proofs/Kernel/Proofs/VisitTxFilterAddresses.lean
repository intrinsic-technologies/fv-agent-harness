import Kernel.Proofs.VisitTxFilterIp
import Kernel.Proofs.VisitTxFilterStack

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Live (f : ByteArray) (x : View) : Prop where
  cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64
  dx : x.regs[2] = (octet f 26).setWidth 64
  r8 : x.regs[8] = (octet f 30).setWidth 64
  r9 : x.regs[9] = (octet f 27).setWidth 64
  r10 : x.regs[10] = (octet f 31).setWidth 64

variable {w : InitialWorld} {cfg : FilterConfig} {root x y : View} {f : ByteArray}

theorem Live.step {rs : List Nat} (h : Live f x) (keep : KeepsRegs rs x.regs y.regs)
    (free : 1 ∉ rs ∧ 2 ∉ rs ∧ 8 ∉ rs ∧ 9 ∉ rs ∧ 10 ∉ rs) : Live f y :=
  ⟨(keep 1 (by decide) free.1).trans h.cx,(keep 2 (by decide) free.2.1).trans h.dx,
    (keep 8 (by decide) free.2.2.1).trans h.r8,(keep 9 (by decide) free.2.2.2.1).trans h.r9,
    (keep 10 (by decide) free.2.2.2.2).trans h.r10⟩

theorem Before.same (h : Before root x) (regs : y.regs = x.regs)
    (ram : y.ram = x.ram) : Before root y :=
  ⟨by rw [regs]; exact h.keep,ram.trans h.ram⟩

theorem Before.settings (h : Before root x) (s : Start cfg f root) : Settings x.ram cfg := by
  rw [h.ram]
  exact s.settings

theorem sourceTest (s : Start cfg f root) (h : Before root x) (ip : x.pc = 0x20661c)
    (cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64) :
    Run w 14 x (fun y =>
      y.pc = (if loadBe32 f 26 = cfg.localIpBe then 0x206650 else 0x2066e8) ∧
      Before root y ∧ y.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64 ∧
      y.regs[2] = (octet f 26).setWidth 64 ∧ y.regs[9] = (octet f 27).setWidth 64) := by
  refine (sourceHigh (w := w) ip (h.arg s)).bind (k := 7) ?_
  rintro a ⟨pa,dx,r9,top,ka,ma⟩
  have ha := h.step ka ma (by simp)
  refine (sourceLow (w := w) pa (ha.arg s) top).bind (k := 2) ?_
  rintro b ⟨pb,word,kb,mb⟩
  have hb := ha.step kb mb (by simp)
  refine (sourceCompare (w := w) pb (hb.arg s).di (hb.settings s) word).weaken ?_
  rintro c ⟨pc,rc,mc⟩
  refine ⟨pc,hb.same rc mc,?_⟩
  rw [rc,kb 1 (by decide) (by decide),kb 2 (by decide) (by decide),kb 9 (by decide) (by decide)]
  exact ⟨(ka 1 (by decide) (by decide)).trans cx,dx,r9⟩

theorem destTest (s : Start cfg f root) (h : Before root x) (ip : x.pc = 0x206650)
    (cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64)
    (dx : x.regs[2] = (octet f 26).setWidth 64)
    (r9 : x.regs[9] = (octet f 27).setWidth 64) :
    Run w 15 x (fun y =>
      y.pc = (if loadBe32 f 30 = cfg.providerIpBe then 0x206684 else 0x2066ea) ∧
      Before root y ∧ y.regs[0] = 0 ∧ Live f y) := by
  refine (destHigh (w := w) ip (h.arg s)).bind (k := 8) ?_
  rintro a ⟨pa,r8,r10,top,ka,ma⟩
  have ha := h.step ka ma (by simp)
  have live : Live f a :=
    ⟨(ka 1 (by decide) (by decide)).trans cx,(ka 2 (by decide) (by decide)).trans dx,
      r8,(ka 9 (by decide) (by decide)).trans r9,r10⟩
  refine (destLow (w := w) pa (ha.arg s) top).bind (k := 3) ?_
  rintro b ⟨pb,word,kb,mb⟩
  have hb := ha.step kb mb (by simp)
  refine (clearAx (w := w) pb (by decide) ip20667c).bind (k := 2) ?_
  rintro c ⟨pc,zero,kc,mc⟩
  have hc := hb.step kc mc (by simp)
  rw [← kc 11 (by decide) (by decide)] at word
  refine (destCompare (w := w) pc (hc.arg s).di (hc.settings s) word).weaken ?_
  rintro d ⟨pd,rd,md⟩
  refine ⟨pd,hc.same rd md,by rw [rd,zero],?_⟩
  have kd : KeepsRegs [] c.regs d.regs := by rw [rd]; exact .refl _ _
  exact ((live.step kb (by decide)).step kc (by decide)).step kd (by decide)

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
