import Kernel.Proofs.VisitTxFilterAddresses

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Header (cfg : FilterConfig) (f : ByteArray) : Prop where
  ether : loadBe16 f 12 = 0x800
  v4 : PacketFilter.byteAt f 14 = 0x45
  min : 40 ≤ total f
  size : 14 + total f = f.size
  frag : loadBe16 f 20 &&& 0x3fff = 0
  tcp : PacketFilter.byteAt f 23 = 6
  host : loadBe32 f 26 = cfg.localIpBe
  peer : loadBe32 f 30 = cfg.providerIpBe

variable {w : InitialWorld} {cfg : FilterConfig} {root x : View} {f : ByteArray} {k : Nat}

theorem Header.accepted (s : Start cfg f root) (h : Header cfg f)
    (ip : ipv4HeaderChecksumValid f = true)
    (min : 5 ≤ (PacketFilter.byteAt f 46 >>> 4).toNat)
    (data : 4 * (PacketFilter.byteAt f 46 >>> 4).toNat ≤ tcpSize f)
    (port : loadBe16 f 36 = cfg.providerPort) (tcp : tcpChecksumValid f (tcpSize f) = true) :
    allowedEgressFrame cfg f = true := by
  have mac := s.mac
  simp only [addresses,Bool.and_eq_true] at mac
  unfold allowedEgressFrame allowedPacket
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s.arg.lo,s.arg.packet.bound⟩,mac.1⟩,mac.2⟩,h.ether⟩,h.v4⟩,
    h.min⟩,h.size⟩,h.frag⟩,h.tcp⟩,h.host⟩,h.peer⟩,ip⟩,min⟩,data⟩,port⟩,tcp⟩

theorem checkPc {n bad : Nat} {A : Prop} [Decidable A] {p q : Addr} {P Q : View → Prop}
    (test : Run w n x (fun y => y.pc = (if A then p else q) ∧ P y))
    (yes : ∀ y : View, y.pc = p → P y → A → Run w k y Q)
    (no : ∀ y : View, y.pc = q → P y → Run w bad y Q) :
    Run w (n + if A then k else bad) x Q := by
  refine test.bind ?_
  rintro y ⟨pc,h⟩
  by_cases a : A
  · rw [ite_eq_left a] at pc ⊢
    exact yes y pc h a
  · rw [ite_eq_right a] at pc ⊢
    exact no y pc h

def ipCost (cfg : FilterConfig) (f : ByteArray) (k : Nat) : Nat :=
  6 + if loadBe16 f 20 &&& 0x3fff = 0 then
    2 + if PacketFilter.byteAt f 23 = 6 then
      14 + if loadBe32 f 26 = cfg.localIpBe then
        15 + if loadBe32 f 30 = cfg.providerIpBe then k else 1
      else 2
    else 2
  else 2

def headerCost (cfg : FilterConfig) (f : ByteArray) (k : Nat) : Nat :=
  5 + if loadBe16 f 12 = 0x800 then
    2 + if PacketFilter.byteAt f 14 = 0x45 then
      5 + if 40 ≤ total f then
        4 + if 14 + total f = f.size then ipCost cfg f k else 1
      else 1
    else 2
  else 2

def Continue (w : InitialWorld) (cfg : FilterConfig) (f : ByteArray) (root : View) (k : Nat) :=
  ∀ y, Header cfg f → Before root y → y.pc = 0x206684 → y.regs[0] = 0 → Live f y →
    Run w k y (Result cfg f root)

theorem ipGuards (s : Start cfg f root) (h : Before root x) (ip : x.pc = 0x2065fb)
    (cx : x.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64)
    (ether : loadBe16 f 12 = 0x800) (ver : PacketFilter.byteAt f 14 = 0x45)
    (min : 40 ≤ total f) (size : 14 + total f = f.size)
    (tail : Continue w cfg f root k) : Run w (ipCost cfg f k) x (Result cfg f root) := by
  unfold ipCost
  refine checkPc (fragment ip (h.arg s)) ?_ ?no
  case no =>
    rintro a pa ⟨ka,ma⟩
    exact shortReject s (h.step ka ma (by simp)) pa
  rintro a pa ⟨ka,ma⟩ frag
  have ha := h.step ka ma (by simp)
  refine checkPc (protocol pa (ha.arg s)) ?_ ?no
  case no =>
    rintro b pb ⟨rb,mb⟩
    exact shortReject s (ha.same rb mb) pb
  rintro b pb ⟨rb,mb⟩ tcp
  have hb := ha.same rb mb
  have cx' : b.regs[1] = (loadBe16 f 16).toBitVec.setWidth 64 := by
    rw [rb,ka 1 (by decide) (by decide),cx]
  refine checkPc (sourceTest s hb pb cx') ?_ ?no
  case no => exact fun _ pc t => shortReject s t.1 pc
  rintro c pc ⟨hc,cx,dx,r9⟩ host
  refine checkPc (destTest s hc pc cx dx r9) ?_ ?no
  · rintro d pd ⟨hd,zero,live⟩ peer
    exact tail d ⟨ether,ver,min,size,frag,tcp,host,peer⟩ hd pd zero live
  · exact fun _ pd t => shortRet s t.1 pd t.2.1

theorem runHeader (s : Start cfg f root) (ip : root.pc = 0x2065b7)
    (tail : Continue w cfg f root k) :
    Run w (headerCost cfg f k) root (Result cfg f root) := by
  unfold headerCost
  have h : Before root root := ⟨.refl _ _,rfl⟩
  refine checkPc (etherType ip s.arg) ?_ ?no
  case no =>
    rintro a pa ⟨ka,ma⟩
    exact shortReject s (h.step ka ma (by simp)) pa
  rintro a pa ⟨ka,ma⟩ ether
  have ha := h.step ka ma (by simp)
  refine checkPc (version pa (ha.arg s)) ?_ ?no
  case no =>
    rintro b pb ⟨rb,mb⟩
    exact shortReject s (ha.same rb mb) pb
  rintro b pb ⟨rb,mb⟩ ver
  have hb := ha.same rb mb
  refine checkPc (minTotal pb (hb.arg s)) ?_ ?no
  case no =>
    rintro c pc ⟨zero,_,kc,mc⟩
    exact shortRet s (hb.step kc mc (by simp)) pc zero
  rintro c pc ⟨zero,cx,kc,mc⟩ min
  have hc := hb.step kc mc (by simp)
  have dx : c.regs[2].toNat = f.size := by
    rw [kc 2 (by decide) (by decide),rb,ka 2 (by decide) (by decide),s.dx]
  refine checkPc (exactTotal pc cx dx) ?_ ?no
  · rintro d pd ⟨kd,md⟩ size
    exact ipGuards s (hc.step kd md (by simp)) pd ((kd 1 (by decide) (by decide)).trans cx)
      ether ver min size tail
  · rintro d pd ⟨kd,md⟩
    exact shortRet s (hc.step kd md (by simp)) pd ((kd 0 (by decide) (by decide)).trans zero)

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
