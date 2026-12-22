import Kernel.Proofs.IngressRunLoad
import Kernel.Proofs.RunServiceRam
import Kernel.Proofs.HighCertSlot

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunService (Payload bufBase)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

structure Source (D : Addr → Prop) (m : Ram) (p : Addr) (n : Nat) : Prop where
  low : Low m p p n
  stable : ∀ i < n, HighCert.Dma (p + bump i) → D (p + bump i)

variable {D : Addr → Prop} {m : Ram} {p : Addr} {i n id off : Nat} {f : ByteArray}

theorem Source.sub (h : Source D m p n) (i k : Nat) (fit : i+k ≤ n) :
    Source D m (p + bump i) k := by
  refine ⟨⟨rfl,h.low.bounds.sub _ _ fit,fun j hj => ?_⟩,fun j hj => ?_⟩
  · rw [BitVec.add_assoc,bump_add]
    exact h.low.present _ (by omega)
  · rw [BitVec.add_assoc,bump_add]
    exact h.stable _ (by omega)

abbrev ptr (id off : Nat) := bump (bufBase id + off)

theorem payload_byte (h : Payload m id off f) (hi : i < f.size) :
    peek m (ptr id off + bump i) = some (PacketFilter.byteAt f i) := by
  rw [ptr,bump_add]
  have eq := h i hi
  simp only [PacketFilter.byteAt,hi,↓reduceDIte]
  rw [getElem!_pos f i hi] at eq
  exact eq

theorem payload_load (h : Payload m id off f) (hi : i < f.size) :
    memLoad m (ptr id off + bump i) 8 = (PacketFilter.byteAt f i).toBitVec := by
  rw [memLoad_8]
  change ((peek m (ptr id off + bump i)).getD 0).toBitVec = _
  rw [payload_byte h hi]
  rfl

theorem payload_source (h : Payload m id off f) (hid : id < 32) (fits : off + f.size ≤ 2048) :
    Source (RxPost.Buffer id) m (ptr id off) f.size := by
  have eq : (ptr id off).toNat = bufBase id + off := by
    unfold ptr bump bufBase
    exact addr_nat (by omega)
  refine ⟨⟨rfl,?_,fun j hj => ?_⟩,fun j hj _ => ?_⟩
  · unfold Inside
    rw [eq]
    unfold bufBase
    refine ⟨by omega,by omega,fun q lo hi => .inr (.inr (.inl ?_))⟩
    unfold HighCert.Dma
    omega
  · rw [payload_byte h hj]
    rfl
  · change id < 32 ∧ bufBase id ≤ (ptr id off + bump j).toNat ∧
      (ptr id off + bump j).toNat < bufBase id + 2048
    rw [ptr,bump_add]
    unfold bump bufBase
    rw [addr_nat (by omega)]
    omega

abbrev cfgPtr : Addr := 0x62a9c0

theorem cfg_source (D : Addr → Prop) (h : Present m) : Source D m cfgPtr 22 := by
  have ins : Inside Inputs cfgPtr 22 := by
    refine ⟨by decide,by decide,fun p lo hi => .inl (.inl ?_)⟩
    change 0x62a9c0 ≤ p.toNat at lo
    change p.toNat < 0x62a9c0 + 22 at hi
    omega
  refine ⟨⟨rfl,ins.mono (fun _ => .inl),fun i hi => h _ (ins.byte i hi)⟩,fun i hi dma => ?_⟩
  have hp := HighCert.Support.inputs D (ins.byte i hi)
  rcases hp with hp | hp
  · exact hp.2 dma
  · change 2^32 ≤ (cfgPtr + bump i).toNat ∧ _ at hp
    unfold HighCert.Dma at dma
    omega

variable {code : List UInt8} {len bits : Nat} {dst : BitVec 5} {am : AddrMode} {pc : Addr}

structure LoadAt (pc : Addr) (code : List UInt8) (len bits : Nat) (dst : BitVec 5)
    (am : AddrMode) : Prop where
  verified : ∀ p, SlotModel.HighCert.Verified (fetch p code len bits dst am)
  bytes : Encoded pc code

theorem LoadAt.site (atPc : LoadAt pc code len bits dst am)
    (src : Source D m p (bits/8)) : SlotModel.HighCert.Site D pc (fetch p code len bits dst am) :=
  ⟨atPc.verified _,fetch_local _ _ _ _ _ src.stable,atPc.bytes,by intro s t; rfl,fetch_present _ _ _ _ _ _⟩

abbrev Path (D : Addr → Prop) := SlotModel.HighCert.Track D (fun _ _ => False)

theorem LoadAt.step {Q : View → Prop} {x : View} {k : Nat}
    (load : LoadAt pc code len bits dst am) (ip : x.pc = pc)
    (src : Source D x.ram p (bits/8)) (ea : x.ea am len = p)
    (cont : Path D k ⟨pc + bump len,x.put dst ((memLoad x.ram p bits).setWidth 64),x.flags,x.ram⟩ Q) :
    Path D (k+1) x Q := by
  refine .memory (load.site src) ip ⟨ea,src.low.bounds,src.low.present⟩ ?_ fun _ => ?_
  · intro _ _ _ h
    exact False.elim (List.not_mem_nil h)
  · rw [← ip] at cont
    exact cont

end Kernel.Proofs.Direct.IngressFilter
