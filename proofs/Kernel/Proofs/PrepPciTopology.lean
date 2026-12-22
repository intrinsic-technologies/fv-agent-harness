import Kernel.Proofs.PrepPciBars

namespace Kernel.Proofs.Direct.PrepPci
open Kernel.Spec.Platform Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {h : Hardware} {i : Nat}

def query (addr : UInt32) : Pci := { latch := addr }

abbrev Static (addr : UInt32) (bdf reg : Nat) : Prop :=
  (query addr).selected = true ∧ (query addr).bar = false ∧
  ((query addr).bdf == endpoint && (query addr).reg == PciReg.command) = false ∧
  (query addr).bdf = bdf ∧ (query addr).reg = reg

theorem static_read {a : UInt32} {b r : Nat} (ok : Static a b r) :
    (query a).read h = h.config b r := by
  rw [Pci.read,ok.2.1,ok.2.2.1]
  simp only [Bool.false_eq_true,↓reduceIte,ok.2.2.2.1,ok.2.2.2.2]

theorem topology_selectors :
    Static 0x80300000 endpoint PciReg.vendorDevice ∧
    Static 0x802e0800 bridge PciReg.vendorDevice ∧
    Static 0x80c10000 serial PciReg.vendorDevice ∧
    Static 0x80300008 endpoint PciReg.classRev ∧
    Static 0x8030000c endpoint PciReg.headerType ∧
    (query 0x80300004).selected = true ∧
    Static 0x802e0808 bridge PciReg.classRev ∧
    Static 0x802e080c bridge PciReg.headerType ∧
    Static 0x802e0804 bridge PciReg.command ∧
    Static 0x802e0818 bridge PciReg.busNumbers ∧
    Static 0x802e0820 bridge PciReg.memWindow ∧
    Static 0x802e0824 bridge PciReg.prefMemWindow ∧
    Static 0x802e0828 bridge PciReg.prefBaseUpper ∧
    Static 0x802e082c bridge PciReg.prefLimitUpper ∧
    Static 0x80c10008 serial PciReg.classRev ∧
    Static 0x80c1000c serial PciReg.headerType ∧
    Static 0x80c10004 serial PciReg.command ∧
    Static 0x80c10010 serial PciReg.bar0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def Tests (h : Hardware) : Prop :=
  let r := fun a => ((query a).read h).toBitVec
  r 0x80300000 = 0xec201d0f ∧
  r 0x802e0800 = 0xbec21d0f ∧
  r 0x80c10000 = 0x82501d0f ∧
  r 0x80300008 &&& 0xffffff00 = 0x02000000 ∧
  r 0x8030000c &&& 0xff0000 = 0 ∧
  (r 0x80300004).extractLsb' 0 16 = 0 ∧
  r 0x802e0808 &&& 0xffff0000 = 0x06040000 ∧
  r 0x802e080c &&& 0x7f0000 = 0x010000 ∧
  (~~~(r 0x802e0804)).extractLsb' 0 8 &&& 6 = 0 ∧
  r 0x802e0818 &&& 0xffffff = 0x30302e ∧
  r 0x802e0820 = 0xa810a800 ∧
  r 0x802e0824 = 0xfdf1fd01 ∧
  r 0x802e0828 = 0x22ff ∧
  r 0x802e082c = 0x22ff ∧
  r 0x80c10008 &&& 0xffff0000 = 0x07000000 ∧
  r 0x80c1000c &&& 0x7f0000 = 0 ∧
  (r 0x80c10004).extractLsb' 0 8 &&& 2 ≠ 0 ∧
  r 0x80c10010 = 0xea600000

theorem command_zero :
    ((query 0x80300004).read h).toBitVec.extractLsb' 0 16 = 0 := by
  have eq : ((query 0x80300004).read h).toUInt16 = 0 := readCommand (h := h) {}
  have e := congrArg UInt16.toBitVec eq
  rw [UInt32.toBitVec_toUInt16] at e
  exact e

private theorem endpoint_class (x : UInt32) :
    x.toBitVec &&& 0xffffff00 = 0x02000000 ↔ x >>> 8 = 0x020000 := by
  rw [← UInt32.toBitVec_inj,UInt32.toBitVec_shiftRight]
  bv_kernel

private theorem bridge_class (x : UInt32) :
    x.toBitVec &&& 0xffff0000 = 0x06040000 ↔ x >>> 16 = 0x0604 := by
  rw [← UInt32.toBitVec_inj,UInt32.toBitVec_shiftRight]
  bv_kernel

private theorem uart_class (x : UInt32) :
    x.toBitVec &&& 0xffff0000 = 0x07000000 ↔ x >>> 16 = 0x0700 := by
  rw [← UInt32.toBitVec_inj,UInt32.toBitVec_shiftRight]
  bv_kernel

private theorem bridge_command (x : UInt32) :
    (~~~x.toBitVec).extractLsb' 0 8 &&& 6 = 0 ↔ x &&& 6 = 6 := by
  rw [← UInt32.toBitVec_inj,UInt32.toBitVec_and]
  bv_kernel

private theorem uart_command (x : UInt32) :
    x.toBitVec.extractLsb' 0 8 &&& 2 ≠ 0 ↔ x &&& 2 = 2 := by
  rw [← UInt32.toBitVec_inj,UInt32.toBitVec_and]
  bv_kernel

def siblingAddr (i : Nat) : UInt32 :=
  ((endpoint + i * 8).toUInt32 <<< 8) ||| 0x80000000

theorem sibling_selector (lo : 1 ≤ i) (hi : i < 32) :
    Static (siblingAddr i) (endpoint + i * 8) PciReg.vendorDevice := by
  have checked : ∀ j : Fin 31, Static (siblingAddr (j.val+1))
      (endpoint + (j.val+1) * 8) PciReg.vendorDevice := by
    unfold Static
    decide +kernel
  simpa only [Nat.sub_add_cancel lo] using checked ⟨i-1,by omega⟩

def Scan (h : Hardware) (n : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < n →
    ((query (siblingAddr j)).read h).toBitVec.extractLsb' 0 16 = 0xffff

theorem scan_step (lo : 1 ≤ i) :
    Scan h (i+1) ↔ Scan h i ∧
    ((query (siblingAddr i)).read h).toBitVec.extractLsb' 0 16 = 0xffff := by
  constructor
  · exact fun ok => ⟨fun j lj hj => ok j lj (by omega),ok i lo (by omega)⟩
  · rintro ⟨before,last⟩ j lj hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact before j lj lt
    · exact last

private theorem vendor_absent (x : UInt32) :
    x.toBitVec.extractLsb' 0 16 = 0xffff ↔ x &&& 0xffff = 0xffff := by
  rw [← UInt32.toBitVec_inj,UInt32.toBitVec_and]
  bv_kernel

theorem scan_iff : Scan h 32 ↔ h.siblingSlotsEmpty := by
  constructor
  · intro done j lo hi
    have eq := done j lo hi
    rw [static_read (sibling_selector lo hi)] at eq
    exact (vendor_absent _).mp eq
  · intro ok j lo hi
    rw [static_read (sibling_selector lo hi)]
    exact (vendor_absent _).mpr (ok j lo hi)

def SizeCheck (h : Hardware) : Prop :=
  ∀ j, j < 6 → (barState j h.barMasks).read h = masks.getD j 0

theorem size_iff (hc : h.Contract) : SizeCheck h ↔ h.barMasks = masks := by
  constructor
  · intro ok
    apply List.ext_getElem
    · exact hc
    intro j hj hk
    have hi : j < 6 := hk
    have eq := ok j hi
    rw [bar_read hi] at eq
    simpa only [List.getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
      Option.getD_some] using eq
  · intro eq j hj
    rw [bar_read hj,eq]

private theorem masked_eq {x y z : UInt32} (eq : x &&& y = z) :
    x.toBitVec &&& y.toBitVec = z.toBitVec := by
  rw [← UInt32.toBitVec_and,eq]

theorem supported (hc : h.Contract) :
    Tests h ∧ Scan h 32 ∧ SizeCheck h ↔ h.Supported := by
  obtain ⟨a,b,c,d,e,_,g,j,k,l,m,n,o,p,q,r,s,t⟩ := topology_selectors
  unfold Tests Hardware.Supported Hardware.endpointSupported Hardware.bridgeSupported
    Hardware.serialSupported
  simp only [static_read a,static_read b,static_read c,static_read d,static_read e,
    command_zero,static_read g,static_read j,static_read k,static_read l,static_read m,
    static_read n,static_read o,static_read p,static_read q,static_read r,static_read s,
    static_read t,endpoint_class,bridge_class,uart_class,bridge_command,uart_command,
    scan_iff,size_iff hc,true_and]
  constructor
  · rintro ⟨⟨a,b,c,d,e,g,j,k,l,m,n,o,p,q,r,s,t⟩,scan,size⟩
    refine ⟨⟨?_,d,?_,size⟩,⟨?_,g,?_,k,?_,?_,?_,?_,?_⟩,⟨?_,q,?_,s,?_⟩,scan⟩ <;>
      apply UInt32.toBitVec_inj.mp <;>
      first | assumption | (rw [UInt32.toBitVec_and]; assumption)
  · rintro ⟨⟨a,d,e,size⟩,⟨b,g,j,k,l,m,n,o,p⟩,⟨c,q,r,s,t⟩,scan⟩
    exact ⟨⟨congrArg UInt32.toBitVec a,congrArg UInt32.toBitVec b,congrArg UInt32.toBitVec c,
      d,masked_eq e,g,masked_eq j,k,masked_eq l,congrArg UInt32.toBitVec m,
      congrArg UInt32.toBitVec n,congrArg UInt32.toBitVec o,congrArg UInt32.toBitVec p,
      q,masked_eq r,s,congrArg UInt32.toBitVec t⟩,scan,size⟩

end Kernel.Proofs.Direct.PrepPci
