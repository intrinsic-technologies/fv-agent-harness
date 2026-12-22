import Kernel.Proofs.PortCodecHexMacStep

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine NicExec Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {entry body back exit base : Addr} {x y : View} {i offset cost : Nat}
  {mac : MacAddr} {source : Ram → Prop} {adjust : Bool}

def partialMac (mac : MacAddr) (i : Nat) : List UInt8 :=
  macBytes (mac.toBytes.data.toList.take i)

private theorem partialLength (mac : MacAddr) (hi : i ≤ 6) :
    (partialMac mac i).length = 2*i := by
  rw [partialMac,macBytes_length,List.length_take,Nat.min_eq_left (show i ≤ mac.toBytes.data.toList.length from hi)]

private theorem partialNext (mac : MacAddr) (hi : i < 6) :
    partialMac mac (i+1) = partialMac mac i ++
      (hexDigits (baByte mac.toBytes i).toNat 2).toUTF8.data.toList := by
  have len : i < mac.toBytes.data.toList.length := hi
  unfold partialMac macBytes
  rw [List.take_succ_eq_append_getElem len,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,Array.getElem_toList,baByte,
    dite_eq_left (show i < mac.toBytes.size from hi)]
  rfl

structure MacPrefix (entry exit base : Addr) (offset i : Nat) (adjust : Bool)
    (mac : MacAddr) (x y : View) : Prop where
  ip : y.pc = if i = 6 then exit else entry
  dx : y.regs[2] = bump i
  ptr : y.regs[14] = Tx.atByte (offset+2*i)
  count : y.regs[15] = if adjust ∧ i ≠ 0 then base - Tx.atByte (offset+2*(i-1)) else x.regs[15]
  keep : KeepsRegs [1,2,6,7,8,9,14,15] x.regs y.regs
  output : Output offset (partialMac mac i) x.ram y.ram

private theorem advance (h : MacPrefix entry exit base offset i adjust mac x y)
    {z : View} (hi : i < 6)
    (r : MacStep entry exit i (offset+2*i) (baByte mac.toBytes i)
      (if adjust then base-Tx.atByte (offset+2*i) else y.regs[15]) y z) :
    MacPrefix entry exit base offset (i+1) adjust mac x z := by
  refine ⟨r.ip,r.dx,?_,?_,h.keep.trans r.keep,?_⟩
  · rw [r.ptr,show offset + 2*i + 2 = offset + 2*(i+1) by omega]
  · rw [r.count,h.count]
    cases adjust <;> simp
  · rw [partialNext mac hi]
    apply h.output.append
    rw [partialLength mac (Nat.le_of_lt hi)]
    exact r.output

theorem MacCode.iterate (code : MacCode entry body back exit base cost adjust mac source)
    (ip : x.pc = entry) (ptr : x.regs[14] = Tx.atByte offset)
    (ax : x.regs[0] = base) (dx : x.regs[2] = 0) (src : source x.ram)
    (fit : offset+12 ≤ 280) (hi : i ≤ 6) :
    GuardCert ((cost+31)*i) x (MacPrefix entry exit base offset i adjust mac x) := by
  induction i with
  | zero =>
    exact .done ⟨ip,dx,ptr,by simp,KeepsRegs.refl _ _,Output.nil (by omega) _⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    refine (ih (by omega)).bind fun y h => ?_
    have pc : y.pc = entry := h.ip.trans (ite_eq_right (by omega))
    have baseEq := (h.keep 0 (by decide) (by decide)).trans ax
    have next := code.step pc baseEq h.dx hi (code.stable src h.output) h.ptr (by omega)
    exact next.weaken fun _ r => advance h hi r

theorem MacCode.run (code : MacCode entry body back exit base cost adjust mac source)
    (ip : x.pc = entry) (ptr : x.regs[14] = Tx.atByte offset)
    (ax : x.regs[0] = base) (dx : x.regs[2] = 0) (src : source x.ram)
    (fit : offset+12 ≤ 280) :
    GuardCert ((cost+31)*6) x
      (Post exit offset (hexMac mac).toUTF8.data.toList (Tx.atByte (offset+12))
        (if adjust then base - Tx.atByte (offset+10) else x.regs[15])
        [1,2,6,7,8,9,14,15] x) := by
  refine (code.iterate ip ptr ax dx src fit (Nat.le_refl 6)).weaken fun y h => ?_
  have out := h.output
  rw [partialMac,List.take_of_length_le (by exact Nat.le_refl 6),← mac_bytes] at out
  refine ⟨h.ip,h.ptr,?_,h.keep,out.frame,out.buffer⟩
  rw [h.count]
  cases adjust <;> rfl

end Kernel.Proofs.Direct.Console.Hex
