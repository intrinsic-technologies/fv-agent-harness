import Kernel.Proofs.PortCodecHexMacSites
import Kernel.Proofs.PortCodecHexExtract

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {online : Bool} {mac : MacAddr} {j : Nat}

def MacSource (online : Bool) (mac : MacAddr) (m : Ram) : Prop :=
  online = true → ∀ j, j < 6 → peek m (0x62a9c6+bump j) = some (baByte mac.toBytes j)

private def loaded (pc : Addr) (x : View) (b : UInt8) : View :=
  ⟨pc,Vector.set x.regs 6 (b.toBitVec.setWidth 64),x.flags,x.ram⟩

private theorem rom {pc next base : Addr} {am : AddrMode}
    (site : Site pc (Form.rom8 6 am)) (ip : x.pc = pc)
    (endpc : pc+BitVec.ofNat 64 (3+am.tail.length) = next)
    (ea : x.ea am (3+am.tail.length) = base+bump j)
    (inside : Inside fixedRO base 6) (hj : j < 6)
    (image : ∀ i : Fin 6, fixedAt (base + bump i.val) = baByte mac.toBytes i.val) :
    GuardCert 1 x (fun y => y = loaded next x (baByte mac.toBytes j)) := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ => .done ?_)
  · change Inside fixedRO (x.ea am (3+am.tail.length)) 1
    rw [ea]
    exact inside.sub j 1 hj
  · change loaded (x.pc+BitVec.ofNat 64 (3+am.tail.length)) x
      (fixedAt (x.ea am (3+am.tail.length))) = _
    rw [ea,ip,endpc]
    exact congrArg (loaded next x) (image ⟨j,hj⟩)

private theorem firstLoad (ip : x.pc = 0x20a1c0)
    (ax : x.regs[0] = if online then 0x62a9c6 else 0x20c3c6)
    (dx : x.regs[2] = bump j) (hj : j < 6) (src : MacSource online mac x.ram) :
    GuardCert 1 x (fun y =>
      y = loaded 0x20a1c4 x (baByte (if online then mac else zeroMac).toBytes j)) := by
  have addr : x.ea (.sib 0 (some 2) 0 .none) 4 =
      (if online then 0x62a9c6 else 0x20c3c6) + bump j := by
    change x.regs[0] + (x.regs[2] <<< (0 : Nat)) + 0#64 = _
    rw [ax,dx,BitVec.add_zero]
    simp
  cases online
  · refine rom (base := 0x20c3c6) (mac := zeroMac) ip20a1c0.offline ip rfl addr ?_ hj ?_
    · simp [Inside,fixedRO,inRO,Kernel.Spec.Guarantees.configurable,Kernel.Spec.Guarantees.filterOffset]
      intros; omega
    · simp only [fixedAt]
      decide +kernel
  · change x.ea (.sib 0 (some 2) 0 .none) 4 = 0x62a9c6 + bump j at addr
    have value : memLoad x.ram (0x62a9c6+bump j) 8 = (baByte mac.toBytes j).toBitVec := by
      rw [memLoad_8]
      change ((peek x.ram (0x62a9c6+bump j)).getD 0).toBitVec = _
      rw [src rfl j hj]
      rfl
    refine .issue ip20a1c0.online ip ?_ (fun _ => .nil) (fun _ => .done ?_)
    · change Inside Inputs (x.ea (.sib 0 (some 2) 0 .none) 4) 1
      rw [addr]
      exact (show Inside Inputs 0x62a9c6 6 by direct_guard []).sub j 1 hj
    · change (⟨x.pc+4,Vector.set x.regs 6
        ((memLoad x.ram (x.ea (.sib 0 (some 2) 0 .none) 4) 8).setWidth 64),x.flags,x.ram⟩ : View) = _
      rw [addr,value,ip]
      rfl

def RouterSource (mac : MacAddr) (m : Ram) : Prop :=
  ∀ j, j < 6 → peek m (0x20c3c0+bump j) = some (baByte mac.toBytes j)

private theorem routerLoad (ip : x.pc = 0x20a270) (dx : x.regs[2] = bump j) (hj : j < 6)
    (src : RouterSource mac x.ram) :
    GuardCert 1 x (fun y => y = loaded 0x20a277 x (baByte mac.toBytes j)) := by
  have addr : x.ea (.base 2 (.d32 0x20c3c0)) 7 = 0x20c3c0 + bump j := by
    change x.regs[2]+0x20c3c0 = _
    rw [dx,BitVec.add_comm]
  have value : memLoad x.ram (0x20c3c0+bump j) 8 = (baByte mac.toBytes j).toBitVec := by
    rw [memLoad_8]
    change ((peek x.ram (0x20c3c0+bump j)).getD 0).toBitVec = _
    rw [src j hj]
    rfl
  refine .issue ip20a270.load ip ?_ (fun _ => .nil) (fun _ => .done ?_)
  · change Inside Inputs (x.ea (.base 2 (.d32 0x20c3c0)) 7) 1
    rw [addr]
    exact (show Inside Inputs 0x20c3c0 6 by direct_guard []).sub j 1 hj
  · change (⟨x.pc+7,Vector.set x.regs 6
      ((memLoad x.ram (x.ea (.base 2 (.d32 0x20c3c0)) 7) 8).setWidth 64),x.flags,x.ram⟩ : View) = _
    rw [addr,value,ip]
    rfl

structure Prepared (pc : Addr) (b : UInt8) (count : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  value : (y.regs[6].setWidth 32).toNat = b.toNat
  cx : y.regs[1] = 4
  count : y.regs[15] = count
  keep : KeepsRegs [1,6,15] x.regs y.regs
  ram : y.ram = x.ram

private theorem byteValue (b : UInt8) :
    ((b.toBitVec.setWidth 64).setWidth 32).toNat = b.toNat := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)]
  rfl

theorem prepareFirst (ip : x.pc = 0x20a1c0)
    (ax : x.regs[0] = if online then 0x62a9c6 else 0x20c3c6)
    (dx : x.regs[2] = bump j) (hj : j < 6) (src : MacSource online mac x.ram) :
    GuardCert 3 x (Prepared 0x20a1d0 (baByte (if online then mac else zeroMac).toBytes j)
      x.regs[15] x) := by
  refine (firstLoad ip ax dx hj src).bind (m := 2) fun y eq => ?_
  subst y
  hex_issue ip20a1c0.count
  hex_issue ip20a1c0.nop
  let b := baByte (if online then mac else zeroMac).toBytes j
  let r := Vector.set x.regs 6 (b.toBitVec.setWidth 64)
  change GuardCert 0 ⟨0x20a1d0,r.set 1 4,x.flags,x.ram⟩ _
  refine .done ⟨rfl,?_,by simp,by simp [r],?_,rfl⟩
  · simp (disch := decide) only [r,Vector.getElem_set_self,Vector.getElem_set_ne]
    exact byteValue b
  · intro i hi keep
    simp at keep
    simp (disch := omega) only [r,Vector.getElem_set_ne]

theorem prepareSecond (ip : x.pc = 0x20a270) (dx : x.regs[2] = bump j) (hj : j < 6)
    (src : RouterSource mac x.ram) :
    GuardCert 5 x (Prepared 0x20a290 (baByte mac.toBytes j)
      (x.regs[0]-x.regs[14]) x) := by
  refine (routerLoad ip dx hj src).bind (m := 4) fun y eq => ?_
  subst y
  hex_issue ip20a270.move
  hex_issue ip20a270.sub
  hex_issue ip20a270.count
  hex_issue ip20a270.nop
  let b := baByte mac.toBytes j
  let r := Vector.set x.regs 6 (b.toBitVec.setWidth 64)
  let s := r.set 15 r[0]
  let t := s.set 15 (s[15]-s[14])
  change GuardCert 0 ⟨0x20a290,t.set 1 4,_,x.ram⟩ _
  refine .done ⟨rfl,?_,by simp,?_,?_,rfl⟩
  · simp (disch := decide) only [t,s,r,Vector.getElem_set_self,Vector.getElem_set_ne]
    exact byteValue b
  · simp (disch := decide) only [t,s,r,Vector.getElem_set_self,Vector.getElem_set_ne]
  · intro i hi keep
    simp at keep
    simp (disch := omega) only [t,s,r,Vector.getElem_set_ne]

end Kernel.Proofs.Direct.Console.Hex
