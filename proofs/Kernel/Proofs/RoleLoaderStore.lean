import Kernel.Proofs.RoleLoaderPipes
import Kernel.Proofs.DirectWide
import Kernel.Proofs.NetRunStores

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def store16 (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x66 :: 0x89 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 2
  eval x _ :=
    let k := 3+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,
      .store (x.ea am k) ((x.reg (gprNumber 0 0 r)).setWidth 16)⟩

theorem store16_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (store16 r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (store16 r am).bytes.length = k := by simp [store16,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m16_r16_step s a [0x66]
    (by simpa using scanPrefix_66) (by decide) rfl rfl rfl rfl r am hv
    (AddrContext.osz s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 16)).bus
    s.external = _
  rw [ea]; rfl

theorem store16_local (r am) : Local (store16 r am) :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

abbrev endpointStore := store16 1 (.sib 0 (some 2) 2 (.d32 0x20d518))

theorem ip20822e : Site 0x20822e endpointStore :=
  ⟨store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    store16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20824f : Site 0x20824f endpointStore :=
  ⟨store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    store16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem fd_addr (i : Fin 16) (d : Fin 32) :
    bump (912*i.val) + (bump d.val <<< 2) + 0x20d518 = fd i d := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (912*i.val) + (BitVec.ofNat 64 d.val * BitVec.ofNat 64 4) +
    BitVec.ofNat 64 0x20d518 = _
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add,addr_eq,
    addr_nat (by omega),fd_nat]
  omega

theorem fd_flags (i : Fin 16) (d : Fin 32) :
    bump (912*i.val) + (bump d.val <<< 2) + 0x20d51a = fd i d + 2 := by
  rw [← fd_addr,show (0x20d51a : Addr) = 0x20d518 + 2 by decide,← BitVec.add_assoc]

theorem fd_workspace (i : Fin 16) (d : Fin 32) : Inside Workspace (fd i d) 4 := by
  have := fd_nat i d
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem store_handle {pc : Addr} {x : View} {i : Fin 16} {d : Fin 32} {v : BitVec 16}
    (site : Site pc endpointStore) (ip : x.pc = pc)
    (slot : x.regs[0] = bump (912*i.val)) (idx : x.regs[2] = bump d.val)
    (cx : x.regs[1].setWidth 16 = v) {n : Nat} {Q : View → Prop}
    (cont : Cert n ⟨pc+8,x.regs,x.flags,memStore x.ram (fd i d) v⟩ Q) :
    Cert (n+1) x Q := by
  have addr : x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8 = fd i d := by
    change x.regs[0] + (x.regs[2] <<< 2) + 0x20d518 = _
    rw [slot,idx,fd_addr]
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Workspace (x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8) 2
    rw [addr]
    have area := fd_workspace i d
    exact ⟨by have := area.1; omega,area.2.1,fun a lo hi => area.2.2 a lo (by omega)⟩
  · change Cert n ⟨x.pc+8,x.regs,x.flags,memStore x.ram
      (x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8) (x.regs[1].setWidth 16)⟩ Q
    rw [ip,addr,cx]
    exact cont

end Kernel.Proofs.Direct.RoleLoader
