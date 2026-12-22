import Kernel.Proofs.UserCopyRunBulk
import Kernel.Proofs.UserCopyRunSlotSites

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def loopPC (wr : Bool) : Addr := if wr then 0x205c25 else 0x2059f5
def lookupPC (wr : Bool) : Addr := if wr then 0x205c2a else 0x2059fa

structure Cursors (s dst src len : Addr) (y : View) : Prop where
  sp : y.regs[4] = s
  bp : y.regs[5] = s+64
  bx : y.regs[3] = len
  srcReg : y.regs[14] = src
  dstReg : y.regs[15] = dst

def init (s proc : Addr) (m : Ram) :=
  memStore (memStore m (s+12) (KernelObjects.Proc.slotOf proc)) (s+16) 0#64

structure Setup (wr : Bool) (s : Addr) (x y z : View) : Prop extends
    Cursors s x.regs[6] x.regs[2] x.regs[1] z where
  pc : z.pc = loopPC wr
  mem : z.ram = init s x.regs[7] y.ram

variable {s ret dst src len : Addr} {x y z : View} {wr : Bool}

theorem setup (stack : Inside Workspace s 80) (pc : y.pc = setupPC wr)
    (c : CoreRegs s x y) : Cert 8 y (Setup wr s x y) := by
  have a : Inside Workspace (s+12) 4 := stack.sub 12 4 (by decide)
  have b : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have ix : y.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [c.bp]; simp [BitVec.add_assoc]
  have rc : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [c.bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  cases wr
  case' false =>
    copy_from_setup [ix,rc,c.proc,UserMap.sub64,Form.sub_value,UserMap.imul32Imm32,Form.mul_value]
  case' true =>
    copy_to_setup [ix,rc,c.proc,UserMap.sub64,Form.sub_value,UserMap.imul32Imm32,Form.mul_value]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals simp [c.sp,c.bp,c.bx,c.src,c.dst,init,KernelObjects.Proc.slotOf,Form.xor_self,BitVec.add_assoc]

structure Tested (wr : Bool) (s dst src len : Addr) (x y : View) : Prop extends
    Cursors s dst src len y where
  pc : y.pc = if len = 0 then exitPC wr else lookupPC wr
  mem : y.ram = x.ram

theorem test (pc : y.pc = loopPC wr) (c : Cursors s dst src len y) :
    Cert 2 y (Tested wr s dst src len y) := by
  have eq (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc pc
  cases wr
  case' false => copy_from_head [c.bx]
  case' true => copy_to_head [c.bx]
  all_goals
    apply Cert.done
    refine ⟨⟨c.sp,c.bp,c.bx,c.srcReg,c.dstReg⟩,?_,rfl⟩
    simp [eq,exitPC,lookupPC]

theorem init_frame {P : Addr → Prop} {m n : Ram} {proc : Addr}
    (stack : Inside Workspace s 80) (hf : Frame P m n)
    (sep : ∀ p, P p → ¬ Window (s+12).toNat 12 p) :
    Frame P m (init s proc n) := by
  have b := stack.1
  have o1 : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have o2 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  unfold init
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ hf (by omega) ?_) (by omega) ?_
  all_goals
    intro p hp lo hi
    exact sep p hp ⟨by omega,by omega⟩

theorem init_slot {m : Ram} {i : Fin 16} (stack : Inside Workspace s 80) :
    memLoad (init s (Transport.proc .pinned i) m) (s+12) 32 = BitVec.ofNat 32 i.val := by
  have b := stack.1
  have o1 : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have o2 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  unfold init
  rw [read_past _ _ _ _ _ (by unfold Separate; omega), read_back _ _ _ (by decide) (by decide),
    ProcRecovery.slotOf_proc]

theorem zero (h : Caller wr s ret x) (empty : x.regs[1] = 0) :
    Cert 32 x (fun z => z.pc = ret ∧ z.regs[4] = s+80 ∧ z.regs[0] = 0 ∧
      z.regs[3] = x.regs[3] ∧ z.regs[5] = x.regs[5] ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] ∧ z.regs[14] = x.regs[14] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window s.toNat 72 p) x.ram z.ram) := by
  have b := h.stack.1
  have o1 : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have o2 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine Cert.bind (m := 19) (enter h) ?_
  intro u e
  refine Cert.bind (m := 11) (setup h.stack (e.pc.trans (ite_eq_left empty)) e.toCoreRegs) ?_
  intro v r
  refine Cert.bind (m := 9) (test r.pc r.toCursors) ?_
  intro y t
  have pc := t.pc.trans (ite_eq_left empty)
  have get : memLoad y.ram (s+16) 64 = 0 := by
    rw [t.mem,r.mem,init,word64_at]; rfl
  have words : Words (s+24) ret x y.ram := by
    rw [t.mem,r.mem,e.mem]
    apply h.words.frame h.upper
    apply init_frame h.stack (Frame.refl _)
    intro p hp
    unfold Window at *
    omega
  refine (finish h pc t.sp t.bp get words).weaken ?_
  intro z a
  refine ⟨a.pc,a.sp,a.result,a.bx,a.bp,a.r12,a.r13,a.r14,a.r15,?_⟩
  rw [a.mem,t.mem,r.mem,e.mem]
  refine init_frame h.stack ((saved_frame h.upper x).mono ?_) ?_
  all_goals
    intro p hp
    unfold Window at *
    omega

end Kernel.Proofs.Direct.UserCopy.Bulk
