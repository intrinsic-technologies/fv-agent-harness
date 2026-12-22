import Kernel.Proofs.UserCopyRunBulkSites
import Kernel.Proofs.UserCopyRunStack

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

def kind (wr : Bool) := if wr then Kind.toUser else Kind.fromUser
def user (wr : Bool) (x : View) := if wr then x.regs[6] else x.regs[2]
def countPC (wr : Bool) : Addr := if wr then 0x205baf else 0x20598f
def checkPC (wr : Bool) : Addr := if wr then 0x205bc3 else 0x2059a3
def setupPC (wr : Bool) : Addr := if wr then 0x205bf6 else 0x2059d3
def exitPC (wr : Bool) : Addr := if wr then 0x205c8f else 0x205a5f

structure Caller (wr : Bool) (s ret : Addr) (x : View) : Prop where
  pc : x.pc = (kind wr).entry
  sp : x.regs[4] = s+72
  stack : Inside Workspace s 80
  fetch : memLoad x.ram (s+72) 64 = ret
  target : ret.toNat < 2^30

structure CoreRegs (s : Addr) (x y : View) : Prop where
  sp : y.regs[4] = s
  bp : y.regs[5] = s+64
  proc : y.regs[7] = x.regs[7]
  bx : y.regs[3] = x.regs[1]
  src : y.regs[14] = x.regs[2]
  dst : y.regs[15] = x.regs[6]

structure Entry (wr : Bool) (s : Addr) (x y : View) : Prop extends CoreRegs s x y where
  pc : y.pc = if x.regs[1] = 0 then setupPC wr else countPC wr
  mem : y.ram = saved (s+24) x

def fault (s : Addr) (x : View) :=
  memStore (saved (s+24) x) (s+16) 0xfffffffffffffff2#64

structure Added (wr : Bool) (s : Addr) (x y : View) : Prop extends CoreRegs s x y where
  pc : y.pc = if 2^64 ≤ (user wr x).toNat + x.regs[1].toNat then exitPC wr else checkPC wr
  upper : y.regs[2] = user wr x + x.regs[1]
  mem : y.ram = fault s x

variable {s ret : Addr} {x y z : View} {wr : Bool}

theorem Caller.upper (h : Caller wr s ret x) : Inside Workspace (s+24) 56 :=
  h.stack.sub 24 56 (by decide)

theorem Caller.words (h : Caller wr s ret x) : Words (s+24) ret x (saved (s+24) x) := by
  apply saved_words h.upper
  simpa [BitVec.add_assoc] using h.fetch

theorem header (p : Pushed (kind wr).entry (s+24) x y) : Cert 6 y (Entry wr s x) := by
  have base : y.regs[5] = s+64 := by simpa [BitVec.add_assoc] using p.bp
  have c := p.regs 1 (by decide) (by decide)
  have a := p.regs 7 (by decide) (by decide)
  have b := p.regs 6 (by decide) (by decide)
  have d := p.regs 2 (by decide) (by decide)
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc p.pc
  cases wr
  case' false => from_start [p.sp,c,BitVec.add_sub_cancel]
  case' true => to_start [p.sp,c,BitVec.add_sub_cancel]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,p.mem⟩
    all_goals simp [base,a,b,d,test,setupPC,countPC]

theorem enter (h : Caller wr s ret x) : Cert 13 x (Entry wr s x) := by
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  exact (save (kind wr) h.pc sp h.upper).bind fun _ p => header p

theorem carry (a b : Addr) :
    condHolds 2#4 (addSpec a b).2 = decide (2^64 ≤ a.toNat+b.toNat) := by
  change decide ((a+b).toNat ≠ a.toNat+b.toNat) = _
  by_cases fit : a.toNat + b.toNat < 2^64
  · simp [BitVec.toNat_add,Nat.mod_eq_of_lt fit,Nat.not_le.mpr fit]
  · have ne : (a+b).toNat ≠ a.toNat+b.toNat := by have := (a+b).isLt; omega
    rw [decide_eq_true ne,decide_eq_true (Nat.le_of_not_gt fit)]

theorem add (stack : Inside Workspace s 80) (e : Entry wr s x y) (ne : x.regs[1] ≠ 0) :
    Cert 4 y (Added wr s x) := by
  have area : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have pc := e.pc.trans (ite_eq_right ne)
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [e.bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  cases wr
  case' false => from_range [dest,e.src,e.bx]
  case' true => to_range [dest,e.dst,e.bx]
  all_goals
    apply Cert.done
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    all_goals simp [e.sp,e.bp,e.proc,e.bx,e.src,e.dst,carry,user,exitPC,checkPC,e.mem,fault]

structure Back (s ret v : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+80
  result : z.regs[0] = v
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  mem : z.ram = y.ram

theorem finish {v : Addr} (h : Caller wr s ret x) (pc : y.pc = exitPC wr)
    (sp : y.regs[4] = s) (bp : y.regs[5] = s+64) (get : memLoad y.ram (s+16) 64 = v)
    (w : Words (s+24) ret x y.ram) : Cert 9 y (Back s ret v x y) := by
  have area : Inside Inputs (s+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => .inl
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  cases wr
  case' false =>
    from_end [sp,dest,get]
    refine Cert.weaken (restore .fromUser rfl ?_ h.upper h.target w) ?_
    · simp [Form.add_value,sp]
  case' true =>
    to_end [sp,dest,get]
    refine Cert.weaken (restore .toUser rfl ?_ h.upper h.target w) ?_
    · simp [Form.add_value,sp]
  all_goals
    intro t r
    refine ⟨r.pc,?_,?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.mem⟩
    · simpa [BitVec.add_assoc] using r.sp
    · rw [r.regs 0 (by decide) (by decide)]
      simpa using get

theorem fault_words (h : Caller wr s ret x) : Words (s+24) ret x (fault s x) := by
  have b := h.stack.1
  have add16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have add24 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  apply h.words.frame h.upper
  unfold fault
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem fault_frame (h : Caller wr s ret x) :
    Frame (fun p => ¬ Window s.toNat 72 p) x.ram (fault s x) := by
  have b := h.stack.1
  have add16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have add24 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  unfold fault
  refine Frame.afterWrite _ _ _ ((saved_frame h.upper x).mono ?_) (by omega) ?_
  · intro p hp
    unfold Window at *
    omega
  · intro p hp lo hi
    unfold Window at hp
    omega

theorem overflow (h : Caller wr s ret x)
    (wrap : 2^64 ≤ (user wr x).toNat + x.regs[1].toNat) :
    Cert 26 x (fun z => z.pc = ret ∧ z.regs[4] = s+80 ∧ z.regs[0] = 0xfffffffffffffff2 ∧
      z.regs[3] = x.regs[3] ∧ z.regs[5] = x.regs[5] ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] ∧ z.regs[14] = x.regs[14] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window s.toNat 72 p) x.ram z.ram) := by
  have ne : x.regs[1] ≠ 0 := by
    intro eq
    rw [eq] at wrap
    have := (user wr x).isLt
    simp at wrap
    omega
  refine Cert.bind (m := 13) (enter h) ?_
  intro u e
  refine Cert.bind (m := 9) (add h.stack e ne) ?_
  intro v a
  have pc := a.pc.trans (ite_eq_left wrap)
  have get : memLoad v.ram (s+16) 64 = 0xfffffffffffffff2 := by
    rw [a.mem,fault,word64_at]; rfl
  have words : Words (s+24) ret x v.ram := a.mem.symm ▸ fault_words h
  refine (finish h pc a.sp a.bp get words).weaken ?_
  intro y r
  refine ⟨r.pc,r.sp,r.result,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,?_⟩
  rw [r.mem,a.mem]
  exact fault_frame h

end Kernel.Proofs.Direct.UserCopy.Bulk
