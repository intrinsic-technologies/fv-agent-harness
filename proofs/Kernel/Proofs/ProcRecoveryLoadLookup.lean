import Kernel.Proofs.ProcRecoveryLoadCopyStart
import Kernel.Proofs.UserMapRunLow
import Kernel.Proofs.ProcRecoveryLoadMapLoop

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.ElfLoader UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def physical (i : Fin 16) (va : Addr) := c6iMetalLayout.slotBase i + (va-0x100000000)
def offLookup (s p : Addr) := ¬ Window (s.toNat-128) 16 p

structure LookupCall (i : Fin 16) (s done len va : Addr) (y z : View) : Prop where
  call : VaCaller i (done+va) (s-120) 0x2063c6 z
  bp : z.regs[5] = s
  proc : z.regs[12] = Transport.proc .pinned i
  cur : z.regs[3] = done+va
  left : z.regs[14] = len-done
  progress : z.regs[15] = done
  mem : z.ram = pushed s 0x2063c6 y.ram

structure Resolved (i : Fin 16) (s done len va : Addr) (y z : View) : Prop
    extends Cursor i s done z where
  pc : z.pc = 0x2063c6
  cur : z.regs[3] = done+va
  left : z.regs[14] = len-done
  pa : z.regs[0] = physical i (done+va)
  frame : Frame (offLookup s) y.ram z.ram

variable {i : Fin 16} {s src info done len va size : Addr} {x y z t u : View} {m q : Ram}
  {j : Nat}

theorem callLookup (h : Caller i s src info x) (a : Checked i s done len y z)
    (more : done.toNat < len.toNat) (read : memLoad y.ram (s-104#64) 64 = va)
    (space : Space i y.ram) : Cert 5 z (LookupCall i s done len va y) := by
  have pc : z.pc = 0x2063b3 := by rw [a.pc,ite_eq_right (Nat.not_le.mpr more)]
  have addr : s+0xffffffffffffff98#64 = s-104 := by bv_omega
  have saved := a.toBase.returnSlot
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have after := space.pushed h 0x2063c6
  apply Cert.atPc pc
  read_step ip2063b3 with [a.bp,addr,a.mem,read]
  · exact h.stackInput 104 (by decide)
  reg_step ip2063b7 with [a.progress]
  direct_step ip2063bb
  direct_step ip2063be
  direct_call ip2063c1 to 0x2056b0 return 0x2063c6
  · rw [saved]; exact h.stackArea 120 8 (by decide) (by decide)
  apply Cert.done
  refine ⟨⟨⟨?_,?_,by omega,by omega,?_,by decide,?_,?_⟩,rfl,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [saved]
  · simp [saved,word64_at]
  · simpa [pushed,saved] using after.layout
  · simpa [pushed,saved] using after.tree
  · simpa using a.proc
  · simpa using a.bp
  · simpa using a.proc
  · simp
  · simpa using a.left
  · simpa using a.progress
  · simp [pushed,saved]

theorem LookupCall.mapped (c : LookupCall i s done len va y z)
    (h : Caller i s src info x) (small : Small (done+va))
    (old : Mapped y.ram i (done+va)) : Mapped z.ram i (done+va) := by
  rw [c.mem]
  exact old.frame small ((h.pushTables _ _).mono fun p a => .inl (UserState.pages_area i p a))

theorem LookupCall.frame (c : LookupCall i s done len va y z) (h : Caller i s src info x)
    (post : Translated i (done+va) (s-120) 0x2063c6 z t) :
    Frame (offLookup s) y.ram t.ram := by
  have first : Frame (fun p => ¬ Window (s.toNat-120) 8 p) y.ram z.ram := by
    rw [c.mem]; exact h.pushFrame _ _
  have := h.low
  have off : (s-120-8#64).toNat = s.toNat-128 := by
    rw [show s-120-8#64 = s-128 by bv_omega]
    exact h.below 128 (by decide)
  refine (first.mono ?_).trans (post.frame.mono ?_)
  · intro p a b
    unfold offLookup Window at a
    unfold Window at b
    omega
  · intro p a b
    unfold offLookup Window at a
    unfold Window at b
    omega

theorem lookup (h : Caller i s src info x) (a : CopyHead i s done y)
    (more : done.toNat < len.toNat) (readLen : memLoad y.ram (s-112#64) 64 = len)
    (readVa : memLoad y.ram (s-104#64) 64 = va) (space : Space i y.ram)
    (small : Small (done+va)) (map : Mapped y.ram i (done+va)) :
    Cert 54 y (Resolved i s done len va y) := by
  refine (copyTest h a readLen).bind (m := 51) fun _ b => ?_
  refine (callLookup h b more readVa space).bind (m := 46) fun _ c => ?_
  refine (va_mapped c.call small (c.mapped h small map)).weaken ?_
  rintro t ⟨p,pa⟩
  refine ⟨⟨⟨?_,(p.regs 5 (by decide) (by decide)).trans c.bp,
    (p.regs 12 (by decide) (by decide)).trans c.proc⟩,
    (p.regs 15 (by decide) (by decide)).trans c.progress⟩,p.pc,
    (p.regs 3 (by decide) (by decide)).trans c.cur,
    (p.regs 14 (by decide) (by decide)).trans c.left,pa,c.frame h p⟩
  rw [p.sp]
  bv_omega

theorem MapExit.current (post : MapExit i s (firstPage m j) (Check.endVal m (phAt j)) q y z)
    (v : PhdrValid m (phAt j) size) (more : done.toNat < (phMemsz m (phAt j)).toNat) :
    Small (done+phVa m (phAt j)) ∧ Mapped z.ram i (done+phVa m (phAt j)) := by
  have c := copy_step v more
  obtain ⟨_,pos,_,_,lo,hi,sz⟩ := v
  obtain ⟨_,_,start,finish,_,_,_⟩ := va_page_start_bounds pos lo hi sz
  have lower : 0x100000000 ≤ (done + phVa m (phAt j)).toNat := c.lower
  have upper : (done + phVa m (phAt j)).toNat + _ ≤ 0x102000000 := c.upper
  exact ⟨⟨lower,by omega⟩,post.mapped _ (Nat.le_trans start (by rw [c.current]; omega))
    (by unfold Check.endVal; rw [finish,c.current]; omega)⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
