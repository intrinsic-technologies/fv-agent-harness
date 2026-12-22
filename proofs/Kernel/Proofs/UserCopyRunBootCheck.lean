import Kernel.Proofs.UserCopyRunBootEntry

namespace Kernel.Proofs.Direct.UserCopy.Boot.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk
open NicExec (GuardCert SafeJournal)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {i : Fin 16} {va len s ret : Addr} {x y : View}

structure Indexed (s : Addr) (x y z : View) : Prop extends
    Cursors s x.regs[6] x.regs[2] x.regs[1] z where
  pc : z.pc = 0x205c0b
  mem : z.ram = memStore y.ram (s+12) (KernelObjects.Proc.slotOf x.regs[7])

theorem storeSlot (stack : Inside Workspace s 80) (pc : y.pc = setupPC true)
    (c : CoreRegs s x y) (lo : 0x1220010 ≤ s.toNat) :
    GuardCert 5 y (Indexed s x y) := by
  have a : Inside Workspace (s+12) 4 := stack.sub 12 4 (by decide)
  have ix : y.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [c.bp]; simp [BitVec.add_assoc]
  have bound := stack.1
  have ixNat : (s+12).toNat = s.toNat+12 := addr_sum s 12 (by omega)
  apply GuardCert.atPc pc
  journal_direct_step ip205bf6 with []
  journal_reg_step ip205bfb with [c.proc,UserMap.sub64,Form.sub_value]
  journal_reg_step ip205bfe with [c.proc]
  journal_reg_step ip205c02 with [UserMap.imul32Imm32,Form.mul_value]
  refine GuardCert.issue ip205c08 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_normalize
    rw [ix]; exact a
  · direct_normalize
    rw [ix]
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  direct_normalize
  apply GuardCert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [c.sp,c.bp,c.bx,c.src,c.dst,KernelObjects.Proc.slotOf,BitVec.add_assoc]

theorem clearWord {z : View} (stack : Inside Workspace s 80) (c : Indexed s x y z)
    (lo : 0x1220010 ≤ s.toNat) : GuardCert 3 z (Setup true s x y) := by
  have b : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have rc : z.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [c.bp]; simp [BitVec.add_assoc]
  have bound := stack.1
  have rcNat : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  apply GuardCert.atPc c.pc
  journal_direct_step ip205c0b with []
  refine GuardCert.issue ip205c0d rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_wide
    rw [rc]; exact b
  · direct_wide
    rw [rc]
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  direct_wide
  refine Rules.jump ip205c11 0x205c25 (by decide +kernel) (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [c.sp,c.bp,c.bx,c.srcReg,c.dstReg,init,c.mem,Form.xor_self,BitVec.add_assoc]

theorem setup (stack : Inside Workspace s 80) (pc : y.pc = setupPC true)
    (c : CoreRegs s x y) (lo : 0x1220010 ≤ s.toNat) :
    GuardCert 8 y (Setup true s x y) :=
  (storeSlot stack pc c lo).bind (m := 3) fun _ a => clearWord stack a lo

theorem preflight (m : Ram) (i : Fin 16) (ne : len ≠ 0)
    (fit : va.toNat + len.toNat < 2^64) :
    ∃ n, ∀ {s ret x}, Request m true i va len s ret x →
      GuardCert n x (Preflight true s ret (UserCopy.Leaf.result m true i va (va+len)) x) := by
  obtain ⟨n,check⟩ := Boot.Leaf.check_leaves m true i (Access.nonempty ne fit)
  refine ⟨13 + (4 + (10 + (n + 3))),?_⟩
  intro s ret x h
  refine (Boot.Bulk.enter h.toCaller h.lo).bind ?_
  intro y e
  refine (Boot.Bulk.add h.stack e (by rw [h.size]; exact ne) h.lo).bind ?_
  intro z a
  have lo : 0x62a9dc ≤ (s-8).toNat := by have := h.lower.2; have := h.lo; omega
  refine (Boot.Bulk.checkCall a h.procArg (by rw [h.start,h.size]; exact fit) h.callArea lo).bind ?_
  intro u c
  refine (check (h.leaf c)).bind ?_
  intro t r
  exact (Boot.Bulk.checkResult c r).weaken fun _ q => q.returned h c r

theorem start (h : Request m true i va len s ret x) (p : Preflight true s ret 0 x y) :
    GuardCert 8 y (UserCopy.Bulk.Ready true i s ret x) := by
  have sub := h.lower.1
  have hi := h.hi
  have off : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have endpt : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine (Boot.Bulk.setup h.stack (p.pc.trans (ite_eq_left rfl)) p.toCoreRegs h.lo).weaken ?_
  intro z q
  refine ⟨q.toCursors,q.pc,?_,?_,?_,?_⟩
  · rw [q.mem,h.procArg]
    exact init_slot h.stack
  · rw [q.mem,init,word64_at]; rfl
  · rw [q.mem]
    apply p.words.frame h.toCaller.upper
    refine init_frame h.stack (Frame.refl _) ?_
    intro a ha
    unfold Window at *
    omega
  · rw [q.mem]
    refine init_frame h.stack p.frame ?_
    intro a ha
    unfold scratch Window at ha
    unfold Window
    omega

theorem accepted (ne : len ≠ 0) (good : Access.result m true i va len = 0) :
    va.toNat + len.toNat < 2^64 ∧ UserCopy.Leaf.Allowed m true i va (va+len) ∧
      ∃ n, ∀ {s ret x}, Request m true i va len s ret x →
        GuardCert n x (UserCopy.Bulk.Ready true i s ret x) := by
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [Access.result,ite_eq_right ne,ite_eq_left wrap] at good
    exact ((show UserCopy.Leaf.fault ≠ 0 by decide) good).elim
  rw [Access.result,ite_eq_right ne,ite_eq_right wrap] at good
  have fit := Nat.lt_of_not_ge wrap
  obtain ⟨n,run⟩ := Boot.Bulk.preflight m i ne fit
  refine ⟨fit,?_,n+8,?_⟩
  · apply Classical.byContradiction; intro bad
    rw [UserCopy.Leaf.result_eq m true i (Access.nonempty ne fit),ite_eq_right bad] at good
    exact (show UserCopy.Leaf.fault ≠ 0 by decide) good
  intro s ret x h
  refine (run h).bind ?_
  intro y p
  rw [good] at p
  exact start h p

end Kernel.Proofs.Direct.UserCopy.Boot.Bulk

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.Bulk.setup
boundary_direction UserCopy.Boot.Bulk.preflight
boundary_direction UserCopy.Boot.Bulk.accepted
end Kernel.Proofs.Direct.LoaderBoundary.Direction
