import Kernel.Proofs.UserCopyRunUAccess
import Kernel.Proofs.UserCopyRunCheckCall
import Kernel.Proofs.UserCopyRunSetup

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va len s ret : Addr) (x : View) : Prop
    extends Caller wr s ret x where
  procArg : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  start : user wr x = va
  size : x.regs[1] = len
  data : UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x123fff8

def scratch (s : Addr) := Window (s-16).toNat 88

structure Preflight (wr : Bool) (s ret v : Addr) (x y : View) : Prop extends CoreRegs s x y where
  pc : y.pc = if v = 0 then setupPC wr else exitPC wr
  code : memLoad y.ram (s+16) 64 = Leaf.fault
  words : Words (s+24) ret x y.ram
  frame : Frame (fun p => ¬ scratch s p) x.ram y.ram

variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret v : Addr} {x y z u : View}

theorem Request.lower (h : Request m wr i va len s ret x) :
    (s-16).toNat+16 = s.toNat ∧ (s-8).toNat+8 = s.toNat := by
  have lo := h.lo
  constructor <;> rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] <;>
    simp <;> omega

theorem Request.area (h : Request m wr i va len s ret x) :
    Inside Workspace (s-16) 16 := by
  have := h.lower.1
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega,fun p a b => by unfold Workspace; omega⟩

theorem shift : s-16+8 = s-8 := by bv_kernel

theorem Request.callArea (h : Request m wr i va len s ret x) :
    Inside Workspace (s-8) 8 := by
  rw [← shift]
  exact h.area.sub 8 8 (by decide)

theorem Called.frame (h : Request m wr i va len s ret x) (a : Called wr i s x y) :
    Frame (fun p => ¬ Window (s-8).toNat 8 p) (fault s x) y.ram := by
  rw [a.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by have := h.callArea.1; omega)
    fun _ hp l u => hp ⟨l,u⟩

theorem Called.scratchFrame (h : Request m wr i va len s ret x) (a : Called wr i s x y) :
    Frame (fun p => ¬ scratch s p) x.ram y.ram := by
  have sub := h.lower
  refine ((fault_frame h.toCaller).mono ?_).trans ((a.frame h).mono ?_)
  all_goals
    intro p hp
    unfold scratch Window at hp
    unfold Window
    omega

theorem Request.leaf (h : Request m wr i va len s ret x) (a : Called wr i s x y) :
    Leaf.Request m wr i va (va + len) (s-16) (resumePC wr) y := by
  have sub := h.lower.1
  have lo := h.lo
  have hi := h.hi
  refine ⟨⟨a.pc,a.sp.trans shift.symm,h.area,by rw [shift]; exact a.fetch,
    by cases wr <;> decide⟩,a.index,a.va.trans h.start,?_,?_,?_,?_,by omega,by omega⟩
  · rw [a.upper,h.start,h.size]
  · rw [Leaf.mode,a.mode]; cases wr <;> decide
  · refine h.data.frame ((a.scratchFrame h).mono ?_)
    intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold scratch Window
    omega
  · refine h.frame.trans ((a.scratchFrame h).mono ?_)
    intro p hp
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold scratch Window
    omega

theorem Checked.returned (h : Request m wr i va len s ret x) (a : Called wr i s x y)
    (r : Access.Post (s-16) (resumePC wr) v y z) (c : Checked wr s v x z u) :
    Preflight wr s ret v x u := by
  have sub := h.lower
  have bound := h.hi
  have o16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have o24 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  have fr : Frame (fun p => s.toNat ≤ p.toNat) (fault s x) z.ram := by
    refine ((a.frame h).mono ?_).trans (r.frame.mono ?_)
    all_goals intro p hp; unfold Window; omega
  refine ⟨c.toCoreRegs,c.pc,?_,?_,?_⟩
  · rw [c.mem,fr.load (n := 64) ?_,fault,word64_at]; rfl
    have area := h.stack.sub 16 8 (by decide)
    exact ⟨area.1,area.2.1,fun p l _ => by change (s+16).toNat ≤ p.toNat at l; omega⟩
  · rw [c.mem]
    refine (fault_words h.toCaller).frame h.toCaller.upper (fr.mono ?_)
    intro p hp
    unfold Window at hp
    omega
  · rw [c.mem]
    refine (a.scratchFrame h).trans (r.frame.mono ?_)
    intro p hp
    unfold scratch Window at hp
    unfold Window
    omega

theorem preflight (m : Ram) (wr : Bool) (i : Fin 16) (ne : len ≠ 0)
    (fit : va.toNat + len.toNat < 2^64) :
    ∃ n, ∀ {s ret x}, Request m wr i va len s ret x →
      Cert n x (Preflight wr s ret (Leaf.result m wr i va (va+len)) x) := by
  obtain ⟨n,check⟩ := Leaf.check_leaves m wr i (Access.nonempty ne fit)
  refine ⟨13 + (4 + (10 + (n + 3))),?_⟩
  intro s ret x h
  refine (enter h.toCaller).bind ?_
  intro y e
  refine (add h.stack e (by rw [h.size]; exact ne)).bind ?_
  intro z a
  refine (checkCall a h.procArg (by rw [h.start,h.size]; exact fit) h.callArea).bind ?_
  intro u c
  refine (check (h.leaf c)).bind ?_
  intro t r
  exact (checkResult c r).weaken fun _ q => q.returned h c r

end Kernel.Proofs.Direct.UserCopy.Bulk
