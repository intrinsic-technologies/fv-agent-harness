import Kernel.Proofs.UserCopyRunPreflight

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Post (dest : Addr → Prop) (s ret v : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+80
  result : y.regs[0] = v
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  frame : Frame (fun p => ¬ scratch s p ∧ ¬ dest p) x.ram y.ram

structure Ready (wr : Bool) (i : Fin 16) (s ret : Addr) (x y : View) : Prop extends
    Cursors s x.regs[6] x.regs[2] x.regs[1] y where
  pc : y.pc = loopPC wr
  slot : memLoad y.ram (s+12) 32 = BitVec.ofNat 32 i.val
  code : memLoad y.ram (s+16) 64 = 0
  words : Words (s+24) ret x y.ram
  frame : Frame (fun p => ¬ scratch s p) x.ram y.ram

variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret v : Addr} {x y z : View}

theorem Back.post {dest : Addr → Prop} (b : Back s ret v x y z)
    (f : Frame (fun p => ¬ scratch s p ∧ ¬ dest p) x.ram y.ram) :
    Post dest s ret v x z :=
  ⟨b.pc,b.sp,b.result,b.bx,b.bp,b.r12,b.r13,b.r14,b.r15,b.mem.symm ▸ f⟩

theorem Request.extend (h : Request m wr i va len s ret x)
    (f : Frame (fun p => ¬ Window s.toNat 72 p) x.ram y.ram) :
    Frame (fun p => ¬ scratch s p ∧ ¬ False) x.ram y.ram := by
  have lo := h.lower.1
  refine f.mono ?_
  intro p hp
  unfold scratch Window at hp
  unfold Window
  omega

theorem Preflight.reject (h : Caller wr s ret x) (p : Preflight wr s ret v x y)
    (bad : v ≠ 0) : Cert 9 y (Post (fun _ => False) s ret Leaf.fault x) := by
  refine (finish h (p.pc.trans (ite_eq_right bad)) p.sp p.bp p.code p.words).weaken ?_
  exact fun _ b => b.post (p.frame.mono fun _ q => q.1)

theorem Preflight.start (h : Request m wr i va len s ret x) (p : Preflight wr s ret 0 x y) :
    Cert 8 y (Ready wr i s ret x) := by
  have sub := h.lower.1
  have hi := h.hi
  have off : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have endpt : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine (setup h.stack (p.pc.trans (ite_eq_left rfl)) p.toCoreRegs).weaken ?_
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

theorem rejected (bad : Access.result m wr i va len ≠ 0) :
    ∃ n, ∀ {s ret x}, Request m wr i va len s ret x →
      Cert n x (Post (fun _ => False) s ret Leaf.fault x) := by
  by_cases ne : len = 0
  · exact (bad (by rw [Access.result,ite_eq_left ne])).elim
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · refine ⟨26,?_⟩
    intro s ret x h
    refine (overflow h.toCaller (by rw [h.start,h.size]; exact wrap)).weaken ?_
    rintro z ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,fr⟩
    exact ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,h.extend fr⟩
  rw [Access.result,ite_eq_right ne,ite_eq_right wrap] at bad
  obtain ⟨n,run⟩ := preflight m wr i ne (Nat.lt_of_not_ge wrap)
  refine ⟨n+9,?_⟩
  intro s ret x h
  exact (run h).bind fun _ p => p.reject h.toCaller bad

theorem empty (ne : len = 0) (h : Request m wr i va len s ret x) :
    Cert 32 x (Post (fun _ => False) s ret 0 x) := by
  refine (zero h.toCaller (h.size.trans ne)).weaken ?_
  rintro z ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,fr⟩
  exact ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,h.extend fr⟩

theorem accepted (ne : len ≠ 0) (good : Access.result m wr i va len = 0) :
    va.toNat + len.toNat < 2^64 ∧ Leaf.Allowed m wr i va (va+len) ∧
      ∃ n, ∀ {s ret x}, Request m wr i va len s ret x → Cert n x (Ready wr i s ret x) := by
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [Access.result,ite_eq_right ne,ite_eq_left wrap] at good
    exact ((show Leaf.fault ≠ 0 by decide) good).elim
  rw [Access.result,ite_eq_right ne,ite_eq_right wrap] at good
  have fit := Nat.lt_of_not_ge wrap
  obtain ⟨n,run⟩ := preflight m wr i ne fit
  refine ⟨fit,?_,n+8,?_⟩
  · apply Classical.byContradiction; intro bad
    rw [Leaf.result_eq m wr i (Access.nonempty ne fit),ite_eq_right bad] at good
    exact (show Leaf.fault ≠ 0 by decide) good
  intro s ret x h
  refine (run h).bind ?_
  intro y p
  rw [good] at p
  exact p.start h

end Kernel.Proofs.Direct.UserCopy.Bulk
