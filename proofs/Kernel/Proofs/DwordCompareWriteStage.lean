import Kernel.Proofs.DwordCompareWriteBuffer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {a s ptr ret v : Addr} {x y z u : View}
  {path : Bool} {n : Nat}

structure Carried (x : View) (a ret : Addr) (y : View) : Prop where
  sp : y.regs[4] = a
  saved : Saved x.regs a ret y.ram
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r15 : y.regs[15] = x.regs[15]
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

structure ABI (x : View) (a ret v : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = a+32
  ax : z.regs[0] = v
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  present : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome

omit [Kernel.Proofs.NetworkConfig] in
theorem Returned.abi (h : Returned x a ret v z) : ABI x a ret v z :=
  ⟨h.pc,h.sp,h.ax,h.keep 3 (by decide) (by decide),h.keep 5 (by decide) (by decide),
    h.keep 12 (by decide) (by decide),h.keep 13 (by decide) (by decide),
    h.keep 14 (by decide) (by decide),h.keep 15 (by decide) (by decide),h.present⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Carried.finish (h : Carried x a ret y) (call : Caller i a ret x)
    (pc : y.pc = 0x2028b9) (value : y.regs[0] = v) :
    Cert 4 y (fun z => ABI x a ret v z ∧ z.ram = y.ram) := by
  refine (exit pc h.sp call.area call.target h.saved).weaken ?_
  intro z r
  exact ⟨⟨r.pc,r.sp,r.value.trans value,r.bx,r.bp,(r.keep 12 (by decide) (by decide)).trans h.r12,
    (r.keep 13 (by decide) (by decide)).trans h.r13,r.r14,(r.keep 15 (by decide) (by decide)).trans h.r15,
    by rw [r.ram]; exact h.present⟩,r.ram⟩

def spill (s : Addr) := Window (s-16).toNat 120
def buffered (x : View) (s : Addr) (p : Addr) :=
  ¬ spill s p ∧ ¬ Window kbuf.toNat (count x.regs[1]) p

omit [Kernel.Proofs.NetworkConfig] in
theorem CopyArea.meta (h : CopyArea s) (x : View) {p : Addr} (low : belowBuffer p) :
    buffered x s p := by
  have := h.lo
  have := h.lower
  unfold belowBuffer at low
  have base : kbuf.toNat = 0x629980 := rfl
  unfold buffered spill Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Input.saved (h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y)
    (copy : Direct.UserCopy.Bulk.Result false i x.regs[2] kbuf (size x) s (copyRet path)
      (atCopy path s y) z) : Saved x.regs (s+80) ret z.ram := by
  apply r.held.saved.frame h.call.area
  have top := h.area.top
  have lo := h.area.lo
  have sub := h.area.lower
  have base : kbuf.toNat = 0x629980 := rfl
  have := sizeBound x
  refine ((callFrame path y h.area).mono ?_).trans (copy.frame.mono ?_)
  · intro p hp
    unfold Window at *
    omega
  intro p hp
  change ¬ Window (s-16).toNat 88 p ∧ ¬ Window kbuf.toNat (size x).toNat p
  unfold Window at *
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Input.carry (h : Input i s ret x) (r : Ready x (s+80) ret ptr (copySite path) y)
    (copy : Direct.UserCopy.Bulk.Result false i x.regs[2] kbuf (size x) s (copyRet path)
      (atCopy path s y) z)
    (present : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome)
    (check : CopyChecked path z u) : Carried x (s+80) ret u := by
  refine ⟨(check.keep 4 (by decide) (by decide)).trans copy.sp,
    by rw [check.ram]; exact h.saved r copy,?_,?_,?_,by rw [check.ram]; exact present⟩
  · rw [check.keep 12 (by decide) (by decide),copy.r12]
    simpa [atCopy] using r.held.keep 12 (by decide) (by decide)
  · rw [check.keep 13 (by decide) (by decide),copy.r13]
    simpa [atCopy] using r.held.keep 13 (by decide) (by decide)
  · rw [check.keep 15 (by decide) (by decide),copy.r15]
    simpa [atCopy] using r.held.keep 15 (by decide) (by decide)

structure Staged (x : View) (i : Fin 16) (s ret ptr : Addr) (path : Bool) (u : View) : Prop where
  pc : u.pc = copied path
  held : Carried x (s+80) ret u
  ptr : u.regs[14] = ptr
  bx : u.regs[3] = size x
  frame : Frame (buffered x s) x.ram u.ram
  bytes : Direct.UserCopy.Bulk.Bytes false x.ram u.ram i x.regs[2] kbuf (count x.regs[1])

structure Faulted (x : View) (s ret : Addr) (u : View) : Prop where
  out : ABI x (s+80) ret fault u
  frame : Frame (fun p => ¬ spill s p) x.ram u.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem BufferPost.fail (post : BufferPost x i s ret ptr path z) (h : Input i s ret x)
    (bad : result x i ≠ 0) : Cert 8 z (Faulted x s ret) := by
  obtain ⟨y,r,copy,present⟩ := post
  have eq : z.regs[0] = result x i :=
    copy.result.trans (Direct.UserCopy.Access.result_frame (h.request r).frame _ _ _)
  have nz := mt (eq.symm.trans ·) bad
  refine (copyCheck copy.pc).bind (m := 4) ?_
  intro u check
  have held := h.carry r copy present check
  refine (held.finish h.call (check.pc.trans (ite_eq_right nz)) check.ax).weaken ?_
  rintro v ⟨out,ram⟩
  refine ⟨out,?_⟩
  rw [ram,check.ram]
  have := h.area.lower
  refine ((h.frame r).mono ?_).trans ((copy.unchanged (.inr nz)).mono ?_)
  · intro p hp
    unfold spill Window at hp
    unfold Window
    omega
  intro p hp
  unfold spill Window at hp
  unfold Direct.UserCopy.Bulk.scratch Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem BufferPost.good (post : BufferPost x i s ret ptr path z) (h : Input i s ret x)
    (ok : result x i = 0) : Cert 4 z (Staged x i s ret ptr path) := by
  obtain ⟨y,r,copy,present⟩ := post
  have eq : z.regs[0] = result x i :=
    copy.result.trans (Direct.UserCopy.Access.result_frame (h.request r).frame _ _ _)
  have zero := eq.trans ok
  refine (copyCheck copy.pc).weaken ?_
  intro u check
  refine ⟨check.pc.trans (ite_eq_left zero),h.carry r copy present check,?_,?_,?_,?_⟩
  · rw [check.keep 14 (by decide) (by decide),copy.r14]
    simpa [atCopy] using r.ptr
  · rw [check.keep 3 (by decide) (by decide),copy.bx]
    simpa [atCopy,size] using r.bx
  · rw [check.ram]
    have := h.area.lower
    refine ((h.frame r).mono ?_).trans (copy.frame.mono ?_)
    · intro p hp
      unfold buffered spill Window at hp
      unfold Window
      omega
    intro p hp
    change ¬ Window (s-16).toNat 88 p ∧ ¬ Window kbuf.toNat (size x).toNat p
    rw [size,countNat]
    unfold buffered spill Window at hp
    unfold Window
    omega
  rw [check.ram]
  exact h.bytes (z := z) r (copy.bytes zero)

def Run (w : InitialWorld) (x : View) (Q : View → Prop) : Prop :=
  ∃ cost, ∀ {J}, Direct.HighCert.Protects w J →
    HighCert.Guarded w (fun _ => False) J cost x Q

omit [Kernel.Proofs.NetworkConfig] in
theorem stage (hw : valid w) (h : Input i s ret x)
    (start : Cert n x (Ready x (s+80) ret ptr (copySite path))) :
    (result x i ≠ 0 ∧ Run w x (Faulted x s ret)) ∨
    (result x i = 0 ∧ Run w x (Staged x i s ret ptr path)) := by
  obtain ⟨m,run⟩ := buffer hw h start
  by_cases ok : result x i = 0
  · exact .inr ⟨ok,m+4,fun safe => (run safe).bind fun _ post => .ofDirect (post.good h ok)⟩
  exact .inl ⟨ok,m+8,fun safe => (run safe).bind fun _ post => .ofDirect (post.fail h ok)⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
