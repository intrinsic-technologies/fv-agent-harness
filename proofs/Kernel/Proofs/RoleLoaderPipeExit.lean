import Kernel.Proofs.RoleLoaderPipeEntry
import Kernel.Proofs.RoleLoaderPipeStore

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip20821c : Site 0x20821c (PrepCert.Form.move32X 0x44 0xe0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208224 : Site 0x208224 (PrepCert.Form.move32X 0x44 0xfa) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20823e : Site 0x20823e (PrepCert.Form.move32X 0x44 0xf0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure FDArgs (pc : Addr) (i : Fin 16) (d : Fin 32) (n : Nat) (x y : View) : Prop where
  ip : y.pc = pc
  slot : y.regs[0] = bump (912*i.val)
  file : y.regs[2] = bump d.val
  value : y.regs[1].setWidth 16 = BitVec.ofNat 16 (n+1)
  regs : KeepsRegs [0,1,2] x.regs y.regs
  mem : y.ram = x.ram

theorem pipe_stride (i : Fin 16) :
    ((bump i.val).setWidth 32).setWidth 64 * 0x390#64 = bump (912*i.val) :=
  (by decide +kernel : ∀ j : Fin 16,
    ((bump j.val).setWidth 32).setWidth 64 * 0x390#64 = bump (912*j.val)) i

theorem one_based (n : Nat) (hn : n < 8) :
    ((BitVec.ofNat 32 n + 1#32).setWidth 64).setWidth 16 = BitVec.ofNat 16 (n+1) :=
  (by decide +kernel : ∀ j : Fin 8,
    ((BitVec.ofNat 32 j.val + 1#32).setWidth 64).setWidth 16 = BitVec.ofNat 16 (j.val+1)) ⟨n,hn⟩

variable {p : Fin 4} {x y z : View}

theorem reader_args (pc : x.pc = 0x208217) (ok : x.regs[0] = 0)
    (r : PipeRegs p x) (rd : memLoad x.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val)) :
    Cert 7 x (FDArgs 0x20822e (ends p).reader (ends p).rd (2*p.val) x) := by
  have load : memLoad x.ram 0x123ff98#64 32 = BitVec.ofNat 32 (2*p.val) := rd
  apply Cert.atPc pc
  loader_pipe_test [ok]
  reg_step ip20821c with [PrepCert.Form.move32X]
  loader_pipe_rd [r.bp,load]
  reg_step ip208224 with [PrepCert.Form.move32X]
  loader_pipe_reader [r.bp,load]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simpa [r.reader] using pipe_stride (ends p).reader
  · simpa [r.rd] using pipe_cast (ends p).rd (by decide)
  · simpa using one_based (2*p.val) (by omega)
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem writer_args (pc : x.pc = 0x20823e) (r : PipeRegs p x)
    (wr : memLoad x.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1)) :
    Cert 5 x (FDArgs 0x20824f (ends p).writer (ends p).wr (2*p.val+1) x) := by
  have load : memLoad x.ram 0x123ff9c#64 32 = BitVec.ofNat 32 (2*p.val+1) := wr
  apply Cert.atPc pc
  reg_step ip20823e with [PrepCert.Form.move32X]
  loader_pipe_wr [r.bp,load]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simpa [r.writer] using pipe_stride (ends p).writer
  · simpa [r.wr] using pipe_cast (ends p).wr (by decide)
  · simpa using one_based (2*p.val+1) (by omega)
  · intro j hj free
    simp at free
    simp (disch := omega)

structure Placed (pc : Addr) (i : Fin 16) (d : Fin 32) (n : Nat) (x z : View) : Prop where
  ip : z.pc = pc+16
  regs : KeepsRegs [0,1,2] x.regs z.regs
  mem : z.ram = putFD x.ram (fd i d) n

theorem FDArgs.place {pc : Addr} {i : Fin 16} {d : Fin 32} {n : Nat}
    (a : FDArgs pc i d n x y) (handle : Site pc endpointStore) (flag : Site (pc+8) endpointFlags) :
    Cert 2 y (Placed pc i d n x) := by
  apply (store_pair handle flag a.ip a.slot a.file a.value).weaken
  intro z written
  refine ⟨written.pcOut,?_,?_⟩
  · rw [written.regs]; exact a.regs
  · rw [written.ram,a.mem]

theorem place_ends (pc : x.pc = 0x208217) (ok : x.regs[0] = 0)
    (r : PipeRegs p x) (rd : memLoad x.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val))
    (wr : memLoad x.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1)) :
    Cert 16 x (fun y => y.pc = 0x20825f ∧ y.regs[4] = x.regs[4] ∧ y.ram = installEnds x.ram p) := by
  refine (reader_args pc ok r rd).bind (m := 9) fun _ a => ?_
  refine (a.place ip20822e ip208236).bind (m := 7) fun y first => ?_
  have still : PipeRegs p y := r.kept (first.regs.mono (by simp))
  have out : memLoad y.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1) := by
    rw [first.mem]
    have := fd_nat (ends p).reader (ends p).rd
    refine ((putFD_frame _ _ (by omega)).load ?_).trans wr
    refine ⟨by decide,by decide,?_⟩
    intro q l h
    simp only [BitVec.reduceToNat] at l h
    unfold Window
    omega
  refine (writer_args first.ip still out).bind (m := 2) fun _ b => ?_
  apply (b.place ip20824f ip208257).weaken
  intro z second
  refine ⟨second.ip,(first.regs.trans second.regs) 4 (by decide) (by decide),?_⟩
  rw [second.mem,first.mem]
  rfl

theorem pipe_target (p : Fin 4) : (pipePc (p.val+1)).toNat < 2^30 :=
  (by decide +kernel : ∀ t : Fin 4, (pipePc (t.val+1)).toNat < 2^30) p

theorem pipe_pop (pc : y.pc = 0x20825f) (sp : y.regs[4] = 0x123ff90)
    (words : SpillWords x (pipePc (p.val+1)) y.ram) :
    Cert 7 y (Restored x y (pipePc (p.val+1))) := by
  apply Cert.atPc pc
  loader_pipe_rsp []
  refine Cert.weaken (Wrapper.restore (x := x) .pipe ?_ ?_ (pipe_target p) ?_) ?_
  · rfl
  · simp [sp,Form.add_value]
  · exact words
  intro z h
  exact ⟨h.pc,h.sp,h.bp,h.bx,h.r12,h.r14,h.r15,h.mem⟩

theorem pipe_exit (pc : y.pc = 0x208217) (sp : y.regs[4] = 0x123ff90) (ok : y.regs[0] = 0)
    (r : PipeRegs p y) (rd : memLoad y.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val))
    (wr : memLoad y.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1))
    (words : SpillWords x (pipePc (p.val+1)) y.ram) :
    Cert 23 y (fun z => z.pc = pipePc (p.val+1) ∧ z.regs[4] = 0x123ffd0 ∧
      z.regs[5] = x.regs[5] ∧ z.ram = installEnds y.ram p) := by
  refine (place_ends pc ok r rd wr).bind (m := 7) fun u h => ?_
  have saved : SpillWords x (pipePc (p.val+1)) u.ram := by
    rw [h.2.2]
    refine words.frame ((installEnds_frame y.ram p).mono ?_)
    intro q hq hit
    have := descriptor_off hit
    unfold Window at hq
    omega
  apply (pipe_pop h.1 (h.2.1.trans sp) saved).weaken
  intro z done
  exact ⟨done.pc,done.sp,done.bp,done.mem.trans h.2.2⟩

end Kernel.Proofs.Direct.RoleLoader
