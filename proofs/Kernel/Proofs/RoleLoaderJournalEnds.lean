import Kernel.Proofs.RoleLoaderJournalCalls
import Kernel.Proofs.RoleLoaderPipeExit

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {p : Fin 4}

theorem fd_off (i : Fin 16) (d : Fin 32) : ColdGuard.OffMac (fd i d) 4 := by
  have := fd_nat i d
  constructor <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

theorem store_handle {pc : Addr} {x : View} {i : Fin 16} {d : Fin 32} {v : BitVec 16}
    (site : Site pc endpointStore) (ip : x.pc = pc)
    (slot : x.regs[0] = bump (912*i.val)) (idx : x.regs[2] = bump d.val)
    (cx : x.regs[1].setWidth 16 = v) {n : Nat} {Q : View → Prop}
    (cont : GuardCert n ⟨pc+8,x.regs,x.flags,memStore x.ram (fd i d) v⟩ Q) :
    GuardCert (n+1) x Q := by
  have addr : x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8 = fd i d := by
    change x.regs[0] + (x.regs[2] <<< 2) + 0x20d518 = _
    rw [slot,idx,fd_addr]
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8) 2
    rw [addr]
    have area := fd_workspace i d
    exact ⟨by have := area.1; omega,area.2.1,fun a lo hi => area.2.2 a lo (by omega)⟩
  · change SafeJournal (Write.store
      (x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8) (x.regs[1].setWidth 16)).journal
    rw [addr]
    have bound := fd_nat i d
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  · change GuardCert n ⟨x.pc+8,x.regs,x.flags,memStore x.ram
      (x.ea (.sib 0 (some 2) 2 (.d32 0x20d518)) 8) (x.regs[1].setWidth 16)⟩ Q
    rw [ip,addr,cx]
    exact cont

theorem store_pair {pc : Addr} {i : Fin 16} {d : Fin 32} {n : Nat} {x : View}
    (first : Site pc endpointStore) (second : Site (pc+8) endpointFlags)
    (ip : x.pc = pc) (slot : x.regs[0] = bump (912*i.val)) (idx : x.regs[2] = bump d.val)
    (cx : x.regs[1].setWidth 16 = BitVec.ofNat 16 (n+1)) :
    GuardCert 2 x (StoredFD pc i d n x) := by
  have addr : x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64 = fd i d + 2 := by
    rw [slot,idx]
    exact fd_flags i d
  refine store_handle first ip slot idx cx ?_
  refine GuardCert.issue second rfl ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64) 1
    rw [addr]
    exact (fd_workspace i d).sub 2 1 (by decide)
  · change SafeJournal (Write.store (x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64) 2#8).journal
    rw [addr]
    exact ((fd_off i d).sub 2 1 (by decide) (by decide)).store _
  change GuardCert 0 ⟨pc+8+8,x.regs,x.flags,
    memStore (memStore x.ram (fd i d) (BitVec.ofNat 16 (n+1)))
      (x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64) 2#8⟩ _
  rw [addr]
  apply GuardCert.done
  exact ⟨by simp [BitVec.add_assoc],rfl,rfl⟩

theorem reader_args (pc : x.pc = 0x208217) (ok : x.regs[0] = 0)
    (r : PipeRegs p x) (rd : memLoad x.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val)) :
    GuardCert 7 x (FDArgs 0x20822e (ends p).reader (ends p).rd (2*p.val) x) := by
  have load : memLoad x.ram 0x123ff98#64 32 = BitVec.ofNat 32 (2*p.val) := rd
  apply GuardCert.atPc pc
  journal_reg_step ip208217 with [ok]
  journal_direct_jcc ip20821a to 0x20826c else 0x20821c
  journal_reg_step ip20821c with [PrepCert.Form.move32X]
  journal_direct_step ip20821f with [r.bp,load]
  · direct_guard [r.bp,load]
  journal_reg_step ip208222 with [r.bp,load]
  journal_reg_step ip208224 with [PrepCert.Form.move32X]
  journal_extra_step ip208227 with [r.bp,load]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simpa [r.reader] using pipe_stride (ends p).reader
  · simpa [r.rd] using pipe_cast (ends p).rd (by decide)
  · simpa using one_based (2*p.val) (by omega)
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem writer_args (pc : x.pc = 0x20823e) (r : PipeRegs p x)
    (wr : memLoad x.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1)) :
    GuardCert 5 x (FDArgs 0x20824f (ends p).writer (ends p).wr (2*p.val+1) x) := by
  have load : memLoad x.ram 0x123ff9c#64 32 = BitVec.ofNat 32 (2*p.val+1) := wr
  apply GuardCert.atPc pc
  journal_reg_step ip20823e with [PrepCert.Form.move32X]
  journal_direct_step ip208241 with [r.bp,load]
  · direct_guard [r.bp,load]
  journal_reg_step ip208244 with [r.bp,load]
  journal_reg_step ip208246 with [r.bp,load]
  journal_extra_step ip208248 with [r.bp,load]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simpa [r.writer] using pipe_stride (ends p).writer
  · simpa [r.wr] using pipe_cast (ends p).wr (by decide)
  · simpa using one_based (2*p.val+1) (by omega)
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem place_pair {pc : Addr} {i : Fin 16} {d : Fin 32} {n : Nat}
    (a : FDArgs pc i d n x y) (handle : Site pc endpointStore) (flag : Site (pc+8) endpointFlags) :
    GuardCert 2 y (Placed pc i d n x) := by
  apply (store_pair handle flag a.ip a.slot a.file a.value).weaken
  intro z written
  refine ⟨written.pcOut,?_,?_⟩
  · rw [written.regs]; exact a.regs
  · rw [written.ram,a.mem]

theorem place_ends (pc : x.pc = 0x208217) (ok : x.regs[0] = 0)
    (r : PipeRegs p x) (rd : memLoad x.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val))
    (wr : memLoad x.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1)) :
    GuardCert 16 x (fun y => y.pc = 0x20825f ∧ y.regs[4] = x.regs[4] ∧ y.ram = installEnds x.ram p) := by
  refine (reader_args pc ok r rd).bind (m := 9) fun _ a => ?_
  refine (place_pair a ip20822e ip208236).bind (m := 7) fun y first => ?_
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
  apply (place_pair b ip20824f ip208257).weaken
  intro z second
  refine ⟨second.ip,(first.regs.trans second.regs) 4 (by decide) (by decide),?_⟩
  rw [second.mem,first.mem]
  rfl

theorem pipe_pop (pc : y.pc = 0x20825f) (sp : y.regs[4] = 0x123ff90)
    (words : SpillWords x (pipePc (p.val+1)) y.ram) :
    GuardCert 7 y (Restored x y (pipePc (p.val+1))) := by
  apply GuardCert.atPc pc
  journal_direct_step ip20825f with []
  refine GuardCert.weaken (restore (x := x) .pipe ?_ ?_ (pipe_target p) ?_) ?_
  · rfl
  · simp [sp,Form.add_value]
  · exact words
  intro z h
  exact ⟨h.pc,h.sp,h.bp,h.bx,h.r12,h.r14,h.r15,h.mem⟩

theorem pipe_exit (pc : y.pc = 0x208217) (sp : y.regs[4] = 0x123ff90) (ok : y.regs[0] = 0)
    (r : PipeRegs p y) (rd : memLoad y.ram 0x123ff98 32 = BitVec.ofNat 32 (2*p.val))
    (wr : memLoad y.ram 0x123ff9c 32 = BitVec.ofNat 32 (2*p.val+1))
    (words : SpillWords x (pipePc (p.val+1)) y.ram) :
    GuardCert 23 y (fun z => z.pc = pipePc (p.val+1) ∧ z.regs[4] = 0x123ffd0 ∧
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

end Kernel.Proofs.Direct.RoleLoader.Journal
