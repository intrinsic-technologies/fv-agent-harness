import Kernel.Proofs.RoleLoaderArgCopy
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2016a7 : Site 0x2016a7 (PrepMap.lea32 0 (.base 1 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def Role.nameEnd (r : Role) : Addr := bump r.nameSize + 0x210b20#64

def argTable (r : Role) (m : Ram) :=
  let m := memStore m 0x211b20 0#64
  let m := memStore m 0x210b18 (bump (r.nameSize+1))
  memStore m 0x210b10 1#32

def ExecKeep (p : Addr) := ArgCopyKeep p ∧ ¬ Window 0x211b20 8 p

structure BootArgs (r : Role) (m : Ram) : Prop where
  argc : memLoad m 0x210b10 32 = 1
  envc : memLoad m 0x210b14 32 = 0
  len : memLoad m 0x210b18 64 = bump (r.nameSize+1)
  offset : memLoad m 0x211b20 64 = 0
  name : Bytes m 0x210b20 (r.nameSize+1) r.nameByte

structure ArgStored (r : Role) (x z : View) : Prop where
  pc : z.pc = 0x2016b0
  sp : z.regs[4] = 0x123ff50
  bp : z.regs[5] = x.regs[5]
  bx : z.regs[3] = x.regs[3]
  args : BootArgs r z.ram
  frame : Frame ExecKeep x.ram z.ram

variable {r : Role} {x y z t : View} {m n : Ram}

theorem Role.nameEnd_nat (r : Role) : r.nameEnd.toNat = 0x210b20+r.nameSize := by
  cases r <;> decide

theorem Role.nameEnd_safe (r : Role) : Inside Workspace r.nameEnd 1 := by
  have a : Inside Workspace 0x210b20 8 := by direct_bounds
  rw [Role.nameEnd,BitVec.add_comm]
  exact a.sub r.nameSize 1 (by have := r.short; omega)

theorem Role.name_zero (r : Role) : r.nameByte r.nameSize = 0 := by
  have eq := r.end_byte r.nameSize (Nat.le_refl _)
  rw [decide_eq_true rfl] at eq
  exact UInt8.toBitVec_inj.mp (beq_iff_eq.mp eq)

theorem ArgCopied.terminate (done : ArgCopied r x y) :
    Cert 2 y (fun z => z.pc = 0x20168c ∧ z.regs[0] = 0 ∧
      z.regs[14] = bump r.nameSize ∧ KeepsRegs [0] y.regs z.regs ∧
      z.ram = memStore y.ram r.nameEnd 0#8) := by
  have used : memLoad y.ram 0x210b18#64 64 = 0#64 := done.empty.len
  apply Cert.atPc done.pc
  refine Cert.load64Rip ip20167c 0x210b18 0x201683 (by decide) (by decide) rfl ?_ ?_
  · direct_bounds
  extra_step ip201683 with [used,done.r14]
  · exact r.nameEnd_safe
  apply Cert.done
  refine ⟨rfl,by simp,by simp [done.r14],?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem put_arg_table (pc : z.pc = 0x20168c) (ax : z.regs[0] = 0)
    (len : z.regs[14] = bump r.nameSize) (argc : memLoad z.ram 0x210b10 32 = 0) :
    Cert 7 z (fun t => t.pc = 0x2016b0 ∧ KeepsRegs [0,1] z.regs t.regs ∧
      t.ram = argTable r z.ram) := by
  have count : memLoad z.ram 0x210b10#64 32 = 0#32 := argc
  apply Cert.atPc pc
  direct_step ip20168c
  · direct_bounds
  simp only [count]
  wide_step ip201692
  · direct_bounds
  reg_step ip20169a with [ax,len]
  reg_step ip20169d with [bump_next]
  refine Cert.store64Rip ip2016a0 0x210b18 0x2016a7 (by decide) (by decide) rfl ?_ ?_
  · direct_bounds
  reg_step ip2016a7 with [PrepMap.lea32,leaSpec]
  loader_arg_count []
  apply Cert.done
  refine ⟨rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [argTable]

theorem name_frame (r : Role) (m : Ram) :
    Frame (fun p => ¬ Window (0x210b20+r.nameSize) 1 p) m (memStore m r.nameEnd 0#8) := by
  have := r.nameEnd_nat
  have := r.short
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  exact hp ⟨by omega,by omega⟩

theorem terminated_name (name : Bytes m 0x210b20 r.nameSize r.nameByte) :
    Bytes (memStore m r.nameEnd 0#8) 0x210b20 (r.nameSize+1) r.nameByte := by
  have := r.short
  refine Bytes.append (name.frame (name_frame r m) (by omega) ?_) ?_
  · intro p hp; unfold Window at hp ⊢; omega
  · intro j hj
    have : j = 0 := by omega
    subst j
    have endEq : BitVec.ofNat 64 (0x210b20+r.nameSize) = r.nameEnd :=
      BitVec.eq_of_toNat_eq ((addr_nat (by omega)).trans r.nameEnd_nat.symm)
    simp only [Nat.add_zero,endEq,r.name_zero]
    have zero := memStore_getElem?_self_of_le m r.nameEnd 0#8 (by decide) 0 (by decide)
    simp [storedByte] at zero
    exact zero

def TableKeep (p : Addr) :=
  ¬ Window 0x210b10 4 p ∧ ¬ Window 0x210b18 8 p ∧ ¬ Window 0x211b20 8 p

theorem argTable_frame (r : Role) (m : Ram) : Frame TableKeep m (argTable r m) :=
  Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _
      (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) (fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩))
      (by decide) (fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩))
    (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)

theorem boot_args (r : Role) (envc : memLoad m 0x210b14 32 = 0)
    (name : Bytes m 0x210b20 (r.nameSize+1) r.nameByte) : BootArgs r (argTable r m) := by
  refine ⟨?_,?_,?_,?_,name.frame (argTable_frame r m) (by have := r.short; omega) ?_⟩
  · unfold argTable; exact read_back _ _ _ (by decide) (by decide)
  · refine ((argTable_frame r m).load ?_).trans envc
    simp [Inside,TableKeep,Window]; intros; omega
  · unfold argTable; rw [read_past _ _ _ _ _ (by decide),word64_at]
  · unfold argTable
    rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),word64_at]; rfl
  · intro p hp
    have := r.short
    unfold Window at hp
    unfold TableKeep Window
    omega

theorem store_arg (a : ArgCopied r x y) : Cert 9 y (ArgStored r x) := by
  refine a.terminate.bind (m := 7) fun z h => ?_
  obtain ⟨pc,ax,len,regs,mem⟩ := h
  have f : Frame (fun p => ¬ Window (0x210b20+r.nameSize) 1 p) y.ram z.ram := by
    rw [mem]; exact name_frame _ _
  have empty : EmptyArgs z.ram := by
    refine a.empty.frame (f.mono ?_)
    intro p hp; unfold Window at hp ⊢; omega
  have full : Bytes z.ram 0x210b20 (r.nameSize+1) r.nameByte := by
    rw [mem]; exact terminated_name a.name
  apply (put_arg_table pc ax len empty.argc).weaken
  rintro t ⟨ip,rest,ram⟩
  have keep := rest
  refine ⟨ip,(keep 4 (by decide) (by decide)).trans ((regs 4 (by decide) (by decide)).trans a.sp),
    (keep 5 (by decide) (by decide)).trans ((regs 5 (by decide) (by decide)).trans a.bp),
    (keep 3 (by decide) (by decide)).trans ((regs 3 (by decide) (by decide)).trans a.bx),?_,?_⟩
  · rw [ram]; exact boot_args r empty.envc full
  · rw [ram]
    refine (a.frame.mono (fun _ hp => hp.1)).trans
      ((f.mono ?_).trans ((argTable_frame _ _).mono ?_))
    all_goals
      intro p hp
      have := r.short
      unfold ExecKeep ArgCopyKeep Window at hp
      try unfold TableKeep
      unfold Window
      omega

end Kernel.Proofs.Direct.RoleLoader
